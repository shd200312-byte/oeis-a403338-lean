import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

/-! An independent check of the coefficient divisibility observation in
OEIS A403338 (Karan Sharma). We take the displayed Eisenstein polynomial
as the definition. We do not use or prove Ramanujan's alternative identity. -/

namespace Sharma
open PowerSeries
noncomputable section

def P {R : Type*} [CommRing R] (x y z : R) : R :=
  10395*x^6 - 103950*x^4*y + 221760*x^3*z - 196020*x^2*y^2 +
  80256*x*y*z - 2712*y^3 - 9728*z^2

theorem factor {R : Type*} [CommRing R] (u v w : R) :
    ∃ t : R, P (1-24*u) (1+240*v) (1-504*w) = 1+144*t := by
  refine ⟨(0
    - 11 * u
    + 5940 * u^2
    - 1330560 * u^3
    + 119750400 * u^4
    - 3448811520 * u^5
    + 13795246080 * u^6
    - 706450 * v
    + 44784960 * u * v
    - 975110400 * u^2 * v
    + 9580032000 * u^3 * v
    - 57480192000 * u^4 * v
    - 988960 * w
    + 62625024 * u * w
    - 1341204480 * u^2 * w
    + 10729635840 * u^3 * w
    - 81662400 * v^2
    + 3763584000 * u * v^2
    - 45163008000 * u^2 * v^2
    - 67415040 * v * w
    + 1617960960 * u * v * w
    - 260352000 * v^3
    - 17160192 * w^2
    ), ?_⟩
  unfold P
  ring

def sigma (r n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)^r

def S (r : ℕ) : PowerSeries ℤ := PowerSeries.mk (sigma r)

def E2 : PowerSeries ℤ := 1 - 24 * S 1
def E4 : PowerSeries ℤ := 1 + 240 * S 3
def E6 : PowerSeries ℤ := 1 - 504 * S 5

def a (n : ℕ) : ℤ := coeff ℤ n (P E2 E4 E6)

theorem A403338 (n : ℕ) (hn : 1 ≤ n) : (144 : ℤ) ∣ a n := by
  obtain ⟨t,ht⟩ := factor (S 1) (S 3) (S 5)
  change P E2 E4 E6 = _ at ht
  have hc : (144 : PowerSeries ℤ) = C ℤ (144 : ℤ) := by simp
  refine ⟨coeff ℤ n t, ?_⟩
  rw [a, ht, hc, map_add, coeff_one, if_neg (by omega), zero_add, coeff_C_mul]

#print axioms Sharma.A403338
end
end Sharma
namespace Sharma
open PowerSeries
noncomputable section

def seq (s : PowerSeries ℤ) (n : ℕ) := coeff ℤ n s
def conv (f g : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i * g (n-i)
def unitSeq (n : ℕ) : ℤ := if n = 0 then 1 else 0

lemma seq_mul (s t : PowerSeries ℤ) : seq (s*t) = conv (seq s) (seq t) := by
  funext n
  rw [seq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

lemma seq_sub (s t : PowerSeries ℤ) : seq (s-t) = seq s - seq t := by
  funext n
  exact map_sub (coeff ℤ n) s t
lemma seq_add (s t : PowerSeries ℤ) : seq (s+t) = seq s + seq t := by
  funext n
  exact map_add (coeff ℤ n) s t
lemma seq_one : seq 1 = unitSeq := by
  funext n
  exact coeff_one n
lemma seq_num (k : ℕ) [k.AtLeastTwo] :
    seq (OfNat.ofNat k) = fun n => (OfNat.ofNat k : ℤ) * unitSeq n := by
  have h : (OfNat.ofNat k : PowerSeries ℤ) = C ℤ (OfNat.ofNat k : ℤ) * 1 := by simp
  funext n
  rw [h,seq,coeff_C_mul,coeff_one,unitSeq]
lemma seq_S (r : ℕ) : seq (S r) = sigma r := by
  funext n
  exact coeff_mk _ _

set_option maxHeartbeats 400000 in
lemma first : a 1 = -244140624 := by
  change seq (P E2 E4 E6) 1 = _
  simp only [P,E2,E4,E6,pow_succ,pow_zero,seq_add,seq_sub,seq_mul,seq_one,
    seq_num 10395,seq_num 24,
    seq_num 103950,seq_num 240,seq_num 221760,
    seq_num 504,seq_num 196020,seq_num 80256,seq_num 2712,seq_num 9728,seq_S]
  decide

set_option maxHeartbeats 400000 in
lemma second : a 2 = -14085427824 := by
  change seq (P E2 E4 E6) 2 = _
  simp only [P,E2,E4,E6,pow_succ,pow_zero,seq_add,seq_sub,seq_mul,seq_one,
    seq_num 10395,seq_num 24,
    seq_num 103950,seq_num 240,seq_num 221760,
    seq_num 504,seq_num 196020,seq_num 80256,seq_num 2712,seq_num 9728,seq_S]
  decide

set_option maxHeartbeats 1800000 in
lemma seventh : a 7 = 29475367318656 := by
  change seq (P E2 E4 E6) 7 = _
  simp only [P,E2,E4,E6,pow_succ,pow_zero,seq_add,seq_sub,seq_mul,seq_one,
    seq_num 10395,seq_num 24,
    seq_num 103950,seq_num 240,seq_num 221760,
    seq_num 504,seq_num 196020,seq_num 80256,seq_num 2712,seq_num 9728,seq_S]
  decide
end
end Sharma

namespace Sharma
theorem exact_divisor (d : ℤ) :
    (∀ n : ℕ, 1 ≤ n → d ∣ a n) ↔ d ∣ 144 := by
  constructor
  · intro h
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h7 := h 7 (by decide)
    have bezout : (144 : ℤ) =
        (-602942823419637292) * a 1 + 10450718216419989 * a 2 + 12 * a 7 := by
      rw [first, second, seventh]
      decide
    rw [bezout]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_right h7 _)
  · intro hd n hn
    exact hd.trans (A403338 n hn)

#print axioms Sharma.exact_divisor
end Sharma

