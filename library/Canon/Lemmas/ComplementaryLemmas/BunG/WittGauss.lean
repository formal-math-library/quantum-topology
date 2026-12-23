import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.WittVector.TeichmullerSeries
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The Gauss norms on the Witt vectors of a valuation ring

Let `O` be a perfect valuation ring of characteristic `p` with a real valuation `w ≤ 1`. A Witt
vector `x` over `O` is a series `∑ [xₙ] pⁿ` with digits `xₙ` in `O` (`digit`), and for `r ≤ 1` its
Gauss norm is `|x|ᵣ = sup w(xₙ) rⁿ` (`gaussNorm`).

* `gaussNorm_add_le`, `gaussNorm_mul_le`: it is ultrametric and submultiplicative.
* `gaussNorm_teichmuller_mul`, `gaussNorm_p_mul`: it is multiplicative for products with `[a]` and
  with `p`.
* `gaussNorm_map`: Frobenius takes the norm for `r` to the norm for `rᵖ`.
* `gaussNorm_convex`: its logarithm is a convex function of the logarithm of `r`.
-/

noncomputable section

open WittVector
open scoped NNReal

namespace ComplementaryLemmas.WittGauss

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [CharP O p] [PerfectRing O p]

/-- The digit `xₙ` of `x = ∑ [xₙ] pⁿ`. -/
def digit (x : WittVector p O) (n : ℕ) : O := (iterateFrobeniusEquiv O p n).symm (x.coeff n)

theorem digit_eq_iff {x : WittVector p O} {n : ℕ} {a : O} :
    digit x n = a ↔ x.coeff n = a ^ p ^ n :=
  (iterateFrobeniusEquiv O p n).symm_apply_eq

theorem digit_congr {x y : WittVector p O} {n i : ℕ} (h : (p : WittVector p O) ^ (n + 1) ∣ x - y)
    (hi : i ≤ n) : digit x i = digit y i := by
  rw [← Ideal.mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero,
    ← le_coeff_eq_iff_le_sub_coeff_eq_zero] at h
  rw [digit, digit, h i (Nat.lt_succ_of_le hi)]

theorem dvd_sub_sum (x : WittVector p O) (n : ℕ) : (p : WittVector p O) ^ (n + 1) ∣
    x - ∑ i ≤ n, teichmuller p (digit x i) * (p : WittVector p O) ^ i := by
  simp only [digit, iterateFrobeniusEquiv_symm]
  exact dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n

/-- The digits of a finite sum `∑ [aₙ] pⁿ` are the `aₙ`. -/
theorem digit_sum (a : ℕ → O) {n i : ℕ} (hi : i ≤ n) :
    digit (∑ j ≤ n, teichmuller p (a j) * (p : WittVector p O) ^ j) i = a i := by
  rw [digit_eq_iff, sum_coeff_eq_coeff_sum]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_Iic.2 hi)
      fun j _ hj => teichmuller_mul_pow_coeff_of_ne _ hj.symm, teichmuller_mul_pow_coeff]
  · have h : ∀ {m d}, (teichmuller p (a d) * (p : WittVector p O) ^ d).coeff m ≠ 0 → d = m :=
      fun hd => by
        by_contra hne
        exact hd (teichmuller_mul_pow_coeff_of_ne _ (Ne.symm hne))
    exact fun m => ⟨fun ⟨_, _, hb⟩ ⟨_, _, hc⟩ => Subtype.ext ((h hb).trans (h hc).symm)⟩

theorem digit_zero_right (n : ℕ) : digit (0 : WittVector p O) n = 0 := by
  rw [digit, zero_coeff, map_zero]

theorem digit_teichmuller_mul (a : O) (x : WittVector p O) (n : ℕ) :
    digit (teichmuller p a * x) n = a * digit x n := by
  have h := (dvd_sub_sum x n).mul_left (teichmuller p a)
  rw [mul_sub, Finset.mul_sum] at h
  simp only [← mul_assoc, ← map_mul] at h
  rw [digit_congr h le_rfl, digit_sum (fun i => a * digit x i) le_rfl]

theorem digit_p_mul (x : WittVector p O) (n : ℕ) :
    digit ((p : WittVector p O) * x) (n + 1) = digit x n := by
  rw [mul_comm, digit_eq_iff, mul_charP_coeff_succ, pow_succ, pow_mul, ← digit_eq_iff.1 rfl]

theorem digit_p_mul_zero (x : WittVector p O) : digit ((p : WittVector p O) * x) 0 = 0 := by
  rw [mul_comm, digit, mul_charP_coeff_zero, map_zero]

/-- If `a` divides the first digits of two Witt vectors, then it divides those of their sum. -/
theorem dvd_digit_add {x y : WittVector p O} {n : ℕ} {a : O} (hx : ∀ i ≤ n, a ∣ digit x i)
    (hy : ∀ i ≤ n, a ∣ digit y i) : a ∣ digit (x + y) n := by
  have key : ∀ z : WittVector p O, (∀ i ≤ n, a ∣ digit z i) →
      ∃ w, (p : WittVector p O) ^ (n + 1) ∣ z - teichmuller p a * w := fun z hz => by
    choose! b hb using hz
    refine ⟨∑ i ≤ n, teichmuller p (b i) * (p : WittVector p O) ^ i, ?_⟩
    have h := dvd_sub_sum z n
    rwa [Finset.sum_congr rfl fun i hi => by
      rw [hb i (Finset.mem_Iic.1 hi), map_mul, mul_assoc], ← Finset.mul_sum] at h
  obtain ⟨u, hu⟩ := key x hx
  obtain ⟨w, hw⟩ := key y hy
  have h := dvd_add hu hw
  rw [← add_sub_add_comm, ← mul_add] at h
  exact ⟨_, (digit_congr h le_rfl).trans (digit_teichmuller_mul a _ n)⟩

variable (w : Valuation O ℝ≥0)

/-- The Gauss norm `|∑ [xₙ] pⁿ|ᵣ = sup w(xₙ) rⁿ`. -/
def gaussNorm (r : ℝ≥0) (x : WittVector p O) : ℝ≥0 := ⨆ n, w (digit x n) * r ^ n

variable {w} {r : ℝ≥0}

theorem gaussNorm_zero : gaussNorm w r (0 : WittVector p O) = 0 := by
  simp only [gaussNorm, digit_zero_right, map_zero, zero_mul, ciSup_const]

theorem gaussNorm_teichmuller_mul (a : O) (x : WittVector p O) :
    gaussNorm w r (teichmuller p a * x) = w a * gaussNorm w r x := by
  simp only [gaussNorm, NNReal.mul_iSup, digit_teichmuller_mul, map_mul, mul_assoc]

theorem gaussNorm_map {φ : O →+* O} (hφ : ∀ a, φ a = a ^ p) (x : WittVector p O) :
    gaussNorm w (r ^ p) (WittVector.map φ x) = gaussNorm w r x ^ p := by
  rw [gaussNorm, gaussNorm, NNReal.iSup_pow]
  refine iSup_congr fun n => ?_
  rw [digit_eq_iff.2 (by rw [map_coeff, hφ, pow_right_comm, ← digit_eq_iff.1 rfl] :
    (WittVector.map φ x).coeff n = (digit x n ^ p) ^ p ^ n), map_pow, mul_pow, pow_right_comm]

variable (hw : ∀ a, w a ≤ 1) (hr : r ≤ 1)

include hw hr

theorem bddAbove_gaussNorm (x : WittVector p O) :
    BddAbove (Set.range fun n => w (digit x n) * r ^ n) :=
  ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact mul_le_one' (hw _) (pow_le_one' hr n)⟩

theorem le_gaussNorm (x : WittVector p O) (n : ℕ) : w (digit x n) * r ^ n ≤ gaussNorm w r x :=
  le_ciSup (bddAbove_gaussNorm hw hr x) n

theorem gaussNorm_le_one (x : WittVector p O) : gaussNorm w r x ≤ 1 :=
  ciSup_le' fun n => mul_le_one' (hw _) (pow_le_one' hr n)

theorem gaussNorm_one : gaussNorm w r (1 : WittVector p O) = 1 := by
  refine le_antisymm (gaussNorm_le_one hw hr 1) ?_
  have h := le_gaussNorm hw hr (1 : WittVector p O) 0
  rwa [digit_eq_iff.2 (by rw [one_coeff_zero, one_pow] :
    (1 : WittVector p O).coeff 0 = 1 ^ p ^ 0), map_one, pow_zero, one_mul] at h

theorem gaussNorm_p_mul (x : WittVector p O) :
    gaussNorm w r ((p : WittVector p O) * x) = r * gaussNorm w r x := by
  refine le_antisymm (ciSup_le' fun n => ?_) (NNReal.mul_iSup_le fun n => ?_)
  · cases n with
    | zero => rw [digit_p_mul_zero, map_zero, zero_mul]; exact zero_le
    | succ n =>
      rw [digit_p_mul, pow_succ', mul_left_comm]
      exact mul_le_mul_right (le_gaussNorm hw hr x n) r
  · have h := le_gaussNorm hw hr ((p : WittVector p O) * x) (n + 1)
    rwa [digit_p_mul, pow_succ', mul_left_comm] at h

theorem gaussNorm_p_pow_mul (x : WittVector p O) (n : ℕ) :
    gaussNorm w r ((p : WittVector p O) ^ n * x) = r ^ n * gaussNorm w r x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, gaussNorm_p_mul hw hr, ih, pow_succ', mul_assoc]

/-- The theorem of the three circles, for the circles of radius `r`, `rᵏ` and `r^(k²)`. -/
theorem gaussNorm_convex (x : WittVector p O) (k : ℕ) :
    gaussNorm w (r ^ k) x ^ (k + 1) ≤ gaussNorm w r x ^ k * gaussNorm w (r ^ k ^ 2) x := by
  rw [gaussNorm, NNReal.iSup_pow]
  refine ciSup_le' fun n => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul' (pow_le_pow_left' (le_gaussNorm hw hr x n) k)
    (le_gaussNorm hw (pow_le_one' hr _) x n))
  ring

variable [PreValuationRing O] (hr₀ : 0 < r)

omit hr in
theorem valuation_digit_add_le {x y : WittVector p O} {n : ℕ} {c : ℝ≥0}
    (hx : ∀ i ≤ n, w (digit x i) ≤ c) (hy : ∀ i ≤ n, w (digit y i) ≤ c) :
    w (digit (x + y) n) ≤ c := by
  have key : ∀ s : Finset O, s.Nonempty → ∃ a ∈ s, ∀ b ∈ s, a ∣ b := fun s hs => by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s h hs ih =>
      obtain ⟨b, hb, h⟩ := ih
      rcases ValuationRing.dvd_total a b with hab | hab
      · exact ⟨a, by simp, by simpa using fun c hc => hab.trans (h c hc)⟩
      · exact ⟨b, by simp [hb], by simpa [hab] using h⟩
  classical
  obtain ⟨a, ha, h⟩ := key ((Finset.Iic n).image (digit x) ∪ (Finset.Iic n).image (digit y))
    ⟨digit x 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 n.zero_le))⟩
  obtain ⟨b, hb⟩ := dvd_digit_add
    (fun i hi => h (digit x i) (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 hi))))
    (fun i hi => h (digit y i) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 hi)))) (n := n)
  rw [hb, map_mul]
  refine (mul_le_of_le_one_right zero_le (hw b)).trans ?_
  rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  · exact hx i (Finset.mem_Iic.1 hi)
  · exact hy i (Finset.mem_Iic.1 hi)

include hr₀

theorem gaussNorm_add_le (x y : WittVector p O) :
    gaussNorm w r (x + y) ≤ max (gaussNorm w r x) (gaussNorm w r y) := by
  refine ciSup_le' fun n => (le_div_iff₀ (pow_pos hr₀ n)).1 ?_
  have key : ∀ z : WittVector p O, ∀ i ≤ n, w (digit z i) ≤ gaussNorm w r z / r ^ n :=
    fun z i hi => (le_div_iff₀ (pow_pos hr₀ n)).2
      ((mul_le_mul_right (pow_le_pow_of_le_one zero_le hr hi) _).trans (le_gaussNorm hw hr z i))
  exact valuation_digit_add_le hw
    (fun i hi => (key x i hi).trans (div_le_div_of_nonneg_right (le_max_left _ _) zero_le))
    (fun i hi => (key y i hi).trans (div_le_div_of_nonneg_right (le_max_right _ _) zero_le))

theorem gaussNorm_sum_le {ι : Type*} {s : Finset ι} {f : ι → WittVector p O} {c : ℝ≥0}
    (h : ∀ i ∈ s, gaussNorm w r (f i) ≤ c) : gaussNorm w r (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, gaussNorm_zero]; exact zero_le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (gaussNorm_add_le hw hr hr₀ _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem gaussNorm_mul_le (x y : WittVector p O) :
    gaussNorm w r (x * y) ≤ gaussNorm w r x * gaussNorm w r y := by
  refine ciSup_le' fun n => ?_
  have h := (dvd_sub_sum x n).mul_right y
  rw [sub_mul, Finset.sum_mul] at h
  rw [digit_congr h le_rfl]
  refine (le_gaussNorm hw hr _ n).trans (gaussNorm_sum_le hw hr hr₀ fun i _ => ?_)
  rw [mul_assoc, gaussNorm_teichmuller_mul, gaussNorm_p_pow_mul hw hr, ← mul_assoc]
  exact mul_le_mul_left (le_gaussNorm hw hr x i) _

end ComplementaryLemmas.WittGauss
