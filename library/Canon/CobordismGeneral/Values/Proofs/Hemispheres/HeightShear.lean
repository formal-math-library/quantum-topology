import Canon.CobordismGeneral.Values.Proofs.Overlap.GraphVector

/-!
# Moving the height of sliced values

An admissible value whose height, the last entry of its last times, is nonzero is the graph of a
frame of the tangent space over the hyperplane of height zero.  A shear changes the height by `s` and carries the tangential parts along, so that the value
stays admissible; so heights may be pushed to one sign away from the pole of the other sign.

## Main results

* `CobordismGeneral.Values.linearIndependent_init`, `span_range_init`, `graphVector_init_eq`:
  values with nonzero height are graphs over their first parts.
* `CobordismGeneral.Values.isAdmissible_shear`: shearing keeps values admissible.
-/

open CategoryTheory Opposite Set HigherCat Canon.Bordism

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

variable {n : ℕ} {W : Submodule ℝ (Ambient n)}

variable {x : (slicedType n).Value}

/-- The first tangential parts of an admissible value with nonzero height are independent. -/
theorem linearIndependent_init (hx : (slicedType n).IsAdmissible W x)
    (h : x.2.1 (Fin.last n) ≠ 0) :
    LinearIndependent ℝ fun a : Fin n ↦ x.1 a.castSucc := by
  simpa [Function.comp_def] using (isAdmissible_comp_succAbove (Fin.last n) hx h).1

/-- An admissible value with nonzero height is determined by its first parts. -/
theorem graphVector_init_eq (hx : (slicedType n).IsAdmissible W x) (h : x.2.1 (Fin.last n) ≠ 0) :
    graphVector (Fin.last n) x.2.1 (fun a ↦ x.1 a.castSucc) = x.1 := by
  simpa [Function.comp_def] using graphVector_comp_succAbove (Fin.last n) hx h

/-- The first tangential parts of an admissible value with nonzero height span. -/
theorem span_range_init (hx : (slicedType n).IsAdmissible W x) (h : x.2.1 (Fin.last n) ≠ 0) :
    Submodule.span ℝ (range fun a : Fin n ↦ x.1 a.castSucc) = W := by
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun a ↦
    hx.1 ▸ Submodule.subset_span (mem_range_self a.castSucc))) ?_
  conv_lhs => rw [← hx.1]
  refine Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_)
  induction j using Fin.lastCases with
  | last =>
    rw [← graphVector_init_eq hx h, graphVector_last, Fin.snoc_last]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Fin.snoc_castSucc ..⟩))
  | cast a => exact Submodule.subset_span ⟨a, rfl⟩

/-- The tangential parts carried along a shear of the height by `s` along `q`. -/
def shearVectors (e : Fin (n + 1) → Ambient n) (s : ℝ) (q : Fin (n + 1) → ℝ) :
    Fin (n + 1) → Ambient n :=
  fun j ↦ e j - (s / (1 + s * q (Fin.last n)) * q j) • e (Fin.last n)

/-- A combination of sheared parts. -/
theorem sum_smul_shearVectors (e : Fin (n + 1) → Ambient n) (s : ℝ) (q d : Fin (n + 1) → ℝ) :
    ∑ j, d j • shearVectors e s q j =
      ∑ j, (d j - (Pi.single (Fin.last n) (s / (1 + s * q (Fin.last n)) * (q ⬝ᵥ d)) :
        Fin (n + 1) → ℝ) j) • e j := by
  simp only [shearVectors, smul_sub, sub_smul, Finset.sum_sub_distrib, smul_smul]
  refine congrArg (_ - ·) ((Finset.sum_smul ..).symm.trans (Eq.trans ?_
    (Fintype.sum_eq_single (Fin.last n) fun j hj ↦ ?_).symm))
  · rw [Pi.single_eq_same, dotProduct, Finset.mul_sum]
    exact congrArg (· • e (Fin.last n)) (Finset.sum_congr rfl fun j _ ↦ by ring)
  · rw [Pi.single_eq_of_ne hj, zero_smul]

/-- **Shearing keeps values admissible.** Let `q` pair to one with the last times.  Raising the
height by `s` and shearing the tangential parts along `q` gives an admissible value again. -/
theorem isAdmissible_shear (hx : (slicedType n).IsAdmissible W x) (s : ℝ) (q : Fin (n + 1) → ℝ)
    (hq : q ⬝ᵥ x.2.1 = 1) (hs : 1 + s * q (Fin.last n) ≠ 0) (b : LastTimes n)
    (hb : b.1 = x.2.1 + Pi.single (Fin.last n) s) :
    (slicedType n).IsAdmissible W (shearVectors x.1 s q, b) := by
  obtain ⟨hspan, hsum, hker⟩ := hx
  have hqb : q ⬝ᵥ b.1 = 1 + s * q (Fin.last n) := by
    rw [hb, dotProduct_add, hq, dotProduct_single, mul_comm]
  refine ⟨le_antisymm ?_ ?_, ?_, fun d hd ↦ ?_⟩
  · refine Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_)
    rw [← hspan]
    exact sub_mem (Submodule.subset_span (mem_range_self j))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))
  · have hlast : x.1 (Fin.last n) ∈ Submodule.span ℝ (range (shearVectors x.1 s q)) := by
      have e₁ : x.1 (Fin.last n) =
          (1 + s * q (Fin.last n)) • shearVectors x.1 s q (Fin.last n) := by
        rw [shearVectors, smul_sub, smul_smul, ← sub_smul]
        exact (one_smul ℝ _).symm.trans (congrArg (· • _) (by field_simp; ring))
      rw [e₁]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
    conv_lhs => rw [← hspan]
    refine Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_)
    have e₂ : x.1 j = shearVectors x.1 s q j +
        (s / (1 + s * q (Fin.last n)) * q j) • x.1 (Fin.last n) := (sub_add_cancel _ _).symm
    rw [e₂]
    exact add_mem (Submodule.subset_span (mem_range_self j)) (Submodule.smul_mem _ _ hlast)
  · change ∑ j, b.1 j • shearVectors x.1 s q j = 0
    rw [sum_smul_shearVectors, hqb, div_mul_cancel₀ _ hs]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsum
    rw [hb, Pi.add_apply, add_sub_cancel_right]
  · change ∑ j, d j • shearVectors x.1 s q j = 0 at hd
    rw [sum_smul_shearVectors] at hd
    obtain ⟨r, hr⟩ := hker _ hd
    refine ⟨r, ?_⟩
    have hd' : d = r • x.2.1 +
        Pi.single (Fin.last n) (s / (1 + s * q (Fin.last n)) * (q ⬝ᵥ d)) :=
      sub_eq_iff_eq_add.1 (show d - Pi.single (Fin.last n) _ = r • x.2.1 from hr)
    have hqd : q ⬝ᵥ d = r * (1 + s * q (Fin.last n)) := by
      have h := congrArg (q ⬝ᵥ ·) hd'
      simp only [dotProduct_add, dotProduct_smul, hq, dotProduct_single, smul_eq_mul, mul_one] at h
      linear_combination (1 + s * q (Fin.last n)) * h +
        (q ⬝ᵥ d) * q (Fin.last n) * div_mul_cancel₀ s hs
    rw [hb, smul_add, hd', hqd]
    congr 1
    rw [← Pi.single_smul, smul_eq_mul]
    congr 1
    field_simp

end CobordismGeneral.Values
