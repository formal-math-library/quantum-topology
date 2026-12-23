import Canon.CobordismGeneral.Slices.Proofs.Setting

/-!
# Sliced values as graphs over a coordinate hyperplane of last times

Where the `a`-th last time is not zero, the tangential parts of the other indices are a frame and
determine the `a`-th one by the relation with the last times.

## Main definitions

* `CobordismGeneral.Values.graphVector`: the tangential parts with given other parts.

## Main results

* `CobordismGeneral.Values.isAdmissible_graphVector`, `isAdmissible_comp_succAbove`: admissible
  values off the hyperplane are graphs over frames.
-/

open CategoryTheory Opposite Set HigherCat Canon.Bordism

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

variable {k : ℕ} (a : Fin (k + 1))

/-- The tangential parts with given parts at the indices other than `a`, satisfying the relation
with the vector `b`. -/
def graphVector (b : Fin (k + 1) → ℝ) (v : Fin k → Ambient k) : Fin (k + 1) → Ambient k :=
  a.insertNth (-(b a)⁻¹ • ∑ i, b (a.succAbove i) • v i) v

/-- The part at `a`. -/
@[simp]
theorem graphVector_self (b : Fin (k + 1) → ℝ) (v : Fin k → Ambient k) :
    graphVector a b v a = -(b a)⁻¹ • ∑ i, b (a.succAbove i) • v i :=
  Fin.insertNth_apply_same (α := fun _ ↦ Ambient k) a _ v

/-- The other parts are the given ones. -/
@[simp]
theorem graphVector_succAbove (b : Fin (k + 1) → ℝ) (v : Fin k → Ambient k) (i : Fin k) :
    graphVector a b v (a.succAbove i) = v i :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Ambient k) a _ v i

/-- A combination of the parts as a combination of the given ones. -/
theorem sum_smul_graphVector (b d : Fin (k + 1) → ℝ) (v : Fin k → Ambient k) :
    ∑ j, d j • graphVector a b v j =
      ∑ i, (d (a.succAbove i) - d a * (b a)⁻¹ * b (a.succAbove i)) • v i := by
  rw [Fin.sum_univ_succAbove _ a]
  simp only [graphVector_self, graphVector_succAbove, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  congr 1
  ring

/-- **A frame and last times off the hyperplane give an admissible sliced value.** -/
theorem isAdmissible_graphVector {W : Submodule ℝ (Ambient k)} {v : Fin k → Ambient k}
    (hv : LinearIndependent ℝ v) (hspan : Submodule.span ℝ (range v) = W) (b : LastTimes k)
    (hb : b.1 a ≠ 0) : (slicedType k).IsAdmissible W (graphVector a b.1 v, b) := by
  refine ⟨le_antisymm (Submodule.span_le.2 (range_subset_iff.2 ?_)) ?_, ?_, fun d hd ↦ ?_⟩
  · rw [← hspan]
    intro j
    induction j using Fin.succAboveCases a with
    | x =>
      change graphVector a b.1 v a ∈ Submodule.span ℝ (range v)
      rw [graphVector_self]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
    | p i =>
      change graphVector a b.1 v (a.succAbove i) ∈ Submodule.span ℝ (range v)
      rw [graphVector_succAbove]
      exact Submodule.subset_span (mem_range_self i)
  · rw [← hspan]
    exact Submodule.span_mono (range_subset_iff.2 fun i ↦
      ⟨a.succAbove i, graphVector_succAbove a b.1 v i⟩)
  · change ∑ j, b.1 j • graphVector a b.1 v j = 0
    rw [sum_smul_graphVector]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_inv_cancel₀ hb, one_mul, sub_self, zero_smul]
  · replace hd : ∑ j, d j • graphVector a b.1 v j = 0 := hd
    rw [sum_smul_graphVector] at hd
    refine ⟨d a * (b.1 a)⁻¹, funext fun j ↦ ?_⟩
    induction j using Fin.succAboveCases a with
    | x => simp [mul_assoc, inv_mul_cancel₀ hb]
    | p i => exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv _ hd i)

/-- An admissible value off the hyperplane is determined by its parts at the other indices. -/
theorem graphVector_comp_succAbove {W : Submodule ℝ (Ambient k)} {x : (slicedType k).Value}
    (hx : (slicedType k).IsAdmissible W x) (hb : x.2.1 a ≠ 0) :
    graphVector a x.2.1 (x.1 ∘ a.succAbove) = x.1 := by
  funext j
  induction j using Fin.succAboveCases a with
  | x =>
    have h : ∑ j, x.2.1 j • x.1 j = 0 := hx.2.1
    rw [Fin.sum_univ_succAbove _ a, add_comm, ← eq_neg_iff_add_eq_zero] at h
    rw [graphVector_self]
    simp only [Function.comp_apply]
    rw [h, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hb, one_smul]
  | p i => simp

/-- The other parts of an admissible value off the hyperplane are a frame. -/
theorem isAdmissible_comp_succAbove {W : Submodule ℝ (Ambient k)} {x : (slicedType k).Value}
    (hx : (slicedType k).IsAdmissible W x) (hb : x.2.1 a ≠ 0) :
    (frameType k k).IsAdmissible W (x.1 ∘ a.succAbove) := by
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_, fun i ↦
    hx.1 ▸ Submodule.subset_span (mem_range_self _)⟩
  obtain ⟨r, hr⟩ := hx.2.2 (a.insertNth 0 c) (by
    rw [Fin.sum_univ_succAbove _ a]
    simpa using hc)
  have hr0 : r = 0 := by
    have := congrFun hr a
    simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hb
  simpa [hr0] using congrFun hr (a.succAbove i)

/-- The parts depend continuously on the last times off the hyperplane and on the given parts. -/
theorem continuous_graphVector {X : Type} [TopologicalSpace X] {b : X → Fin (k + 1) → ℝ}
    {v : X → Fin k → Ambient k} (hb : Continuous b) (hv : Continuous v) (h : ∀ x, b x a ≠ 0) :
    Continuous fun x ↦ graphVector a (b x) (v x) := by
  refine continuous_pi fun j ↦ ?_
  induction j using Fin.succAboveCases a with
  | x =>
    simp only [graphVector_self]
    exact ((((continuous_apply a).comp hb).inv₀ h).neg).smul (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply _).comp hb).smul ((continuous_apply i).comp hv))
  | p i =>
    simp only [graphVector_succAbove]
    exact (continuous_apply i).comp hv

/-- Over the last index the parts are the given ones followed by the one completing them. -/
theorem graphVector_last (b : Fin (k + 1) → ℝ) (v : Fin k → Ambient k) :
    graphVector (Fin.last k) b v =
      Fin.snoc v (-(b (Fin.last k))⁻¹ • ∑ i, b i.castSucc • v i) := by
  simp [graphVector, Fin.insertNth_last']

end CobordismGeneral.Values
