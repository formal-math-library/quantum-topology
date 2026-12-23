/-
The complex vector bundle over a collapsed space to which a complexified bundle with a complex frame
descends.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleCore
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections
import Canon.Topology.VectorBundle.IsomorphismClass

/-!
# Collapsing a complexified bundle along a complex frame

Let `E` be a real vector bundle over a space `X` whose complexification has a continuous complex
frame over a neighbourhood of a closed subset `A`.  When `A` is collapsed to a point, the frame
identifies the fibres of `E ⊗ ℂ` over `A` with each other, and `E ⊗ ℂ` descends to a complex vector
bundle over `X/A`.

## Main result

* `ComparisonTheorems.FramingNumber.exists_collapsed_complexified`.
-/

open Bundle KTheory Module Set Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- **The complexification of a bundle descends by a complex frame**, given along an open embedding
`j` of a neighbourhood of the collapsed set. -/
theorem exists_collapsed_complexified {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
    (hF : finrank ℝ F = n) {E : X → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [∀ b, ContinuousSMul ℝ (E b)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] {N : Type} [TopologicalSpace N] {j : N → X}
    (hj : IsOpenEmbedding j) (hAj : A ⊆ range j)
    (g : ∀ y, EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] Complexified (E (j y)))
    (hg : ∀ v, Continuous fun y => (⟨j y, g y v⟩ :
      TotalSpace (Complexified F) fun b => Complexified (E b))) :
    ∃ (Y : VectorBundleOfRank ℂ (Collapse X A) n)
      (φ : ∀ x, Complexified (E x) ≃ₗ[ℂ] Y.E (collapseIncl A x))
      (ψ : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] Y.E (collapsePoint A)),
      (Continuous fun v : TotalSpace F E => TotalSpace.mk' (EuclideanSpace ℂ (Fin n))
        (collapseIncl A v.proj) (φ v.proj (realVector v.2))) ∧
      ∀ y, j y ∈ A → ∀ v, TotalSpace.mk' (EuclideanSpace ℂ (Fin n)) (collapseIncl A (j y))
        (φ (j y) (g y v)) = TotalSpace.mk' (EuclideanSpace ℂ (Fin n)) (collapsePoint A) (ψ v) := by
  classical
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] Complexified F :=
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℂ (Fin n)) (Complexified F) (by
      rw [finrank_euclideanSpace_fin, finrank_complexified, hF])).toContinuousLinearEquiv
  -- the frame, with arbitrary values off the neighbourhood
  let f : ∀ x, EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] Complexified (E x) := fun x =>
    if h : x ∈ range j then h.choose_spec ▸ g h.choose else e.toLinearEquiv.trans
      ((trivializationAt (Complexified F) (fun b => Complexified (E b)) x).linearEquivAt ℂ x
        (mem_baseSet_trivializationAt _ _ x)).symm
  have hf : ∀ y, f (j y) = g y := fun y => by
    have h : ∀ (y' : N) (hy' : j y' = j y), hy' ▸ g y' = g y := fun y' hy' => by
      obtain rfl := hj.injective hy'
      rfl
    exact (dif_pos (mem_range_self y)).trans (h _ _)
  have hfc : ∀ v, ContinuousOn (fun x => (⟨x, f x v⟩ :
      TotalSpace (Complexified F) fun b => Complexified (E b))) (range j) := by
    rintro v _ ⟨y, rfl⟩
    refine (hj.continuousAt_iff.1 ((hg v).continuousAt.congr (.of_forall fun z => ?_))
      ).continuousWithinAt
    exact congrArg (TotalSpace.mk (j z)) (DFunLike.congr_fun (hf z) v).symm
  let c : FrameCover ℂ A (Complexified F) (fun x => Complexified (E x))
    (EuclideanSpace ℂ (Fin n)) := .ofFrame hA e hj.isOpen_range hAj f hfc
  refine ⟨{ E := (c.core hA).Fiber }, c.fiberEquiv hA, LinearEquiv.refl ℂ _,
    (c.continuous_fiberEquiv hA).comp (continuous_realVector continuous_id), fun y hy v => ?_⟩
  have h1 : c.fiberEquiv hA (j y) (g y v) = v := by
    change (c.g (collapseIndex (collapseIncl A (j y))) (j y)).symm (g y v) = v
    rw [collapseIndex_of_mem hy]
    change (f (j y)).symm (g y v) = v
    rw [hf]
    exact (g y).symm_apply_apply v
  have h2 : ∀ (b b' : Collapse X A) (v : EuclideanSpace ℂ (Fin n)), b = b' →
      TotalSpace.mk' (EuclideanSpace ℂ (Fin n)) (E := (c.core hA).Fiber) b v =
        TotalSpace.mk' (EuclideanSpace ℂ (Fin n)) (E := (c.core hA).Fiber) b' v := by
    rintro b _ v rfl
    rfl
  exact (congrArg (TotalSpace.mk' (EuclideanSpace ℂ (Fin n)) _) h1).trans
    (h2 _ _ v (collapseIncl_of_mem hy))

end ComparisonTheorems.FramingNumber
