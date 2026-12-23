/-
Paths of objects of a complete Segal space and invertible arrows.
-/
import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.HigherCat.PostnikovTower
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.PathHom

/-!
# Paths of objects are the invertible arrows

In a complete Segal space the space of paths between two objects maps by a weak homotopy
equivalence to the space of invertible arrows between them, a union of path components of the
space of arrows.

* `FusionFieldTheory.Core.isWeakEquivalence_pathToInvArrow`: the weak equivalence.
* `FusionFieldTheory.Core.isTruncatedSpace_paths`: the paths are truncated as far as the arrows.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory.Core

open HigherCat

variable (Z : SimplicialObject SSet.{u}) (x y : (Z _⦋0⦌) _⦋0⦌)

/-- The map sending an arrow of a simplicial space to its source and target. -/
noncomputable abbrev endsMap : Z _⦋1⦌ ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ :=
  lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The space of invertible arrows from `x` to `y`: the homotopy fibre over `(x, y)` of the source
and target on the space of invertible arrows. -/
noncomputable abbrev invMapSpace : SSet.{u} :=
  hoPullback ((invSpace Z).ι ≫ endsMap Z)
    (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌)

/-- The inclusion of the invertible arrows into all arrows from `x` to `y`. -/
noncomputable abbrev invMapInclusion : invMapSpace Z x y ⟶ mapSpace Z x y :=
  hoPullback.map (invSpace Z).ι (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The degeneracy of the objects of a simplicial space, followed by source and target, is the
diagonal. -/
theorem toInvSpace_endsMap :
    toInvSpace Z ≫ (invSpace Z).ι ≫ endsMap Z = lift (𝟙 _) (𝟙 _) := by
  have h : ∀ i : Fin 2,
      SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 _ := fun i => Subsingleton.elim _ _
  rw [← Category.assoc, toInvSpace_ι]
  ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]

/-- The map from the paths of objects from `x` to `y` to the invertible arrows from `x` to `y`:
the degenerate arrow at the start of a path, with the path at its target. -/
noncomputable def pathToInvArrow :
    hoPullback (SSet.const x : Δ[0] ⟶ Z _⦋0⦌) (SSet.const y : Δ[0] ⟶ Z _⦋0⦌) ⟶
      invMapSpace Z x y :=
  pathToDiagonalFibre _ _ ≫ hoPullback.map (toInvSpace Z) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (toInvSpace_endsMap Z).symm) (by simp)

/-- In a complete Segal space the paths of objects from `x` to `y` map to the invertible arrows
by a weak homotopy equivalence. -/
theorem isWeakEquivalence_pathToInvArrow (h : IsCompleteSegalSpace Z) :
    IsWeakEquivalence (pathToInvArrow Z x y) := by
  have := h.1.1 0
  have := h.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_invSpace h.1.1
  exact (isWeakEquivalence_pathToDiagonalFibre _ _).comp
    (isWeakEquivalence_hoPullback_map h.2 (isWeakEquivalence_id _) _ _)

/-- The invertible arrows from `x` to `y` are the base change of the invertible arrows along the
map from all arrows from `x` to `y`. -/
theorem isPullback_invMapInclusion :
    IsPullback (invMapInclusion Z x y) (hoPullback.fst _ _) (hoPullback.fst _ _)
      (invSpace Z).ι :=
  isPullback_hoPullback_map_fst (invSpace Z).ι (endsMap Z) _

/-- The space of invertible arrows from `x` to `y` is a union of path components of the space of
arrows. -/
theorem fibration_invMapInclusion (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) :
    Fibration (invMapInclusion Z x y) :=
  have := fibration_invSpace_ι hZ
  fibration_of_isPullback (isPullback_invMapInclusion Z x y).flip

/-- A vertex of the space of arrows lies among the invertible arrows exactly when the arrow
under it is invertible. -/
theorem exists_invMapInclusion_eq_iff (u : (mapSpace Z x y) _⦋0⦌) :
    (∃ v, (invMapInclusion Z x y).app (op ⦋0⦌) v = u) ↔
      IsInvertible Z ((hoPullback.fst _ _ : mapSpace Z x y ⟶ Z _⦋1⦌).app (op ⦋0⦌) u) := by
  constructor
  · rintro ⟨v, rfl⟩
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) v) (isPullback_invMapInclusion Z x y).w
    simp only [NatTrans.comp_app] at h
    exact h ▸ isInvertible_of_mem_invSpace ((hoPullback.fst _ _).app (op ⦋0⦌) v).2
  · intro hu
    have hr : SSet.Subcomplex.range (SSet.yonedaEquiv.symm u ≫
        (hoPullback.fst _ _ : mapSpace Z x y ⟶ Z _⦋1⦌)) ≤ invSpace Z :=
      range_le_invSpace _ fun t => by
        rw [SSet.yonedaEquiv_symm_zero]
        show IsInvertible Z ((hoPullback.fst _ _).app (op ⦋0⦌) ((SSet.const u).app (op ⦋0⦌) t))
        rw [const_app_vertex]
        exact hu
    refine ⟨SSet.yonedaEquiv ((isPullback_invMapInclusion Z x y).lift
      (SSet.yonedaEquiv.symm u) (SSet.Subcomplex.lift _ hr) (SSet.Subcomplex.lift_ι _ _).symm),
      ?_⟩
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv ((isPullback_invMapInclusion Z x y).lift_fst _ _ _)).trans
      (Equiv.apply_symm_apply _ _)

/-- In a complete Segal space the paths of objects from `x` to `y` are `j`-truncated when the
arrows from `x` to `y` are. -/
theorem isTruncatedSpace_paths (h : IsCompleteSegalSpace Z) {j : ℕ}
    (hj : IsTruncatedSpace j (mapSpace Z x y)) :
    IsTruncatedSpace j
      (hoPullback (SSet.const x : Δ[0] ⟶ Z _⦋0⦌) (SSet.const y : Δ[0] ⟶ Z _⦋0⦌)) := by
  have := h.1.1 0
  have := h.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_invSpace h.1.1
  have : SSet.KanComplex (hoPullback (SSet.const x : Δ[0] ⟶ Z _⦋0⦌)
      (SSet.const y : Δ[0] ⟶ Z _⦋0⦌)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (invMapSpace Z x y) := kanComplex_hoPullback _ _
  refine ⟨inferInstance, fun k hk =>
    ((isWeakEquivalence_pathToInvArrow Z x y h).exists_comp_eq_iff _).2 fun a => ?_⟩
  obtain ⟨g, hg⟩ := hj.2 k hk (a ≫ invMapInclusion Z x y)
  have hr : SSet.Subcomplex.range (g ≫ (hoPullback.fst _ _ : mapSpace Z x y ⟶ Z _⦋1⦌)) ≤
      invSpace Z := range_le_invSpace _ fun t => by
    have ht : t ∈ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ 0 k]
    refine (exists_invMapInclusion_eq_iff Z x y _).1 ⟨a.app _ ⟨t, ht⟩, ?_⟩
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨t, ht⟩) hg).symm
  refine ⟨(isPullback_invMapInclusion Z x y).lift g (SSet.Subcomplex.lift _ hr)
    (SSet.Subcomplex.lift_ι _ _).symm, ?_⟩
  have : Mono (invMapInclusion Z x y) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _)
      (isPullback_invMapInclusion Z x y).flip
      (MorphismProperty.monomorphisms.infer_property (invSpace Z).ι)
  rw [← cancel_mono (invMapInclusion Z x y), Category.assoc]
  exact (congrArg (_ ≫ ·) ((isPullback_invMapInclusion Z x y).lift_fst _ _ _)).trans hg

end FusionFieldTheory.Core
