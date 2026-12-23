import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Affine opens of a group variety

On an irreducible group scheme over an algebraically closed field every finite set of rational
points lies in an affine open, and if the group scheme is separated there is an affine open around
the identity which is stable under inversion. These replace projectivity in the construction of the
dual abelian variety: quotients by finite subgroups exist and `K(L)` is finite for the bundle of the
complement of such an open.

## Main results

* `AlgebraicGeometry.exists_isAffineOpen_forall_mem`: finite sets of points lie in an affine open.
* `AlgebraicGeometry.exists_isAffineOpen_inv_stable`: a symmetric affine neighbourhood of the
  identity.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Limits

universe u

namespace AlgebraicGeometry

variable {K : Type u} [Field K] [IsAlgClosed K] (G : Over (Spec (.of K))) [GrpObj G]
  [IrreducibleSpace G.left] [LocallyOfFiniteType G.hom]

set_option backward.isDefEq.respectTransparency false in
/-- Finitely many rational points of a group variety lie in a common affine open. -/
theorem exists_isAffineOpen_forall_mem {J : Type*} [Finite J] (a : J → (𝟙_ _ ⟶ G)) :
    ∃ U : G.left.Opens, IsAffineOpen U ∧
      ∀ i, (a i).left (IsLocalRing.closedPoint K) ∈ U := by
  let point : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) G.hom
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show η[G].left point ∈ (⊤ : G.left.Opens) from trivial)
  -- `g ↦ a i * g`
  let t : J → (G ⟶ G) := fun i => lift (toUnit G ≫ a i) (𝟙 G) ≫ μ
  let s : J → (G ⟶ G) := fun i => lift (toUnit G ≫ a i ≫ ι[G]) (𝟙 G) ≫ μ
  have hst : ∀ i, s i ≫ t i = 𝟙 G := fun i => by
    change s i ≫ ((toUnit G ≫ a i) * 𝟙 G) = 𝟙 G
    rw [MonObj.comp_mul, comp_toUnit_assoc, Category.comp_id,
      show s i = (toUnit G ≫ a i)⁻¹ * 𝟙 G by
        simp [s, Hom.mul_def, GrpObj.inv_eq_inv, GrpObj.comp_inv],
      mul_inv_cancel_left]
  have hne : ∀ i, Nonempty ((t i).left ⁻¹ᵁ U : G.left.Opens) := fun i => by
    refine ⟨⟨(η[G] ≫ s i).left point, TopologicalSpace.Opens.mem_map.2 ?_⟩⟩
    change (t i).left ((η[G] ≫ s i).left point) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Category.assoc,
      hst i, Category.comp_id]
    exact hxU
  obtain ⟨z, hz⟩ : (⋂ i, (((t i).left ⁻¹ᵁ U : G.left.Opens) : Set G.left)).Nonempty :=
    ⟨genericPoint G.left, Set.mem_iInter.2 fun i =>
      ((genericPoint_spec G.left).mem_open_set_iff ((t i).left ⁻¹ᵁ U).isOpen).2
        (by simpa using Set.nonempty_coe_sort.1 (hne i))⟩
  obtain ⟨w, hwV, hw⟩ := nonempty_inter_closedPoints
    (Z := ⋂ i, (((t i).left ⁻¹ᵁ U : G.left.Opens) : Set G.left)) ⟨z, hz⟩
    (isOpen_iInter_of_finite fun i => ((t i).left ⁻¹ᵁ U).isOpen).isLocallyClosed
  let g : 𝟙_ _ ⟶ G := Over.homMk (pointOfClosedPoint G.hom w hw) (pointOfClosedPoint_comp _ _ _)
  have hg : g.left point = w := pointOfClosedPoint_apply G.hom w hw point
  refine ⟨(GrpObj.mulRight g).hom.left ⁻¹ᵁ U, hU.preimage_of_isIso _, fun i => ?_⟩
  have hi : (t i).left w ∈ U := Set.mem_iInter.1 hwV i
  have : a i ≫ (GrpObj.mulRight g).hom = g ≫ t i := by simp [t, comp_lift_assoc]
  change (GrpObj.mulRight g).hom.left ((a i).left point) ∈ U
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, this, Over.comp_left, Scheme.Hom.comp_apply, hg]

omit [IsAlgClosed K] [IrreducibleSpace G.left] [LocallyOfFiniteType G.hom] in
set_option backward.isDefEq.respectTransparency false in
/-- A separated group variety has an affine open around the identity which is stable under
inversion. -/
theorem exists_isAffineOpen_inv_stable [IsSeparated G.hom] :
    ∃ U : G.left.Opens, IsAffineOpen U ∧ η[G].left (IsLocalRing.closedPoint K) ∈ U ∧
      ι[G].left ⁻¹ᵁ U = U := by
  have : G.left.IsSeparated := ⟨by rw [← terminal.comp_from G.hom]; infer_instance⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show η[G].left (IsLocalRing.closedPoint K) ∈ (⊤ : G.left.Opens) from trivial)
  have hι : ι[G].left ≫ ι[G].left = 𝟙 _ := by
    rw [← Over.comp_left]; simp
  have : IsIso ι[G].left := ⟨ι[G].left, hι, hι⟩
  refine ⟨U ⊓ ι[G].left ⁻¹ᵁ U, hU.inf (hU.preimage_of_isIso _), ⟨hxU, ?_⟩, ?_⟩
  · change ι[G].left (η[G].left _) ∈ U
    rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, GrpObj.one_inv]
  · rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, hι, inf_comm]
    rfl

end AlgebraicGeometry
