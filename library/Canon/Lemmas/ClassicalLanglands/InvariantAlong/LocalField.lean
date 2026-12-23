/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields
import Canon.Lemmas.AlgebraicGeometry.SpecDerivation
import Canon.Lemmas.DerivedGeometry.VectorFields

/-!
# Derivations of an affine open and sections of a submodule

A derivation of the functions on an affine open of a smooth scheme is near each point a vector
field, and a section of a D-module that is locally in the image of a monomorphism is in the image.

## Main results

* `ClassicalLanglands.exists_vectorField_of_derivation`
* `ClassicalLanglands.mem_range_app_of_locally`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}

/-- A derivation of the functions on an affine open of a smooth scheme is a vector field near each
point. -/
theorem exists_vectorField_of_derivation [CharZero k] [Smooth Z.hom] {A : Z.left.Opens}
    (hA : IsAffineOpen A) (D : Derivation k Γ(Z.left, A) Γ(Z.left, A)) {x : Z.left} (hx : x ∈ A) :
    ∃ (W : Z.left.Opens) (h : W ≤ A), x ∈ W ∧ IsAffineOpen W ∧
      ∃ v : differentialOperatorsOn Z W, IsVectorField v ∧
        ∀ b, v.1 ⟨W, le_rfl⟩ (restrictSections Z h b) = restrictSections Z h (D b) := by
  classical
  obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem Z x
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter hA hU x ⟨hx, hxU⟩
  obtain ⟨W, hW, hxW, hWA, M, hloc, ⟨e⟩⟩ :
      ∃ (W : Z.left.Opens) (_ : IsAffineOpen W) (_ : x ∈ W) (h : W ≤ A)
        (M : Submonoid Γ(Z.left, A)),
        (letI := restrictionAlgebra Z h; IsLocalization M Γ(Z.left, W)) ∧
          Nonempty (CoordinateSystem k Γ(Z.left, W) (Fin n)) := by
    refine ⟨Z.left.basicOpen a, hA.basicOpen a, hxa, Z.left.basicOpen_le a, Submonoid.powers a,
      hA.isLocalization_basicOpen a, ?_⟩
    rw [hab]
    exact ⟨basicOpenCoordinates Z hU b c⟩
  let := restrictionAlgebra Z hWA
  have := isScalarTower_restriction Z hWA
  let δ : Derivation k Γ(Z.left, W) Γ(Z.left, W) :=
    Derivation.mk'
      { toFun := D.localize M
        map_add' := map_add _
        map_smul' := fun r b => by
          rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def, Derivation.localize_mul,
            IsScalarTower.algebraMap_apply k Γ(Z.left, A) Γ(Z.left, W),
            Derivation.localize_algebraMap, D.map_algebraMap, map_zero, zero_mul, add_zero] }
      fun a b => by
        change D.localize M (a * b) = a * D.localize M b + b * D.localize M a
        rw [Derivation.localize_mul, mul_comm b]
  refine ⟨W, hWA, hxW, hW, ∑ i, mulOn Z W (δ (e.coord i)) * (differentialFrameOn Z hW e).op i,
    ?_, fun b => ?_⟩
  · intro V a b
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (IsVectorField.mulOn_mul (isVectorField_restrictOperators_op hW e le_rfl i) _ V a b)
  · rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
    refine Eq.trans ?_ (Derivation.localize_algebraMap M D b)
    refine Eq.trans ?_ (DFunLike.congr_fun (e.derivation_eq_sum δ) _).symm
    refine Eq.trans ?_ ((congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k)
      (A := Γ(Z.left, W)) (M := Γ(Z.left, W))) _ _) _).trans (Finset.sum_apply _ _ _)).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    change restrictSections Z le_rfl _ * ((differentialFrameOn Z hW e).op i).1 ⟨W, le_rfl⟩ _ = _
    rw [restrictSections_self, differentialFrameOn_op_apply]
    rfl

/-- A section locally in the image of a monomorphism is in the image. -/
theorem mem_range_app_of_locally {L N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (g : L ⟶ N) [Mono g] {V : Z.left.Opens} (z : DSections N V)
    (h : ∀ x ∈ V, ∃ (W : Z.left.Opens) (hW : W ≤ V), x ∈ W ∧
      restrictDSection N hW z ∈ Set.range (g.val.app (op W))) :
    z ∈ Set.range (g.val.app (op V)) := by
  choose W hW hxW y hy using fun x : V => h x x.2
  let F : TopCat.Sheaf Ab.{u} Z.left.toTopCat :=
    ⟨((forgetAction Z).obj L).presheaf, Scheme.Modules.isSheaf _⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' W V (fun x => homOfLE (hW x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) y fun i j => app_injective_of_mono g _ <| by
      refine (PresheafOfModules.naturality_apply g.val (homOfLE inf_le_left).op (y i)).trans ?_
      refine Eq.trans ?_ (PresheafOfModules.naturality_apply g.val (homOfLE inf_le_right).op
        (y j)).symm
      refine (congrArg (restrictDSection N inf_le_left) (hy i)).trans
        (Eq.trans ?_ (congrArg (restrictDSection N inf_le_right) (hy j)).symm)
      exact (restrictDSection_restrictDSection _ _ _).trans
        (restrictDSection_restrictDSection _ _ _).symm
  refine ⟨t, dSections_ext_nhds fun x hx => ⟨W ⟨x, hx⟩, hW _, hxW ⟨x, hx⟩, ?_⟩⟩
  exact (PresheafOfModules.naturality_apply g.val (homOfLE (hW ⟨x, hx⟩)).op t).symm.trans
    ((congrArg (g.val.app (op (W ⟨x, hx⟩))) (ht ⟨x, hx⟩)).trans (hy ⟨x, hx⟩))

end ClassicalLanglands

end
