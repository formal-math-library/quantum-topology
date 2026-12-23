/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Homology/HomotopyCategory/Pretriangulated.lean
  Copyright (c) 2023 Joël Riou. Authors: Joël Riou
-/
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The two comparison maps of a square of complexes

For `u : X ⟶ Y`, `v : Y ⟶ Z` and a homotopy `H` from `u ≫ v` to zero, the map from the cone of
`u` to `Z` is a homotopy equivalence exactly when the map from `X` to the cocone of `v` is: after
a shift and the rotation of the cone of `u` they are the two components of one morphism of
distinguished triangles whose third component is the identity.

## Main results

* `CochainComplex.isIso_quotient_desc_iff_lift`
-/

universe v u

open CategoryTheory Limits Pretriangulated CochainComplex.HomComplex

noncomputable section

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {X Y Z : CochainComplex A ℤ} (u : X ⟶ Y) (v : Y ⟶ Z) (H : Cochain X Z (-1))
  (hH : δ (-1) 0 H = Cochain.ofHom (u ≫ v))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The shifted map into the cocone is the rotation followed by the map of cones. -/
theorem lift_shift_eq_rotate_map :
    (mappingCocone.lift v u (-H) (by rw [δ_neg, hH, neg_add_cancel]))⟦(1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by lia)).hom.app (mappingCone v) =
      (mappingCone.rotateHomotopyEquiv u).hom ≫
        mappingCone.map (mappingCone.inr u) v (𝟙 Y)
          (mappingCone.desc u H v hH) (by simp) := by
  ext p
  simp [mappingCone.rotateHomotopyEquiv, mappingCone.ext_to_iff _ _ (p + 1) rfl, mappingCone.map,
    mappingCocone.lift, mappingCocone.liftCochain, shiftFunctorCompIsoId,
    mappingCone.lift_f _ _ _ _ _ _ rfl, (Cochain.ofHom u).leftShift_v 1 1 (zero_add 1) p (p + 1) rfl (p + 1) (by lia),
    (mappingCone.inl u).leftShift_v 1 0 (neg_add_cancel 1) p p (add_zero p) (p + 1) (by lia),
    Cochain.rightShift_v _ _ _ _ _ _ _ _ rfl, shiftFunctorAdd'_inv_app_f',
    shiftFunctorZero_hom_app_f]
  have hp : p + 1 + -1 = p := by lia
  constructor <;>
    (rw [← Category.assoc, Cochain.v_comp_XIsoOfEq_hom _ _ _ p _ hp]; simp)

/-- A map is an isomorphism up to homotopy exactly when its shift is. -/
theorem isIso_quotient_map_shift_iff {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ) :
    IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (f⟦n⟧' )) ↔
      IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f) := by
  let Q : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let S := CategoryTheory.shiftFunctor (HomotopyCategory A (ComplexShape.up ℤ)) n
  have e : IsIso ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) n ⋙ Q).map f) ↔ IsIso ((Q ⋙ S).map f) :=
    NatIso.isIso_map_iff ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).commShiftIso n) f
  refine ⟨fun hf => ?_, fun hf => e.2 ?_⟩
  · have hs : IsIso (S.map (Q.map f)) := e.1 hf
    exact isIso_of_reflects_iso (Q.map f) S
  · have hf' : IsIso (Q.map f) := hf
    exact inferInstanceAs (IsIso (S.map (Q.map f)))

variable [HasZeroObject A]

/-- **The map out of the cone is a homotopy equivalence exactly when the map into the cocone
is.** -/
theorem isIso_quotient_desc_iff_lift :
    IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (mappingCone.desc u H v hH)) ↔
      IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        (mappingCocone.lift v u (-H) (by rw [δ_neg, hH, neg_add_cancel]))) := by
  let Q : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let μ := mappingCone.map (mappingCone.inr u) v (𝟙 Y) (mappingCone.desc u H v hH) (by simp)
  have hρ : IsIso (Q.map (mappingCone.rotateHomotopyEquiv u).hom) :=
    (HomotopyCategory.isoOfHomotopyEquiv (mappingCone.rotateHomotopyEquiv u)).isIso_hom
  have e : IsIso (Q.map μ) ↔ IsIso (Q.map (mappingCocone.lift v u (-H)
      (by rw [δ_neg, hH, neg_add_cancel]))) := by
    rw [← isIso_quotient_map_shift_iff (mappingCocone.lift v u _ _) 1]
    have hc : Q.map ((mappingCocone.lift v u (-H) (by rw [δ_neg, hH, neg_add_cancel]))⟦(1 : ℤ)⟧' ) ≫
        Q.map ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by lia)).hom.app (mappingCone v)) =
          Q.map (mappingCone.rotateHomotopyEquiv u).hom ≫ Q.map μ := by
      exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (lift_shift_eq_rotate_map u v H hH)).trans
        (Q.map_comp _ _))
    have hσ : IsIso (Q.map ((shiftFunctorCompIsoId (CochainComplex A ℤ) (-1 : ℤ) 1
        (by lia)).hom.app (mappingCone v))) :=
      (Q.mapIso ((shiftFunctorCompIsoId (CochainComplex A ℤ) (-1 : ℤ) 1 (by lia)).app
        (mappingCone v))).isIso_hom
    constructor
    · intro hμ
      have hi : IsIso (Q.map (mappingCone.rotateHomotopyEquiv u).hom ≫ Q.map μ) := inferInstance
      rw [← hc] at hi
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hσ hi
    · intro hl
      have hi : IsIso (Q.map (mappingCone.rotateHomotopyEquiv u).hom ≫ Q.map μ) :=
        hc ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hl hσ
      exact IsIso.of_isIso_comp_left (Q.map (mappingCone.rotateHomotopyEquiv u).hom) _
  refine Iff.trans ?_ e
  let φ := (Functor.mapTriangle Q).map
    (mappingCone.triangleMap (mappingCone.inr u) v (𝟙 Y) (mappingCone.desc u H v hH) (by simp))
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished (mappingCone.inr u)
  have hT' := HomotopyCategory.mappingCone_triangleh_distinguished v
  have h₁ : IsIso φ.hom₁ := inferInstanceAs (IsIso (Q.map (𝟙 Y)))
  exact ⟨fun h₂ => isIso₃_of_isIso₁₂ φ hT hT' h₁ h₂, fun h₃ => isIso₂_of_isIso₁₃ φ hT hT' h₁ h₃⟩

end CochainComplex
