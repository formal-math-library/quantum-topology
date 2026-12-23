import Canon.CategoryTheory.Bicategory.Monoidal.CuspPath
import Canon.Lemmas.Bicategory.Deloop
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tests for the cusp composites

The cusp composites are computed in the locally discrete monoidal bicategory of a monoidal
category `C`, whose 1-cells are the morphisms of `C` and whose 2-cells are equalities. There the
composites are the two zigzags of `C`, so that an evaluation and a coevaluation admit cusp
isomorphisms exactly when they satisfy the two triangle identities of a duality of `C`.

The example is the plane `ℚ²` with its dual in finite-dimensional rational vector spaces, with
the contraction as evaluation and the canonical element as coevaluation: both composites are
identities. Rescaling the evaluation by `t` rescales both composites by `t`, and with the zero
evaluation no cusp isomorphism exists. Twisting the evaluation or the coevaluation of a duality by
an endomorphism of one of the two objects makes the composite at that object this endomorphism.

A second example has `L = R = ℚ²`, where only the formulas tell the two sides apart: for the
non-symmetric form `⟨v, w⟩ = v₀w₀ + v₀w₁ + v₁w₁` and the diagonal element `e₀⊗e₀ + e₁⊗e₁` the
left composite is `v ↦ Σᵢ ⟨v, eᵢ⟩eᵢ`, the lower shear, and the right composite is
`v ↦ Σᵢ ⟨eᵢ, v⟩eᵢ`, the upper shear.
-/

namespace CategoryTheory.Bicategory.CuspPathSanity

open CategoryTheory Bicategory MonoidalCategory

universe v u

section Monoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- In the locally discrete bicategory of a monoidal category, the left cusp composite of `e` and
`c` is the zigzag `L ⟶ L ⊗ 𝟙 ⟶ L ⊗ (R ⊗ L) ⟶ (L ⊗ R) ⊗ L ⟶ 𝟙 ⊗ L ⟶ L` of the category. -/
theorem leftCuspPath_as {L R : C} (e : L ⊗ R ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ R ⊗ L) :
    ((LocallyDiscrete.monoidalBicategory C).leftCuspPath (L := ⟨L⟩) (R := ⟨R⟩) ⟨e⟩ ⟨c⟩).as =
      (ρ_ L).inv ≫ L ◁ c ≫ (α_ L R L).inv ≫ e ▷ L ≫ (λ_ L).hom := by
  rw [← id_tensorHom, ← tensorHom_id]
  rfl

/-- In the locally discrete bicategory of a monoidal category, the right cusp composite of `e`
and `c` is the zigzag `R ⟶ 𝟙 ⊗ R ⟶ (R ⊗ L) ⊗ R ⟶ R ⊗ (L ⊗ R) ⟶ R ⊗ 𝟙 ⟶ R` of the category. -/
theorem rightCuspPath_as {L R : C} (e : L ⊗ R ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ R ⊗ L) :
    ((LocallyDiscrete.monoidalBicategory C).rightCuspPath (L := ⟨L⟩) (R := ⟨R⟩) ⟨e⟩ ⟨c⟩).as =
      (λ_ R).inv ≫ c ▷ R ≫ (α_ R L R).hom ≫ R ◁ e ≫ (ρ_ R).hom := by
  rw [← id_tensorHom, ← tensorHom_id]
  rfl

/-- An invertible 2-cell from the left cusp composite of `e` and `c` to the identity exists in
the locally discrete bicategory exactly when `e` and `c` satisfy the first triangle identity of a
duality, in the form of Mathlib's `ExactPairing.coevaluation_evaluation'`. -/
theorem nonempty_leftCusp_iso_iff {L R : C} (e : L ⊗ R ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ R ⊗ L) :
    Nonempty ((LocallyDiscrete.monoidalBicategory C).leftCuspPath (L := ⟨L⟩) (R := ⟨R⟩) ⟨e⟩ ⟨c⟩ ≅
        𝟙 (⟨L⟩ : LocallyDiscrete C)) ↔
      L ◁ c ≫ (α_ L R L).inv ≫ e ▷ L = (ρ_ L).hom ≫ (λ_ L).inv := by
  rw [← cancel_epi (ρ_ L).inv, ← cancel_mono (λ_ L).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  rw [← leftCuspPath_as]
  exact ⟨fun ⟨φ⟩ => Discrete.eq_of_hom φ.hom, fun h => ⟨LocallyDiscrete.isoOfEq h⟩⟩

/-- An invertible 2-cell from the right cusp composite of `e` and `c` to the identity exists in
the locally discrete bicategory exactly when `e` and `c` satisfy the second triangle identity of
a duality, in the form of Mathlib's `ExactPairing.evaluation_coevaluation'`. -/
theorem nonempty_rightCusp_iso_iff {L R : C} (e : L ⊗ R ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ R ⊗ L) :
    Nonempty ((LocallyDiscrete.monoidalBicategory C).rightCuspPath (L := ⟨L⟩) (R := ⟨R⟩) ⟨e⟩ ⟨c⟩ ≅
        𝟙 (⟨R⟩ : LocallyDiscrete C)) ↔
      c ▷ R ≫ (α_ R L R).hom ≫ R ◁ e = (λ_ R).hom ≫ (ρ_ R).inv := by
  rw [← cancel_epi (λ_ R).inv, ← cancel_mono (ρ_ R).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  rw [← rightCuspPath_as]
  exact ⟨fun ⟨φ⟩ => Discrete.eq_of_hom φ.hom, fun h => ⟨LocallyDiscrete.isoOfEq h⟩⟩

/-- For a duality of a monoidal category (an exact pairing of `X` with `Y`, evaluation
`Y ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ Y`), the left cusp composite is the identity 1-cell of
`Y`. -/
theorem leftCuspPath_exactPairing (X Y : C) [ExactPairing X Y] :
    (LocallyDiscrete.monoidalBicategory C).leftCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨ε_ X Y⟩ ⟨η_ X Y⟩ = 𝟙 (⟨Y⟩ : LocallyDiscrete C) := by
  refine Discrete.ext ?_
  rw [leftCuspPath_as, ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- For a duality of a monoidal category (an exact pairing of `X` with `Y`), the right cusp
composite is the identity 1-cell of `X`. -/
theorem rightCuspPath_exactPairing (X Y : C) [ExactPairing X Y] :
    (LocallyDiscrete.monoidalBicategory C).rightCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨ε_ X Y⟩ ⟨η_ X Y⟩ = 𝟙 (⟨X⟩ : LocallyDiscrete C) := by
  refine Discrete.ext ?_
  rw [rightCuspPath_as, ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- With the evaluation of a duality twisted by an endomorphism `g` of `Y`, the left cusp
composite is `g`: it depends on the evaluation exactly once, and keeps the direction of `g`. -/
theorem leftCuspPath_twisted_evaluation {X Y : C} [ExactPairing X Y] (g : Y ⟶ Y) :
    ((LocallyDiscrete.monoidalBicategory C).leftCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨g ▷ X ≫ ε_ X Y⟩ ⟨η_ X Y⟩).as = g := by
  refine (leftCuspPath_as C (g ▷ X ≫ ε_ X Y) (η_ X Y)).trans ?_
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← MonoidalCategory.associator_inv_naturality_left_assoc,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc g,
    ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- With the evaluation of a duality twisted by an endomorphism `f` of `X`, the right cusp
composite is `f`: it depends on the evaluation exactly once, and keeps the direction of `f`. -/
theorem rightCuspPath_twisted_evaluation {X Y : C} [ExactPairing X Y] (f : X ⟶ X) :
    ((LocallyDiscrete.monoidalBicategory C).rightCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨Y ◁ f ≫ ε_ X Y⟩ ⟨η_ X Y⟩).as = f := by
  refine (rightCuspPath_as C (Y ◁ f ≫ ε_ X Y) (η_ X Y)).trans ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc f, ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- With the coevaluation of a duality twisted by an endomorphism `g` of `Y`, the left cusp
composite is again `g`. -/
theorem leftCuspPath_twisted_coevaluation {X Y : C} [ExactPairing X Y] (g : Y ⟶ Y) :
    ((LocallyDiscrete.monoidalBicategory C).leftCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨ε_ X Y⟩ ⟨η_ X Y ≫ X ◁ g⟩).as = g := by
  refine (leftCuspPath_as C (ε_ X Y) (η_ X Y ≫ X ◁ g)).trans ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
    ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- With the coevaluation of a duality twisted by an endomorphism `f` of `X`, the right cusp
composite is again `f`. -/
theorem rightCuspPath_twisted_coevaluation {X Y : C} [ExactPairing X Y] (f : X ⟶ X) :
    ((LocallyDiscrete.monoidalBicategory C).rightCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨ε_ X Y⟩ ⟨η_ X Y ≫ f ▷ Y⟩).as = f := by
  refine (rightCuspPath_as C (ε_ X Y) (η_ X Y ≫ f ▷ Y)).trans ?_
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, ExactPairing.evaluation_coevaluation_assoc]
  simp

end Monoidal

section Linear

variable (k : Type*) [Semiring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left cusp composite is linear in the evaluation: with the evaluation of a duality
rescaled by `t`, it is `t` times the identity. -/
theorem leftCuspPath_smul_exactPairing (t : k) (X Y : C) [ExactPairing X Y] :
    ((LocallyDiscrete.monoidalBicategory C).leftCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨t • ε_ X Y⟩ ⟨η_ X Y⟩).as = t • 𝟙 Y := by
  rw [leftCuspPath_as, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, ← leftCuspPath_as, leftCuspPath_exactPairing]
  rfl

/-- The right cusp composite is linear in the evaluation: with the evaluation of a duality
rescaled by `t`, it is `t` times the identity. -/
theorem rightCuspPath_smul_exactPairing (t : k) (X Y : C) [ExactPairing X Y] :
    ((LocallyDiscrete.monoidalBicategory C).rightCuspPath (L := ⟨Y⟩) (R := ⟨X⟩)
      ⟨t • ε_ X Y⟩ ⟨η_ X Y⟩).as = t • 𝟙 X := by
  rw [rightCuspPath_as, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, ← rightCuspPath_as, rightCuspPath_exactPairing]
  rfl

end Linear

section Plane

/-- The plane `ℚ²`, a finite-dimensional rational vector space. -/
abbrev plane : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The dual `(ℚ²)*` of the plane. -/
abbrev planeDual : FGModuleCat ℚ := FGModuleCat.FGModuleCatDual ℚ plane

/-- The identity of the plane is not zero: the plane is not a zero object. -/
theorem id_plane_ne_zero : 𝟙 plane ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : plane ⟶ plane => f.hom.hom (fun _ => (1 : ℚ)) 0) h
  exact one_ne_zero h1

/-- The identity of the dual of the plane is not zero: the dual is not a zero object. -/
theorem id_planeDual_ne_zero : 𝟙 planeDual ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : planeDual ⟶ planeDual =>
    (show Module.Dual ℚ (Fin 2 → ℚ) from f.hom.hom (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))
      (fun _ => (1 : ℚ))) h
  exact one_ne_zero h1

/-- The example `⟨(ℚ²)*, ℚ²⟩` in rational vector spaces, with the contraction
`(ℚ²)* ⊗ ℚ² ⟶ ℚ` as evaluation and the canonical element `ℚ ⟶ ℚ² ⊗ (ℚ²)*` as coevaluation: the
left cusp composite is the identity 1-cell of `(ℚ²)*`. -/
theorem plane_leftCuspPath :
    (LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).leftCuspPath
      (L := ⟨planeDual⟩) (R := ⟨plane⟩)
      ⟨FGModuleCat.FGModuleCatEvaluation ℚ plane⟩ ⟨FGModuleCat.FGModuleCatCoevaluation ℚ plane⟩ = 𝟙 _ :=
  leftCuspPath_exactPairing (FGModuleCat ℚ) plane planeDual

/-- The example `⟨(ℚ²)*, ℚ²⟩` in rational vector spaces: the right cusp composite of the
contraction and the canonical element is the identity 1-cell of `ℚ²`. -/
theorem plane_rightCuspPath :
    (LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).rightCuspPath
      (L := ⟨planeDual⟩) (R := ⟨plane⟩)
      ⟨FGModuleCat.FGModuleCatEvaluation ℚ plane⟩ ⟨FGModuleCat.FGModuleCatCoevaluation ℚ plane⟩ = 𝟙 _ :=
  rightCuspPath_exactPairing (FGModuleCat ℚ) plane planeDual

/-- With the contraction rescaled by a rational number `t` and the canonical element as
coevaluation, a cusp isomorphism from the left cusp composite to the identity of `(ℚ²)*` exists
exactly when `t = 1`; for `t = 0`, the zero evaluation, there is none. -/
theorem plane_nonempty_leftCusp_iso_smul_iff (t : ℚ) :
    Nonempty ((LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).leftCuspPath
        (L := ⟨planeDual⟩) (R := ⟨plane⟩)
        ⟨t • FGModuleCat.FGModuleCatEvaluation ℚ plane⟩ ⟨FGModuleCat.FGModuleCatCoevaluation ℚ plane⟩ ≅
        𝟙 (⟨planeDual⟩ : LocallyDiscrete (FGModuleCat ℚ))) ↔ t = 1 := by
  have key := leftCuspPath_smul_exactPairing ℚ (FGModuleCat ℚ) t plane planeDual
  constructor
  · rintro ⟨φ⟩
    have h : t • 𝟙 planeDual = 𝟙 planeDual := key.symm.trans (Discrete.eq_of_hom φ.hom)
    by_contra ht
    have h0 : (t - 1) • 𝟙 planeDual = 0 := by rw [sub_smul, h, one_smul, sub_self]
    exact id_planeDual_ne_zero ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht))
  · rintro rfl
    exact ⟨LocallyDiscrete.isoOfEq (key.trans (one_smul ℚ _))⟩

/-- With the contraction rescaled by a rational number `t` and the canonical element as
coevaluation, a cusp isomorphism from the right cusp composite to the identity of `ℚ²` exists
exactly when `t = 1`; for `t = 0`, the zero evaluation, there is none. -/
theorem plane_nonempty_rightCusp_iso_smul_iff (t : ℚ) :
    Nonempty ((LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).rightCuspPath
        (L := ⟨planeDual⟩) (R := ⟨plane⟩)
        ⟨t • FGModuleCat.FGModuleCatEvaluation ℚ plane⟩ ⟨FGModuleCat.FGModuleCatCoevaluation ℚ plane⟩ ≅
        𝟙 (⟨plane⟩ : LocallyDiscrete (FGModuleCat ℚ))) ↔ t = 1 := by
  have key := rightCuspPath_smul_exactPairing ℚ (FGModuleCat ℚ) t plane planeDual
  constructor
  · rintro ⟨φ⟩
    have h : t • 𝟙 plane = 𝟙 plane := key.symm.trans (Discrete.eq_of_hom φ.hom)
    by_contra ht
    have h0 : (t - 1) • 𝟙 plane = 0 := by rw [sub_smul, h, one_smul, sub_self]
    exact id_plane_ne_zero ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht))
  · rintro rfl
    exact ⟨LocallyDiscrete.isoOfEq (key.trans (one_smul ℚ _))⟩

end Plane

section Shear

open scoped TensorProduct

/-- The plane `ℚ²` as a rational vector space, in the role of both objects `L` and `R`. -/
abbrev selfPlane : ModuleCat ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The bilinear form `⟨v, w⟩ = v₀w₀ + v₀w₁ + v₁w₁` on the plane, which is not symmetric. -/
def shearForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 0 + v 0 * w 1 + v 1 * w 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The evaluation `v ⊗ w ↦ ⟨v, w⟩`. -/
def shearEv : selfPlane ⊗ selfPlane ⟶ 𝟙_ (ModuleCat ℚ) :=
  ModuleCat.ofHom (TensorProduct.lift shearForm)

/-- The basis vector `eᵢ` of the plane. -/
abbrev basisVec (i : Fin 2) : Fin 2 → ℚ := Pi.single i 1

/-- The coevaluation `1 ↦ e₀ ⊗ e₀ + e₁ ⊗ e₁`. -/
noncomputable def diagonalCoev : 𝟙_ (ModuleCat ℚ) ⟶ selfPlane ⊗ selfPlane :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
    (basisVec 0 ⊗ₜ basisVec 0 + basisVec 1 ⊗ₜ basisVec 1))

/-- On the self-paired plane the left cusp composite sends `v` to `Σᵢ ⟨v, eᵢ⟩eᵢ`, that is
`(v₀, v₁) ↦ (v₀, v₀ + v₁)`: the vector enters the first place of the evaluation. -/
theorem shear_leftCuspPath_apply (v : Fin 2 → ℚ) :
    ((LocallyDiscrete.monoidalBicategory (ModuleCat ℚ)).leftCuspPath
      (L := ⟨selfPlane⟩) (R := ⟨selfPlane⟩) ⟨shearEv⟩ ⟨diagonalCoev⟩).as.hom v =
      ![v 0, v 0 + v 1] := by
  rw [leftCuspPath_as]
  show TensorProduct.lid ℚ _ (TensorProduct.map (TensorProduct.lift shearForm) LinearMap.id
    ((TensorProduct.assoc ℚ _ _ _).symm (v ⊗ₜ[ℚ] ((1 : ℚ) •
      (basisVec 0 ⊗ₜ[ℚ] basisVec 0 + basisVec 1 ⊗ₜ[ℚ] basisVec 1))))) = _
  simp only [one_smul, TensorProduct.tmul_add, map_add, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lid_tmul, LinearMap.id_apply]
  funext i
  fin_cases i <;> simp [shearForm, basisVec]

/-- On the self-paired plane the right cusp composite sends `v` to `Σᵢ ⟨eᵢ, v⟩eᵢ`, that is
`(v₀, v₁) ↦ (v₀ + v₁, v₁)`: the vector enters the second place of the evaluation. -/
theorem shear_rightCuspPath_apply (v : Fin 2 → ℚ) :
    ((LocallyDiscrete.monoidalBicategory (ModuleCat ℚ)).rightCuspPath
      (L := ⟨selfPlane⟩) (R := ⟨selfPlane⟩) ⟨shearEv⟩ ⟨diagonalCoev⟩).as.hom v =
      ![v 0 + v 1, v 1] := by
  rw [rightCuspPath_as]
  show TensorProduct.rid ℚ _ (TensorProduct.map LinearMap.id (TensorProduct.lift shearForm)
    (TensorProduct.assoc ℚ _ _ _ (((1 : ℚ) •
      (basisVec 0 ⊗ₜ[ℚ] basisVec 0 + basisVec 1 ⊗ₜ[ℚ] basisVec 1)) ⊗ₜ[ℚ] v))) = _
  simp only [one_smul, TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.rid_tmul, LinearMap.id_apply]
  funext i
  fin_cases i <;> simp [shearForm, basisVec]

end Shear

section Deloop

open BraidedHomomorphismAxiomsSanity

/-- The delooping of `ℤ/2`: one object, one 1-cell `⋆`, and the two permutations of `Bool` as
2-cells. For `e = c = ⋆` both cusp composites are `⋆`, the identity 1-cell, and the permutation
`swap` is an invertible 2-cell from each of them to the identity: cusp isomorphisms that are not
identity 2-cells. -/
theorem deloop_cusp_isos :
    ∃ (α : monoidalOne.leftCuspPath (L := pt) (R := pt) (SingleObj.star _) (SingleObj.star _) ≅
        𝟙 pt)
      (β : monoidalOne.rightCuspPath (L := pt) (R := pt) (SingleObj.star _) (SingleObj.star _) ≅
        𝟙 pt),
      α.hom = (Equiv.swap false true : Equiv.Perm Bool) ∧
        β.hom = (Equiv.swap false true : Equiv.Perm Bool) ∧ α.hom ≠ 𝟙 _ ∧ β.hom ≠ 𝟙 _ :=
  ⟨⟨sw, (show Equiv.Perm Bool from sw⁻¹), inv_mul_cancel sw, mul_inv_cancel sw⟩,
    ⟨sw, (show Equiv.Perm Bool from sw⁻¹), inv_mul_cancel sw, mul_inv_cancel sw⟩, rfl, rfl,
    swap_ne_one, swap_ne_one⟩

end Deloop

end CategoryTheory.Bicategory.CuspPathSanity
