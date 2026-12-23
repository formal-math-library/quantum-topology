/-
Degrees of 2-cells over the unit object and the tensor product.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Degree
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# Degrees and the tensor product

Let `I` be the unit object of a tensor product. If `X` and `Y` are pointed then so is `X ⊗ Y`, by
`X ⊗ Y ⟶ I ⊗ I ⟶ I`, and the tensor product of marked 1-cells is marked. The degree of a tensor
product of 2-cells is the product of their degrees, and the constraints of the tensor product have
degree one.

## Main results

* `ComplementaryLemmas.UnitCoherence.tensor_act`: scalars of the unit in both factors of a tensor product.
* `ComplementaryLemmas.UnitCoherence.deg_tensor`: the degree of a tensor product.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

open Pointed (point)
open Marked (mark)

variable {M : Type u} [Bicategory.{w, v} M]

/-- The constraint of a pseudofunctor at a composite of two triangles over an object. -/
theorem mapComp_triangles {B : Type*} [Bicategory B] (F : B ⥤ᵖ M) {a b c d : B} (f : a ⟶ b)
    (g : b ⟶ c) (q : c ⟶ d) {p : b ⟶ d} {r : a ⟶ d} (m : g ≫ q ⟶ p) (n : f ≫ p ⟶ r) :
    (F.mapComp f g).inv ▷ F.map q ≫ (F.mapComp (f ≫ g) q).inv ≫
        F.map₂ ((α_ f g q).hom ≫ f ◁ m ≫ n) =
      (α_ _ _ _).hom ≫ F.map f ◁ ((F.mapComp g q).inv ≫ F.map₂ m) ≫ (F.mapComp f p).inv ≫
        F.map₂ n := by
  simp [F.map₂_associator, F.map₂_whisker_left]

/-- The unit constraint of a pseudofunctor at a triangle over an object. -/
theorem mapId_triangle {B : Type*} [Bicategory B] (F : B ⥤ᵖ M) {a d : B} (q : a ⟶ d) :
    (F.mapId a).hom ▷ F.map q ≫ (λ_ (F.map q)).hom =
      (F.mapComp (𝟙 a) q).inv ≫ F.map₂ (λ_ q).hom := by
  simp [F.map₂_left_unitor]

/-- Conjugation carries the action of a scalar to the action of this scalar. -/
theorem act_conj {I X : M} {t t' : X ⟶ I} (e : t ≅ t') (a : Scalar I) :
    e.hom ≫ act t' a ≫ e.inv = act t a := by
  rw [← Category.assoc, act_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A 2-cell that is conjugate to the action of a scalar is the action of this scalar. -/
theorem eq_act_of_conj {I X : M} {t t' : X ⟶ I} (e : t ≅ t') {a : Scalar I} {ζ : t ⟶ t}
    (h : ζ ≫ e.hom = e.hom ≫ act t' a) : ζ = act t a := by
  rw [← act_conj e, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

variable {S : TensorAssociator M}

/-- An isomorphism between the two unitors at the unit object. -/
class UnitorMark (U : TensorUnit S) where
  /-- The isomorphism. -/
  iso (U) : U.rApp U.unit ≅ U.lApp U.unit

variable {U : TensorUnit S}

/-- A scalar in the second factor acts through the left unitor. -/
theorem tensor_scalar_right (b : Scalar U.unit) :
    tensorMap₂ S.tensor (𝟙 (𝟙 U.unit)) b.cell ▷ U.lApp U.unit = act _ b :=
  eq_act_of_conj (U.lNat (𝟙 U.unit) ≪≫ ρ_ _) (by
    have h : tensorMap₂ S.tensor (𝟙 (𝟙 U.unit)) b.cell ▷ U.lApp U.unit ≫
        (U.lNat (𝟙 U.unit)).hom = (U.lNat (𝟙 U.unit)).hom ≫ U.lApp U.unit ◁ b.cell :=
      U.leftUnitor.hom.naturality_naturality b.cell
    simp [reassoc_of% h, act])

/-- A scalar in the first factor acts through the left unitor. -/
theorem tensor_scalar_left [UnitorMark U] (a : Scalar U.unit) :
    tensorMap₂ S.tensor a.cell (𝟙 (𝟙 U.unit)) ▷ U.lApp U.unit = act _ a :=
  eq_act_of_conj (whiskerLeftIso _ (UnitorMark.iso U).symm ≪≫ U.rNat (𝟙 U.unit) ≪≫ ρ_ _) (by
    have h : tensorMap₂ S.tensor a.cell (𝟙 (𝟙 U.unit)) ▷ U.rApp U.unit ≫
        (U.rNat (𝟙 U.unit)).hom = (U.rNat (𝟙 U.unit)).hom ≫ U.rApp U.unit ◁ a.cell :=
      U.rightUnitor.hom.naturality_naturality a.cell
    have e := whisker_exchange (tensorMap₂ S.tensor a.cell (𝟙 (𝟙 U.unit))) (UnitorMark.iso U).inv
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [← reassoc_of% e, reassoc_of% h]
    simp [act])

/-- A pair of scalars acts through the left unitor by its product. -/
theorem tensor_scalar [UnitorMark U] (a b : Scalar U.unit) :
    tensorMap₂ S.tensor a.cell b.cell ▷ U.lApp U.unit = act _ (a * b) := by
  have h : tensorMap₂ S.tensor a.cell b.cell =
      tensorMap₂ S.tensor a.cell (𝟙 (𝟙 U.unit)) ≫ tensorMap₂ S.tensor (𝟙 (𝟙 U.unit)) b.cell := by
    rw [← S.tensor.map₂_comp]
    exact congrArg S.tensor.map₂ (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
  rw [h, comp_whiskerRight, tensor_scalar_left, tensor_scalar_right, act_mul]

/-- A pair of actions of scalars acts through the left unitor by the product of the scalars. -/
theorem tensor_act [UnitorMark U] {X Y : M} (t : X ⟶ U.unit) (t' : Y ⟶ U.unit)
    (a b : Scalar U.unit) :
    tensorMap₂ S.tensor (act t a) (act t' b) ▷ U.lApp U.unit =
      act (S.tensorHom t t' ≫ U.lApp U.unit) (a * b) := by
  let c : S.tensorHom t t' ≅ S.tensorHom t t' ≫ S.tensorHom (𝟙 _) (𝟙 _) :=
    S.tensorHomIso (ρ_ t).symm (ρ_ t').symm ≪≫ (tensorator S.tensor t (𝟙 _) t' (𝟙 _)).symm
  have h : tensorMap₂ S.tensor (act t a) (act t' b) =
      c.hom ≫ S.tensorHom t t' ◁ tensorMap₂ S.tensor a.cell b.cell ≫ c.inv := by
    have e := S.tensor.map₂_whisker_left (show (X, Y) ⟶ (U.unit, U.unit) from t ×ₘ t')
      (show 𝟙 (U.unit, U.unit) ⟶ 𝟙 (U.unit, U.unit) from a.cell ×ₘ b.cell)
    change S.tensor.map₂ ((ρ_ (show (X, Y) ⟶ (U.unit, U.unit) from t ×ₘ t')).inv ≫
      (show (X, Y) ⟶ (U.unit, U.unit) from t ×ₘ t') ◁
        (show 𝟙 (U.unit, U.unit) ⟶ 𝟙 (U.unit, U.unit) from a.cell ×ₘ b.cell) ≫
      (ρ_ (show (X, Y) ⟶ (U.unit, U.unit) from t ×ₘ t')).hom) = _
    rw [S.tensor.map₂_comp, S.tensor.map₂_comp, e]
    simp only [c, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
    rfl
  refine eq_act_of_conj (whiskerRightIso c _ ≪≫ α_ _ _ _) ?_
  rw [h, ← whiskerLeft_act, ← tensor_scalar]
  simp

section Marked

variable {X X' X'' Y Y' Y'' : M} [Pointed U.unit X] [Pointed U.unit X'] [Pointed U.unit X'']
  [Pointed U.unit Y] [Pointed U.unit Y'] [Pointed U.unit Y'']

/-- A tensor product of pointed objects is pointed. -/
instance pointedTensor (X Y : M) [Pointed U.unit X] [Pointed U.unit Y] :
    Pointed U.unit (S.tensorObj X Y) :=
  ⟨S.tensorHom (point U.unit X) (point U.unit Y) ≫ U.lApp U.unit,
    IsEquivalence.comp (SymBicatGeneral.isEquivalence_tensorHom S
      (Pointed.isEquivalence U.unit X) (Pointed.isEquivalence U.unit Y))
      (FurtherNotions.UnitUnique.isEquivalence_lApp U U.unit)⟩

/-- A tensor product of marked 1-cells is marked. -/
instance markedTensor (f : X ⟶ X') (g : Y ⟶ Y') [Marked U.unit f] [Marked U.unit g] :
    Marked U.unit (S.tensorHom f g) :=
  ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator S.tensor f (point U.unit X') g
    (point U.unit Y') ≪≫ S.tensorHomIso (mark U.unit f) (mark U.unit g)) (U.lApp U.unit)⟩

/-- The degree of a tensor product is the product of the degrees. -/
@[simp] theorem deg_tensor [UnitorMark U] {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} [Marked U.unit f]
    [Marked U.unit f'] [Marked U.unit g] [Marked U.unit g'] (η : f ⟶ f') (θ : g ⟶ g') :
    deg U.unit (tensorMap₂ S.tensor η θ) = deg U.unit η * deg U.unit θ := by
  refine deg_eq ?_
  have h : tensorMap₂ S.tensor η θ ▷ S.tensorHom (point U.unit X') (point U.unit Y') ≫
      (tensorator S.tensor f' (point U.unit X') g' (point U.unit Y')).hom ≫
      tensorMap₂ S.tensor (mark U.unit f').hom (mark U.unit g').hom =
      (tensorator S.tensor f (point U.unit X') g (point U.unit Y')).hom ≫
      tensorMap₂ S.tensor (mark U.unit f).hom (mark U.unit g).hom ≫
      tensorMap₂ S.tensor (act (point U.unit X) (deg U.unit η))
        (act (point U.unit Y) (deg U.unit θ)) := by
    have e := S.tensor.map₂_whisker_right (show ((f ×ₘ g : (X, Y) ⟶ (X', Y')) ⟶ f' ×ₘ g') from
      η ×ₘ θ) (show (X', Y') ⟶ (U.unit, U.unit) from point U.unit X' ×ₘ point U.unit Y')
    have e' : tensorMap₂ S.tensor (η ▷ point U.unit X') (θ ▷ point U.unit Y') ≫
        tensorMap₂ S.tensor (mark U.unit f').hom (mark U.unit g').hom =
        tensorMap₂ S.tensor (mark U.unit f).hom (mark U.unit g).hom ≫
      tensorMap₂ S.tensor (act (point U.unit X) (deg U.unit η))
        (act (point U.unit Y) (deg U.unit θ)) := by
      rw [← S.tensor.map₂_comp, ← S.tensor.map₂_comp]
      exact congrArg S.tensor.map₂ (Prod.ext (deg_spec η) (deg_spec θ))
    have e'' : tensorMap₂ S.tensor (η ▷ point U.unit X') (θ ▷ point U.unit Y') =
        (tensorator S.tensor f (point U.unit X') g (point U.unit Y')).inv ≫
          tensorMap₂ S.tensor η θ ▷ S.tensorHom (point U.unit X') (point U.unit Y') ≫
            (tensorator S.tensor f' (point U.unit X') g' (point U.unit Y')).hom := e
    rw [← e', e'']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change tensorMap₂ S.tensor η θ ▷ (S.tensorHom (point U.unit X') (point U.unit Y') ≫
        U.lApp U.unit) ≫ (α_ _ _ _).inv ≫
      ((tensorator S.tensor f' (point U.unit X') g' (point U.unit Y')).hom ≫
        tensorMap₂ S.tensor (mark U.unit f').hom (mark U.unit g').hom) ▷ U.lApp U.unit =
    ((α_ _ _ _).inv ≫ ((tensorator S.tensor f (point U.unit X') g (point U.unit Y')).hom ≫
        tensorMap₂ S.tensor (mark U.unit f).hom (mark U.unit g).hom) ▷ U.lApp U.unit) ≫
      act (S.tensorHom (point U.unit X) (point U.unit Y) ≫ U.lApp U.unit) _
  rw [← tensor_act, associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
  simp

/-- The tensorators have degree one. -/
@[simp] theorem deg_tensorator_hom (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    [Marked U.unit f] [Marked U.unit f'] [Marked U.unit g] [Marked U.unit g'] :
    deg U.unit (tensorator S.tensor f f' g g').hom = 1 := by
  refine deg_eq ?_
  have h : (tensorator S.tensor f f' g g').hom ▷ S.tensorHom (point U.unit X'')
        (point U.unit Y'') ≫
      (tensorator S.tensor (f ≫ f') (point U.unit X'') (g ≫ g') (point U.unit Y'')).hom ≫
        tensorMap₂ S.tensor (mark U.unit (f ≫ f')).hom (mark U.unit (g ≫ g')).hom =
      (α_ _ _ _).hom ≫ S.tensorHom f g ◁ ((tensorator S.tensor f' (point U.unit X'') g'
        (point U.unit Y'')).hom ≫ tensorMap₂ S.tensor (mark U.unit f').hom (mark U.unit g').hom) ≫
      (tensorator S.tensor f (point U.unit X') g (point U.unit Y')).hom ≫
        tensorMap₂ S.tensor (mark U.unit f).hom (mark U.unit g).hom :=
    mapComp_triangles S.tensor (show (X, Y) ⟶ (X', Y') from f ×ₘ g)
      (show (X', Y') ⟶ (X'', Y'') from f' ×ₘ g')
      (show (X'', Y'') ⟶ (U.unit, U.unit) from point U.unit X'' ×ₘ point U.unit Y'')
      (p := point U.unit X' ×ₘ point U.unit Y') (r := point U.unit X ×ₘ point U.unit Y)
      ((mark U.unit f').hom ×ₘ (mark U.unit g').hom) ((mark U.unit f).hom ×ₘ (mark U.unit g).hom)
  change (tensorator S.tensor f f' g g').hom ▷ (S.tensorHom (point U.unit X'')
        (point U.unit Y'') ≫ U.lApp U.unit) ≫ (α_ _ _ _).inv ≫
      ((tensorator S.tensor (f ≫ f') (point U.unit X'') (g ≫ g') (point U.unit Y'')).hom ≫
        tensorMap₂ S.tensor (mark U.unit (f ≫ f')).hom (mark U.unit (g ≫ g')).hom) ▷
          U.lApp U.unit =
    ((α_ _ _ _).hom ≫ S.tensorHom f g ◁ ((α_ _ _ _).inv ≫ ((tensorator S.tensor f'
        (point U.unit X'') g' (point U.unit Y'')).hom ≫
          tensorMap₂ S.tensor (mark U.unit f').hom (mark U.unit g').hom) ▷ U.lApp U.unit) ≫
      (α_ _ _ _).inv ≫ ((tensorator S.tensor f (point U.unit X') g (point U.unit Y')).hom ≫
        tensorMap₂ S.tensor (mark U.unit f).hom (mark U.unit g).hom) ▷ U.lApp U.unit) ≫ act _ 1
  rw [act_one, associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
  simp

/-- The unit comparisons of the tensor product have degree one. -/
@[simp] theorem deg_tensorIdIso_hom (X Y : M) [Pointed U.unit X] [Pointed U.unit Y] :
    deg U.unit (S.tensorIdIso X Y).hom = 1 := by
  refine deg_eq ?_
  have h : (S.tensorIdIso X Y).hom ▷ S.tensorHom (point U.unit X) (point U.unit Y) ≫
      (λ_ _).hom = (tensorator S.tensor (𝟙 X) (point U.unit X) (𝟙 Y) (point U.unit Y)).hom ≫
        tensorMap₂ S.tensor (mark U.unit (𝟙 X)).hom (mark U.unit (𝟙 Y)).hom :=
    mapId_triangle S.tensor (show (X, Y) ⟶ (U.unit, U.unit) from point U.unit X ×ₘ point U.unit Y)
  change (S.tensorIdIso X Y).hom ▷ (S.tensorHom (point U.unit X) (point U.unit Y) ≫
      U.lApp U.unit) ≫ (λ_ _).hom =
    ((α_ _ _ _).inv ≫ ((tensorator S.tensor (𝟙 X) (point U.unit X) (𝟙 Y) (point U.unit Y)).hom ≫
        tensorMap₂ S.tensor (mark U.unit (𝟙 X)).hom (mark U.unit (𝟙 Y)).hom) ▷ U.lApp U.unit) ≫
      act _ 1
  rw [act_one, ← h]
  simp

end Marked

end ComplementaryLemmas.UnitCoherence
