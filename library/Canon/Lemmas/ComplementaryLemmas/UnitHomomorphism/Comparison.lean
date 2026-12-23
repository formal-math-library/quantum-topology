/-
The tensor comparison of the loops at the unit of a monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Loops
import Canon.Lemmas.Supplements.UnitorsIso
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.StatementNotions.Trifunctor.SetHomomorphism
import Mathlib.Algebra.Group.PUnit

/-!
# The tensor comparison at the unit

The loops at the unit of a monoidal bicategory act in the same way through both factors of a tensor
product of the unit with itself.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The tensor product of two identities of the unit is an identity. -/
abbrev tensorUnitId : M.tensorHom (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) ≅
    𝟙 (M.tensorObj M.tensorUnit.unit M.tensorUnit.unit) :=
  M.tensorHomIso (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit)) ≪≫
    M.tensorIdIso M.tensorUnit.unit M.tensorUnit.unit

/-- The square of the left unitor of the unit at identities. -/
abbrev unitorSquare (f : M.tensorObj M.tensorUnit.unit M.tensorUnit.unit ⟶ M.tensorUnit.unit) :
    M.tensorHom (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) ≫ f ≅ f ≫ 𝟙 M.tensorUnit.unit :=
  comparisonSquare (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit))
    (Iso.refl (𝟙 M.tensorUnit.unit)) f

/-- A loop in the second factor moves to the tensor product. -/
theorem loop_right (x : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit) :
    M.tensor.map₂ (𝟙 (𝟙 M.tensorUnit.unit) ×ₘ x) ▷ M.tensorUnit.lApp M.tensorUnit.unit ≫
      (unitorSquare M _).hom =
      (unitorSquare M _).hom ≫ M.tensorUnit.lApp M.tensorUnit.unit ◁ x := by
  have h := M.tensorUnit.leftUnitor.hom.naturality_naturality x
  have e : M.tensorUnit.leftUnitor.hom.naturality (𝟙 M.tensorUnit.unit) = unitorSquare M _ :=
    tensor_lNat_eq_unitSquare (M := M) (Iso.refl (𝟙 M.tensorUnit.unit))
  rw [e] at h
  exact h

/-- A loop in the first factor moves to the tensor product. -/
theorem loop_left (x : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit) :
    M.tensor.map₂ (x ×ₘ 𝟙 (𝟙 M.tensorUnit.unit)) ▷ M.tensorUnit.lApp M.tensorUnit.unit ≫
      (unitorSquare M _).hom =
      (unitorSquare M _).hom ≫ M.tensorUnit.lApp M.tensorUnit.unit ◁ x := by
  have h := M.tensorUnit.rightUnitor.hom.naturality_naturality x
  have e : M.tensorUnit.rightUnitor.hom.naturality (𝟙 M.tensorUnit.unit) = unitorSquare M _ :=
    tensor_rNat_eq_unitSquare (M := M) (Iso.refl (𝟙 M.tensorUnit.unit))
  rw [e] at h
  have h₀ : M.tensor.map₂ (x ×ₘ 𝟙 (𝟙 M.tensorUnit.unit)) ▷ M.tensorUnit.rApp M.tensorUnit.unit ≫
      (unitorSquare M _).hom =
        (unitorSquare M _).hom ≫ M.tensorUnit.rApp M.tensorUnit.unit ◁ x := h
  let θ := M.twoUnitors.unitorsIso
  have hθ := whiskerLeft_unitSquare (tensorUnitId M) (Iso.refl (𝟙 M.tensorUnit.unit)) θ.hom
  rw [← cancel_mono (θ.hom ▷ 𝟙 M.tensorUnit.unit), Category.assoc, Category.assoc, whisker_exchange]
  refine (congrArg (_ ≫ ·) hθ.symm).trans ?_
  rw [← whisker_exchange_assoc]
  refine (congrArg (_ ≫ ·) h₀).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ).trans (Category.assoc _ _ _))

/-- The tensor product of two loops at the unit. -/
abbrev loopPair (x y : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit) :
    M.tensorHom (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) ⟶
      M.tensorHom (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) :=
  M.tensor.map₂ (x ×ₘ y)

/-- Loops in both factors move to the tensor product. -/
theorem loop_both (x y : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit) :
    loopPair M x y ▷ M.tensorUnit.lApp M.tensorUnit.unit ≫ (unitorSquare M _).hom =
      (unitorSquare M _).hom ≫ M.tensorUnit.lApp M.tensorUnit.unit ◁ (x ≫ y) := by
  have e : loopPair M x y = loopPair M x (𝟙 _) ≫ loopPair M (𝟙 _) y :=
    (congrArg M.tensor.map₂ (Prod.ext (Category.comp_id x).symm (Category.id_comp y).symm)).trans
      (M.tensor.map₂_comp _ _)
  rw [e, comp_whiskerRight, Category.assoc]
  refine (congrArg (_ ≫ ·) (loop_right M y)).trans ?_
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) (loop_left M x)).trans ?_
  rw [Category.assoc, whiskerLeft_comp]

omit M in
/-- The composition constraint of a pseudofunctor at an identity. -/
theorem map₂_comp_mapComp {C : Type*} [Bicategory C] (T : C ⥤ᵖ B) (a : C) :
    T.map₂ (λ_ (𝟙 a)).inv ≫ (T.mapComp (𝟙 a) (𝟙 a)).hom =
      (λ_ (T.map (𝟙 a))).inv ≫ (T.mapId a).inv ▷ T.map (𝟙 a) := by
  rw [T.mapComp_id_left_hom, ← T.map₂_comp_assoc, Iso.inv_hom_id, T.map₂_id, Category.id_comp]

/-- The pseudofunctor of tensor products of loops. -/
abbrev loopTensor :=
  ((loopFunctor M.tensorUnit.unit).prod (loopFunctor M.tensorUnit.unit)).comp M.tensor

/-- The pseudofunctor of loops of tensor products. -/
abbrev tensorLoop :=
  (DiscDeloop.tensor PUnit.{1} (Loops M.tensorUnit.unit)).comp (loopFunctor M.tensorUnit.unit)

/-- The unitor square consists of unitors and of the unit constraint of the tensor product. -/
theorem unitorSquare_id : (unitorSquare M (M.tensorUnit.lApp M.tensorUnit.unit)).hom ≫
    M.tensorUnit.lApp M.tensorUnit.unit ◁ (𝟙 (𝟙 M.tensorUnit.unit) ≫ 𝟙 (𝟙 M.tensorUnit.unit)) =
      (tensorUnitId M).hom ▷ M.tensorUnit.lApp M.tensorUnit.unit ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  simp only [comparisonSquare, StatementNotions.unitSquare, Iso.trans_hom, whiskerRightIso_hom,
    comp_whiskerRight, Iso.symm_hom, whiskerLeftIso_hom, Iso.refl_inv, whiskerLeft_id,
    Category.comp_id]

/-- The loops at the unit object, with the unitor as comparison of tensor products. -/
def comparison : Bicategory.Equivalence (loopTensor M) (tensorLoop M) :=
  Pseudofunctor.equivalenceOfApp (F := loopTensor M) (G := tensorLoop M)
    (fun _ => FurtherProofs.EmergentFermions.appEquivalence M.tensorUnit.leftUnitor
      M.tensorUnit.unit)
    (fun _ => unitorSquare M _) (fun _ => loop_both M _ _) (fun _ => unitorSquare_id M)
    fun f g => by
    have h := unitSquare_comp (tensorUnitId M) (Iso.refl (𝟙 M.tensorUnit.unit))
      (M.tensorUnit.lApp M.tensorUnit.unit) (unitorSquare M _).hom
    have h₁ : ((loopTensor M).mapComp f g).hom =
        (λ_ (M.tensorHom (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit))).inv ≫
          (tensorUnitId M).inv ▷ M.tensorHom (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) := by
      have k := map₂_comp_mapComp M.tensor (M.tensorUnit.unit, M.tensorUnit.unit)
      have e : (tensorUnitId M).inv =
          (M.tensor.mapId (M.tensorUnit.unit, M.tensorUnit.unit)).inv :=
        (congrArg ((M.tensor.mapId (M.tensorUnit.unit, M.tensorUnit.unit)).inv ≫ ·)
          (M.tensor.map₂_id (𝟙 M.tensorUnit.unit ×ₘ 𝟙 M.tensorUnit.unit))).trans
          (Category.comp_id _)
      rw [e]
      exact k
    have h₂ : ((tensorLoop M).mapComp f g).hom = (λ_ (𝟙 M.tensorUnit.unit)).inv ≫
        (Iso.refl (𝟙 M.tensorUnit.unit)).inv ▷ 𝟙 M.tensorUnit.unit :=
      (Category.id_comp _).trans
        ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _)).symm
    rw [h₁, h₂]
    exact h

end ComplementaryLemmas.UnitHomomorphism
