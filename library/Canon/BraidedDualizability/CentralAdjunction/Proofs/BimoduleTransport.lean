import Canon.BraidedDualizability.CentralAdjunction.Proofs.CentralIso
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition

/-!
# Centred bimodules along isomorphisms of central structures

A centred bimodule between two central algebras is one between any algebras with isomorphic
central structures on the same tensor categories: the bimodule category stays, and the centred
structures are composed with the isomorphisms of the central functors.

* `BraidedDualizability.CentralStructureIso.source`: change of the source algebra.
* `BraidedDualizability.CentralStructureIso.target`: change of the target algebra.
* `BraidedDualizability.CentralStructureIso.target_source_identityBimodule`: the identity
  bimodule moved on both sides is the identity bimodule.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CenteredTransport

section

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {F F' : A ⥤ Canon.DrinfeldCenter C} [F.Monoidal] [F'.Monoidal]
  {G G' : A ⥤ Canon.DrinfeldCenter D} [G.Monoidal] [G'.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]

/-- A centred structure is determined by its isomorphisms. -/
theorem ext {η η' : Canon.CenteredStructure k F G M}
    (h : ∀ a m, (η.iso a m).hom = (η'.iso a m).hom) : η = η' := by
  cases η
  cases η'
  congr
  funext a m
  exact Iso.ext (h a m)

omit [Preadditive C] in
/-- A monoidal isomorphism of central functors carries comultiplications to comultiplications. -/
theorem delta_comp (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom] (a b : A) :
    δ F a b ≫ (φ.hom.app a ⊗ₘ φ.hom.app b) = φ.hom.app (a ⊗ b) ≫ δ F' a b := by
  rw [← cancel_mono (μ F' a b), Category.assoc, ← NatTrans.IsMonoidal.tensor (τ := φ.hom),
    ← Category.assoc, Functor.Monoidal.δ_μ, Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id, Category.id_comp]

/-- Multiplicativity of an isomorphism of the two actions survives a change of the acting objects
of `C`. -/
theorem tensor_source {X X' Xa Xa' Xb Xb' : C} {Y Ya Yb : D} (m : M)
    (d : X ⟶ Xa ⊗ Xb) (d' : X' ⟶ Xa' ⊗ Xb') (p : X' ⟶ X) (pa : Xa' ⟶ Xa) (pb : Xb' ⟶ Xb)
    (h : p ≫ d = d' ≫ (pa ▷ Xb' ≫ Xa ◁ pb)) (i : X ⊙ₗ m ⟶ m ⊙ᵣ Y)
    (ia : Xa ⊙ₗ m ⟶ m ⊙ᵣ Ya) (ib : Xb ⊙ₗ m ⟶ m ⊙ᵣ Yb) (q : Ya ⊗ Yb ⟶ Y)
    (hi : i = d ⊵ₗ m ≫ (actionAssocIso Xa Xb m).hom ≫ Xa ⊴ₗ ib ≫
      (Canon.BimoduleCategory.middle k Xa m Yb).inv ≫ ia ⊵ᵣ Yb ≫
        (actionAssocIso m Ya Yb).inv ≫ m ⊴ᵣ q) :
    p ⊵ₗ m ≫ i = d' ⊵ₗ m ≫ (actionAssocIso Xa' Xb' m).hom ≫ Xa' ⊴ₗ (pb ⊵ₗ m ≫ ib) ≫
      (Canon.BimoduleCategory.middle k Xa' m Yb).inv ≫ (pa ⊵ₗ m ≫ ia) ⊵ᵣ Yb ≫
        (actionAssocIso m Ya Yb).inv ≫ m ⊴ᵣ q := by
  have e₁ : (pa ▷ Xb') ⊵ₗ m ≫ (Xa ◁ pb) ⊵ₗ m ≫ (actionAssocIso Xa Xb m).hom =
      (actionAssocIso Xa' Xb' m).hom ≫ Xa' ⊴ₗ (pb ⊵ₗ m) ≫ pa ⊵ₗ (Xb ⊙ₗ m) := by
    rw [MonoidalLeftAction.action_exchange]
    simp
  have e₂ : pa ⊵ₗ (Xb ⊙ₗ m) ≫ Xa ⊴ₗ ib = Xa' ⊴ₗ ib ≫ pa ⊵ₗ (m ⊙ᵣ Yb) :=
    (MonoidalLeftAction.action_exchange _ _).symm
  have e₃ : pa ⊵ₗ (m ⊙ᵣ Yb) ≫ (Canon.BimoduleCategory.middle k Xa m Yb).inv =
      (Canon.BimoduleCategory.middle k Xa' m Yb).inv ≫ (pa ⊵ₗ m) ⊵ᵣ Yb := by
    rw [Iso.comp_inv_eq, Category.assoc, Canon.BimoduleCategory.middle_naturality_left,
      Iso.inv_hom_id_assoc]
  rw [hi, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h,
    MonoidalLeftAction.comp_actionHomLeft_assoc, MonoidalLeftAction.comp_actionHomLeft_assoc,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃]

/-- Multiplicativity of an isomorphism of the two actions survives a change of the acting objects
of `D`. -/
theorem tensor_target {X Xa Xb : C} {Y Y' Ya Ya' Yb Yb' : D} (m : M) (d : X ⟶ Xa ⊗ Xb)
    (q : Ya ⊗ Yb ⟶ Y) (q' : Ya' ⊗ Yb' ⟶ Y') (p : Y ⟶ Y') (pa : Ya ⟶ Ya') (pb : Yb ⟶ Yb')
    (h : q ≫ p = (pa ▷ Yb ≫ Ya' ◁ pb) ≫ q') (i : X ⊙ₗ m ⟶ m ⊙ᵣ Y)
    (ia : Xa ⊙ₗ m ⟶ m ⊙ᵣ Ya) (ib : Xb ⊙ₗ m ⟶ m ⊙ᵣ Yb)
    (hi : i = d ⊵ₗ m ≫ (actionAssocIso Xa Xb m).hom ≫ Xa ⊴ₗ ib ≫
      (Canon.BimoduleCategory.middle k Xa m Yb).inv ≫ ia ⊵ᵣ Yb ≫
        (actionAssocIso m Ya Yb).inv ≫ m ⊴ᵣ q) :
    i ≫ m ⊴ᵣ p = d ⊵ₗ m ≫ (actionAssocIso Xa Xb m).hom ≫ Xa ⊴ₗ (ib ≫ m ⊴ᵣ pb) ≫
      (Canon.BimoduleCategory.middle k Xa m Yb').inv ≫ (ia ≫ m ⊴ᵣ pa) ⊵ᵣ Yb' ≫
        (actionAssocIso m Ya' Yb').inv ≫ m ⊴ᵣ q' := by
  have e₁ : Xa ⊴ₗ (m ⊴ᵣ pb) ≫ (Canon.BimoduleCategory.middle k Xa m Yb').inv =
      (Canon.BimoduleCategory.middle k Xa m Yb).inv ≫ (Xa ⊙ₗ m) ⊴ᵣ pb := by
    rw [Iso.comp_inv_eq, Category.assoc, Canon.BimoduleCategory.middle_naturality_right,
      Iso.inv_hom_id_assoc]
  have e₂ : (Xa ⊙ₗ m) ⊴ᵣ pb ≫ ia ⊵ᵣ Yb' = ia ⊵ᵣ Yb ≫ (m ⊙ᵣ Ya) ⊴ᵣ pb :=
    MonoidalRightAction.action_exchange _ _
  have e₃ : (m ⊙ᵣ Ya) ⊴ᵣ pb ≫ (m ⊴ᵣ pa) ⊵ᵣ Yb' ≫ (actionAssocIso m Ya' Yb').inv =
      (actionAssocIso m Ya Yb).inv ≫ m ⊴ᵣ (pa ▷ Yb ≫ Ya' ◁ pb) := by
    rw [MonoidalRightAction.action_exchange_assoc]
    simp
  rw [hi, MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃,
    ← MonoidalRightAction.actionHomRight_comp, h, MonoidalRightAction.actionHomRight_comp]

/-- A centred structure moved along a monoidal isomorphism of the central functor of the source:
the old structure after the inverse of the isomorphism, acting. -/
noncomputable def mapSource (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    (η : Canon.CenteredStructure k F G M) : Canon.CenteredStructure k F' G M where
  iso a m :=
    ((curriedAction C M).mapIso ((Canon.DrinfeldCenter.forget C).mapIso (φ.symm.app a))).app m ≪≫
      η.iso a m
  naturality_left {a a'} f m := by
    have h : (F'.map f).f ≫ (φ.inv.app a').f = (φ.inv.app a).f ≫ (F.map f).f :=
      congrArg Center.Hom.f (φ.inv.naturality f)
    change (F'.map f).f ⊵ₗ m ≫ (φ.inv.app a').f ⊵ₗ m ≫ (η.iso a' m).hom =
      ((φ.inv.app a).f ⊵ₗ m ≫ (η.iso a m).hom) ≫ m ⊴ᵣ (G.map f).f
    rw [Category.assoc, ← η.naturality_left f m, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
  naturality_right a {m m'} g := by
    change (F'.obj a).1 ⊴ₗ g ≫ (φ.inv.app a).f ⊵ₗ m' ≫ (η.iso a m').hom =
      ((φ.inv.app a).f ⊵ₗ m ≫ (η.iso a m).hom) ≫ g ⊵ᵣ (G.obj a).1
    rw [Category.assoc, ← η.naturality_right a g, MonoidalLeftAction.action_exchange_assoc]
  iso_left_action a c m := by
    have h : (φ.inv.app a).f ▷ c ≫ ((F.obj a).2.β c).hom =
        ((F'.obj a).2.β c).hom ≫ c ◁ (φ.inv.app a).f := (φ.inv.app a).comm c
    change (φ.inv.app a).f ⊵ₗ (c ⊙ₗ m) ≫ (η.iso a (c ⊙ₗ m)).hom =
      (actionAssocIso (F'.obj a).1 c m).inv ≫ ((F'.obj a).2.β c).hom ⊵ₗ m ≫
        (actionAssocIso c (F'.obj a).1 m).hom ≫
          c ⊴ₗ ((φ.inv.app a).f ⊵ₗ m ≫ (η.iso a m).hom) ≫
            (Canon.BimoduleCategory.middle k c m (G.obj a).1).inv
    rw [η.iso_left_action, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    have e₁ : (φ.inv.app a).f ⊵ₗ (c ⊙ₗ m) ≫ (actionAssocIso (F.obj a).1 c m).inv =
        (actionAssocIso (F'.obj a).1 c m).inv ≫ ((φ.inv.app a).f ▷ c) ⊵ₗ m := by
      simp
    have e₂ : (c ◁ (φ.inv.app a).f) ⊵ₗ m ≫ (actionAssocIso c (F.obj a).1 m).hom =
        (actionAssocIso c (F'.obj a).1 m).hom ≫ c ⊴ₗ ((φ.inv.app a).f ⊵ₗ m) := by
      simp
    rw [reassoc_of% e₁, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h,
      MonoidalLeftAction.comp_actionHomLeft_assoc,
      reassoc_of% e₂]
  iso_right_action a m d := by
    change (φ.inv.app a).f ⊵ₗ (m ⊙ᵣ d) ≫ (η.iso a (m ⊙ᵣ d)).hom =
      (Canon.BimoduleCategory.middle k (F'.obj a).1 m d).inv ≫
        ((φ.inv.app a).f ⊵ₗ m ≫ (η.iso a m).hom) ⊵ᵣ d ≫
          (actionAssocIso m (G.obj a).1 d).inv ≫ m ⊴ᵣ ((G.obj a).2.β d).hom ≫
            (actionAssocIso m d (G.obj a).1).hom
    rw [η.iso_right_action, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    have e : (φ.inv.app a).f ⊵ₗ (m ⊙ᵣ d) ≫
          (Canon.BimoduleCategory.middle k (F.obj a).1 m d).inv =
        (Canon.BimoduleCategory.middle k (F'.obj a).1 m d).inv ≫
          ((φ.inv.app a).f ⊵ₗ m) ⊵ᵣ d := by
      rw [Iso.comp_inv_eq, Category.assoc, Canon.BimoduleCategory.middle_naturality_left,
        Iso.inv_hom_id_assoc]
    rw [reassoc_of% e]
  iso_tensor a b m :=
    have : NatTrans.IsMonoidal φ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal φ.inv)
    tensor_source m _ _ _ _ _
      ((congrArg Center.Hom.f (delta_comp φ.symm a b).symm).trans
        (congrArg ((δ F' a b).f ≫ ·) (tensorHom_def (φ.inv.app a).f (φ.inv.app b).f)))
      _ _ _ _ (η.iso_tensor a b m)

/-- A centred structure moved along a monoidal isomorphism of the central functor of the target:
the old structure followed by the isomorphism, acting. -/
noncomputable def mapTarget (ψ : G ≅ G') [NatTrans.IsMonoidal ψ.hom]
    (η : Canon.CenteredStructure k F G M) : Canon.CenteredStructure k F G' M where
  iso a m := η.iso a m ≪≫ ((MonoidalRightAction.curriedAction D M).mapIso
    ((Canon.DrinfeldCenter.forget D).mapIso (ψ.app a))).app m
  naturality_left {a a'} f m := by
    have h : (G.map f).f ≫ (ψ.hom.app a').f = (ψ.hom.app a).f ≫ (G'.map f).f :=
      congrArg Center.Hom.f (ψ.hom.naturality f)
    change (F.map f).f ⊵ₗ m ≫ (η.iso a' m).hom ≫ m ⊴ᵣ (ψ.hom.app a').f =
      ((η.iso a m).hom ≫ m ⊴ᵣ (ψ.hom.app a).f) ≫ m ⊴ᵣ (G'.map f).f
    rw [reassoc_of% (η.naturality_left f m), Category.assoc,
      ← MonoidalRightAction.actionHomRight_comp, h, MonoidalRightAction.actionHomRight_comp]
  naturality_right a {m m'} g := by
    change (F.obj a).1 ⊴ₗ g ≫ (η.iso a m').hom ≫ m' ⊴ᵣ (ψ.hom.app a).f =
      ((η.iso a m).hom ≫ m ⊴ᵣ (ψ.hom.app a).f) ≫ g ⊵ᵣ (G'.obj a).1
    rw [reassoc_of% (η.naturality_right a g), Category.assoc, MonoidalRightAction.action_exchange]
  iso_left_action a c m := by
    change (η.iso a (c ⊙ₗ m)).hom ≫ (c ⊙ₗ m) ⊴ᵣ (ψ.hom.app a).f =
      (actionAssocIso (F.obj a).1 c m).inv ≫ ((F.obj a).2.β c).hom ⊵ₗ m ≫
        (actionAssocIso c (F.obj a).1 m).hom ≫
          c ⊴ₗ ((η.iso a m).hom ≫ m ⊴ᵣ (ψ.hom.app a).f) ≫
            (Canon.BimoduleCategory.middle k c m (G'.obj a).1).inv
    have e : (Canon.BimoduleCategory.middle k c m (G.obj a).1).inv ≫
          (c ⊙ₗ m) ⊴ᵣ (ψ.hom.app a).f =
        c ⊴ₗ (m ⊴ᵣ (ψ.hom.app a).f) ≫
          (Canon.BimoduleCategory.middle k c m (G'.obj a).1).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Canon.BimoduleCategory.middle_naturality_right,
        Iso.inv_hom_id_assoc]
    rw [η.iso_left_action, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
    rw [e]
  iso_right_action a m d := by
    have h : (ψ.hom.app a).f ▷ d ≫ ((G'.obj a).2.β d).hom =
        ((G.obj a).2.β d).hom ≫ d ◁ (ψ.hom.app a).f := (ψ.hom.app a).comm d
    change (η.iso a (m ⊙ᵣ d)).hom ≫ (m ⊙ᵣ d) ⊴ᵣ (ψ.hom.app a).f =
      (Canon.BimoduleCategory.middle k (F.obj a).1 m d).inv ≫
        ((η.iso a m).hom ≫ m ⊴ᵣ (ψ.hom.app a).f) ⊵ᵣ d ≫
          (actionAssocIso m (G'.obj a).1 d).inv ≫ m ⊴ᵣ ((G'.obj a).2.β d).hom ≫
            (actionAssocIso m d (G'.obj a).1).hom
    rw [η.iso_right_action, MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc]
    have e₁ : (m ⊴ᵣ (ψ.hom.app a).f) ⊵ᵣ d ≫ (actionAssocIso m (G'.obj a).1 d).inv =
        (actionAssocIso m (G.obj a).1 d).inv ≫ m ⊴ᵣ ((ψ.hom.app a).f ▷ d) := by
      simp
    have e₂ : m ⊴ᵣ (d ◁ (ψ.hom.app a).f) ≫ (actionAssocIso m d (G'.obj a).1).hom =
        (actionAssocIso m d (G.obj a).1).hom ≫ (m ⊙ᵣ d) ⊴ᵣ (ψ.hom.app a).f := by
      simp
    rw [reassoc_of% e₁, ← MonoidalRightAction.actionHomRight_comp_assoc, h,
      MonoidalRightAction.actionHomRight_comp_assoc, e₂]
  iso_tensor a b m :=
    tensor_target m _ _ _ _ _ _
      ((congrArg Center.Hom.f (NatTrans.IsMonoidal.tensor (τ := ψ.hom) a b)).trans
        (congrArg (· ≫ (μ G' a b).f) (tensorHom_def (ψ.hom.app a).f (ψ.hom.app b).f)))
      _ _ _ (η.iso_tensor a b m)

/-- The isomorphism of a centred structure moved along the source. -/
theorem mapSource_iso_hom (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    (η : Canon.CenteredStructure k F G M) (a : A) (m : M) :
    ((mapSource φ η).iso a m).hom = (φ.inv.app a).f ⊵ₗ m ≫ (η.iso a m).hom :=
  rfl

/-- The isomorphism of a centred structure moved along the target. -/
theorem mapTarget_iso_hom (ψ : G ≅ G') [NatTrans.IsMonoidal ψ.hom]
    (η : Canon.CenteredStructure k F G M) (a : A) (m : M) :
    ((mapTarget ψ η).iso a m).hom = (η.iso a m).hom ≫ m ⊴ᵣ (ψ.hom.app a).f :=
  rfl

end

section Regular

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C]
  [∀ X : C, Limits.PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, Limits.PreservesFiniteColimits (tensorRight X)]
  {F F' : A ⥤ Canon.DrinfeldCenter C} [F.Monoidal] [F'.Monoidal]

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

/-- The regular centred structure moved on both sides is the regular centred structure. -/
theorem mapTarget_mapSource_regular (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom] :
    mapTarget φ (mapSource φ (Canon.CenteredStructure.regular k F)) =
      Canon.CenteredStructure.regular k F' := by
  refine ext fun a m => ?_
  have h : (φ.hom.app a).f ▷ m ≫ ((F'.obj a).2.β m).hom =
      ((F.obj a).2.β m).hom ≫ m ◁ (φ.hom.app a).f := (φ.hom.app a).comm m
  have hi : (φ.inv.app a).f ≫ (φ.hom.app a).f = 𝟙 (F'.obj a).1 :=
    congrArg Center.Hom.f (φ.inv_hom_id_app a)
  change ((φ.inv.app a).f ▷ m ≫ ((F.obj a).2.β m).hom) ≫ m ◁ (φ.hom.app a).f =
    ((F'.obj a).2.β m).hom
  rw [Category.assoc, ← h, ← comp_whiskerRight_assoc, hi, id_whiskerRight, Category.id_comp]

end Regular

end CenteredTransport

namespace CentralStructureIso

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

/-- A centred bimodule whose source has its central structure replaced by an isomorphic one: the
same bimodule category, its centred structures after the inverse isomorphisms. -/
noncomputable def source (e : CentralStructureIso s t) {D : Canon.CentralAlgebra A B}
    (M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D) :
    Canon.CenteredBimodule (⟨T, t⟩ : Canon.CentralAlgebra A B) D where
  toTensorCatBimodule := M.toTensorCatBimodule
  centeredLeft := CenteredTransport.mapSource e.leftIso M.centeredLeft
  centeredRight := CenteredTransport.mapSource e.rightIso M.centeredRight

/-- A centred bimodule whose target has its central structure replaced by an isomorphic one: the
same bimodule category, its centred structures followed by the isomorphisms. -/
noncomputable def target (e : CentralStructureIso s t) {C : Canon.CentralAlgebra A B}
    (M : Canon.CenteredBimodule C (⟨T, s⟩ : Canon.CentralAlgebra A B)) :
    Canon.CenteredBimodule C (⟨T, t⟩ : Canon.CentralAlgebra A B) where
  toTensorCatBimodule := M.toTensorCatBimodule
  centeredLeft := CenteredTransport.mapTarget e.leftIso M.centeredLeft
  centeredRight := CenteredTransport.mapTarget e.rightIso M.centeredRight

/-- The identity bimodule moved on both sides is the identity bimodule. -/
theorem target_source_identityBimodule (e : CentralStructureIso s t) :
    e.target (e.source (⟨T, s⟩ : Canon.CentralAlgebra A B).identityBimodule) =
      (⟨T, t⟩ : Canon.CentralAlgebra A B).identityBimodule := by
  refine congrArg₂ (Canon.CenteredBimodule.mk _) ?_ ?_
  · exact CenteredTransport.mapTarget_mapSource_regular e.leftIso
  · exact CenteredTransport.mapTarget_mapSource_regular e.rightIso

end CentralStructureIso

end BraidedDualizability
