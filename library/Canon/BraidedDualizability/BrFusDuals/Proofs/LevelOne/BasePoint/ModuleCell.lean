/-
Centred bimodule categories out of the product algebra from right module categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CentralModule
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.LeftRestriction

/-!
# The cell of a right module category

Let `W` be a product of `X` and `Y.bop` and let the central functor of `D` extend to `W`. A
presentable right `D`-module category is a centred bimodule category from the product algebra
`W` to `D`, with `W` acting through the extension.

* `BraidedDualizability.LevelOne.moduleCell`: this centred bimodule category.
* `BraidedDualizability.LevelOne.two_moduleCell`: in `BrFus` it is a 2-morphism when the module
  category is one of a 2-morphism.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Functor.LaxMonoidal Functor.OplaxMonoidal
open TwoCells

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {D : CentralAlg X Y} (e : PairExtension π D.functor) {A : TensCat k}
  (N : BimodCatB A D.toTensCat)

/-- The extension as a functor to the centre in the sense of the module actions. -/
noncomputable abbrev toCentre : (productAlg π).carrier ⥤ Canon.DrinfeldCenter D.carrier :=
  e.functor

/-- The extension is monoidal. -/
noncomputable instance toCentreMonoidal : (toCentre e).Monoidal := e.monoidal

/-- The underlying bimodule category of the cell of a right module category. -/
@[reducible]
noncomputable def moduleBimod : BimodCatB (productAlg π).toTensCat D.toTensCat :=
  letI := centralModuleAction (toCentre e) N.carrier
  let κ := centralModuleComparison (toCentre e) N.carrier
  { carrier := N.carrier
    category := N.category
    preadditive := N.preadditive
    linear := N.linear
    leftAction := centralModuleAction (toCentre e) N.carrier
    rightAction := N.rightAction
    bimodule :=
      { middleAssocIso := κ.middle
        middleAssocIso_hom_naturality := fun {a a' m m' d d'} f g h => by
          rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def,
            MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def]
          simp only [MonoidalRightAction.comp_actionHomLeft,
            MonoidalLeftAction.actionHomRight_comp, Category.assoc]
          rw [κ.middle_naturality_right, reassoc_of% (κ.middle_naturality a' g d),
            reassoc_of% (κ.middle_naturality_left f m d)]
        pentagon_left := fun a b m d => (κ.pentagon_left a b m d).symm
        pentagon_right := fun a m d d' => κ.pentagon_right a m d d'
        triangle_left := fun m d => κ.triangle_left m d
        triangle_right := fun a m => κ.triangle_right a m }
    isLocallyPresentable := N.isLocallyPresentable
    leftAction_bilinear :=
      ⟨fun w => N.rightAction_bilinear.1 ((underlying e).obj w),
        fun m => e.isCocontinuousLinear.comp k (N.rightAction_bilinear.2 m)⟩
    rightAction_bilinear := N.rightAction_bilinear }

/-- A right `D`-module category as a centred bimodule category out of the product algebra. -/
@[reducible]
noncomputable def moduleCell : CenteredBimod (productAlg π) D where
  toBimodCatB := moduleBimod e N
  centering p (m : N.carrier) := (MonoidalRightAction.actionLeft D.carrier m).mapIso
    ((Center.forget D.carrier).mapIso (e.iso.app p))
  centering_naturality {p p'} (m m' : N.carrier) f g := by
    have h : (e.functor.map (π.functor.map f)).f ≫ (e.iso.hom.app p').f =
        (e.iso.hom.app p).f ≫ (D.functor.map f).f :=
      congrArg Center.Hom.f (e.iso.hom.naturality f)
    refine (congrArg (· ≫ _) ?_).trans (actionHom_comp_of_eq (K := D.carrier) (N := N.carrier) g h)
    let := centralModuleAction (toCentre e) N.carrier
    rw [MonoidalLeftAction.actionHom_def]
    exact (MonoidalRightAction.actionHom_def' g _).symm
  centering_left p w (m : N.carrier) := by
    let := centralModuleAction (toCentre e) N.carrier
    let κ := centralModuleComparison (toCentre e) N.carrier
    let y : (e.functor.obj (π.functor.obj p)).1 ⟶ (D.functor.obj p).1 := (e.iso.hom.app p).f
    have hc := κ.iso_crossing (π.functor.obj p) w m (β_ (π.functor.obj p) w).hom
      (e.map_braiding (π.functor.obj p) w)
    have hn := κ.middle_naturality_right w m y
    have hn' : w ⊴ₗ (m ⊴ᵣ y) ≫ (κ.middle w m (D.functor.obj p).1).inv =
        (κ.middle w m (e.functor.obj (π.functor.obj p)).1).inv ≫ (w ⊙ₗ m) ⊴ᵣ y := by
      rw [Iso.comp_inv_eq, Category.assoc, hn]
      exact (Iso.inv_hom_id_assoc _ _).symm
    change (w ⊙ₗ m) ⊴ᵣ y = _ ≫ _ ≫ _ ≫ w ⊴ₗ (m ⊴ᵣ y) ≫ (κ.middle w m (D.functor.obj p).1).inv
    rw [hn']
    have hz : ∀ {a b c d z : N.carrier} {A₁ : a ⟶ b} {B₁ : b ⟶ c} {C₁ : c ⟶ d} {Z : d ⟶ a}
        (f : a ⟶ z), 𝟙 a = A₁ ≫ B₁ ≫ C₁ ≫ Z → f = A₁ ≫ B₁ ≫ C₁ ≫ Z ≫ f := fun f h => by
      simpa using congrArg (· ≫ f) h
    refine hz _ (hc.trans ?_)
    refine congrArg (fun t => _ ≫ _ ≫ _ ≫ t) ?_
    exact (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_id _ _)).trans (Category.id_comp _)
  centering_right p (m : N.carrier) d := by
    let := centralModuleAction (toCentre e) N.carrier
    let κ := centralModuleComparison (toCentre e) N.carrier
    have hc := actionHomLeft_comp_of_eq (N := N.carrier) m
      ((e.iso.hom.app p).comm d)
    change (m ⊙ᵣ d) ⊴ᵣ (e.iso.hom.app p).f =
      (κ.middle (π.functor.obj p) m d).inv ≫ _
    refine ((Iso.inv_comp_eq _).2 ?_).symm
    refine Eq.symm (Eq.trans (congrArg (· ≫ _) ?_) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans hc)))
    change (𝟙 _) ⊵ᵣ d ≫ _ ≫ 𝟙 _ = _
    rw [MonoidalRightAction.id_actionHomLeft]
    exact (Category.id_comp _).trans (Category.comp_id _)
  centering_tensor p q (m : N.carrier) := by
    have := e.isMonoidal_iso
    let := centralModuleAction (toCentre e) N.carrier
    let κ := centralModuleComparison (toCentre e) N.carrier
    have ht : (e.iso.hom.app (p ⊗ q)).f =
        ((e.functor.map (δ π.functor p q)).f ≫
          (δ e.functor (π.functor.obj p) (π.functor.obj q)).f) ≫
            ((e.iso.hom.app p).f ⊗ₘ (e.iso.hom.app q).f) ≫ (μ D.functor p q).f := by
      have h : e.iso.hom.app (p ⊗ q) = δ (π.functor ⋙ e.functor) p q ≫
          (e.iso.hom.app p ⊗ₘ e.iso.hom.app q) ≫ μ D.functor p q := by
        rw [← NatTrans.IsMonoidal.tensor, Functor.Monoidal.δ_μ_assoc]
      exact congrArg Center.Hom.f h
    refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (fun t => t ⊵ₗ m)
      (Category.comp_id (δ π.functor p q)).symm))
    refine (congrArg (fun t => m ⊴ᵣ t) ht).trans ?_
    exact centralModule_tensor (toCentre e) N.carrier (π.functor.obj p) (π.functor.obj q) m
      (δ π.functor p q) (e.iso.hom.app p).f (e.iso.hom.app q).f (μ D.functor p q).f

/-- In `BrFus` the cell of a finite semisimple right module category is a 2-morphism. -/
theorem two_moduleCell {S : SubBrTens k} (hS : S.IsBrFus) (hX : S.obj X) (hY : S.obj Y)
    (hD : S.one D) (hN : IsFiniteSemisimple k N.carrier) : S.two (moduleCell e N) :=
  (hS.2.2.2.1 (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (C := ⟨productAlg π, one_productAlg π hS hX hY⟩)
    (D := ⟨D, hD⟩) (moduleCell e N)).2 hN

end BraidedDualizability.LevelOne
