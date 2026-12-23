/-
Centred bimodule categories into the product algebra from left module categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CopointModule
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.LeftRestriction
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.ModuleCell

/-!
# The cell of a left module category

Let `W` be a product of `X` and `Y.bop` and let the central functor of `D` extend to `W`. A
presentable left `D`-module category is a centred bimodule category from `D` to the product
algebra `W`, with `W` acting through the extension.

* `BraidedDualizability.LevelOne.copointModuleCell`: this centred bimodule category.
* `BraidedDualizability.LevelOne.two_copointModuleCell`: in `BrFus` it is a 2-morphism when the
  module category is one of a 2-morphism.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Functor.LaxMonoidal Functor.OplaxMonoidal
open TwoCells

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {D : CentralAlg X Y} (e : PairExtension π D.functor) {A : TensCat k}
  (N : BimodCatB D.toTensCat A)

/-- The underlying bimodule category of the cell of a left module category. -/
@[reducible]
noncomputable def copointModuleBimod : BimodCatB D.toTensCat (productAlg π).toTensCat :=
  letI := centralModuleRightAction (toCentre e) N.carrier
  let κ := centralModuleLeftComparison (toCentre e) N.carrier
  { carrier := N.carrier
    category := N.category
    preadditive := N.preadditive
    linear := N.linear
    leftAction := N.leftAction
    rightAction := centralModuleRightAction (toCentre e) N.carrier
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
    leftAction_bilinear := N.leftAction_bilinear
    rightAction_bilinear :=
      ⟨fun w => N.leftAction_bilinear.1 ((underlying e).obj w),
        fun m => e.isCocontinuousLinear.comp k (N.leftAction_bilinear.2 m)⟩ }

/-- A left `D`-module category as a centred bimodule category into the product algebra. -/
@[reducible]
noncomputable def copointModuleCell : CenteredBimod D (productAlg π) where
  toBimodCatB := copointModuleBimod e N
  centering p (m : N.carrier) := (MonoidalLeftAction.actionRight D.carrier m).mapIso
    ((Center.forget D.carrier).mapIso (e.iso.app p).symm)
  centering_naturality {p p'} (m m' : N.carrier) f g := by
    have h : (D.functor.map f).f ≫ (e.iso.inv.app p').f =
        (e.iso.inv.app p).f ≫ (underlying e).map (π.functor.map f) :=
      congrArg Center.Hom.f (e.iso.inv.naturality f)
    refine (actionHom_comp_of_eq_left (K := D.carrier) (N := N.carrier) g h).trans
      (congrArg (_ ≫ ·) ?_)
    exact MonoidalLeftAction.actionHom_def' _ g
  centering_left p c (m : N.carrier) := by
    let := centralModuleRightAction (toCentre e) N.carrier
    let κ := centralModuleLeftComparison (toCentre e) N.carrier
    have hι := actionHomRight_comp_of_eq (N := N.carrier) m ((e.iso.inv.app p).comm c)
    let x : (D.functor.obj p).1 ⟶ (e.functor.obj (π.functor.obj p)).1 := (e.iso.inv.app p).f
    have hm : (κ.middle c m (π.functor.obj p)).inv =
        (Canon.centralLeftCross (toCentre e) (π.functor.obj p) c m).inv := by
      change c ⊴ₗ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
      rw [MonoidalLeftAction.actionHomRight_id]
      exact (Category.id_comp _).trans (Category.comp_id _)
    change x ⊵ₗ (c ⊙ₗ m) = _ ≫ _ ≫ _ ≫ c ⊴ₗ (x ⊵ₗ m) ≫ (κ.middle c m (π.functor.obj p)).inv
    rw [hm]
    have hz : x ⊵ₗ (c ⊙ₗ m) = (x ⊵ₗ (c ⊙ₗ m) ≫
        (Canon.centralLeftCross (toCentre e) (π.functor.obj p) c m).hom) ≫
          (Canon.centralLeftCross (toCentre e) (π.functor.obj p) c m).inv := by simp
    refine hz.trans ((congrArg (· ≫ _) hι).trans ?_)
    simp only [Category.assoc]
    rfl
  centering_right p (m : N.carrier) w := by
    let := centralModuleRightAction (toCentre e) N.carrier
    let κ := centralModuleLeftComparison (toCentre e) N.carrier
    let x : (D.functor.obj p).1 ⟶ (e.functor.obj (π.functor.obj p)).1 := (e.iso.inv.app p).f
    have hn : x ⊵ₗ (m ⊙ᵣ w) ≫ (κ.middle (e.functor.obj (π.functor.obj p)).1 m w).inv =
        (κ.middle (D.functor.obj p).1 m w).inv ≫ (x ⊵ₗ m) ⊵ᵣ w := by
      rw [Iso.comp_inv_eq, Category.assoc, κ.middle_naturality_left x m w, Iso.inv_hom_id_assoc]
    have hc := κ.iso_crossing (π.functor.obj p) w m (β_ (π.functor.obj p) w).hom
      (e.map_braiding (π.functor.obj p) w)
    change x ⊵ₗ (m ⊙ᵣ w) = (κ.middle (D.functor.obj p).1 m w).inv ≫ (x ⊵ₗ m) ⊵ᵣ w ≫ _
    refine Eq.trans ?_ ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.comp_id _).symm.trans (congrArg (x ⊵ₗ (m ⊙ᵣ w) ≫ ·) (hc.trans ?_))
    exact congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (MonoidalRightAction.id_actionHomLeft w _)).trans (Category.id_comp _))
  centering_tensor p q (m : N.carrier) := by
    have : NatTrans.IsMonoidal e.iso.inv :=
      have := e.isMonoidal_iso
      inferInstance
    let := centralModuleRightAction (toCentre e) N.carrier
    let κ := centralModuleLeftComparison (toCentre e) N.carrier
    have ht : (e.iso.inv.app (p ⊗ q)).f =
        (δ D.functor p q).f ≫ ((e.iso.inv.app p).f ⊗ₘ (e.iso.inv.app q).f) ≫
          (μ e.functor (π.functor.obj p) (π.functor.obj q)).f ≫
            (e.functor.map (μ π.functor p q)).f := by
      have h : e.iso.inv.app (p ⊗ q) = δ D.functor p q ≫
          (e.iso.inv.app p ⊗ₘ e.iso.inv.app q) ≫ μ (π.functor ⋙ e.functor) p q := by
        rw [← NatTrans.IsMonoidal.tensor, Functor.Monoidal.δ_μ_assoc]
      exact congrArg Center.Hom.f h
    change ((e.iso.inv.app (p ⊗ q)).f) ⊵ₗ m = _
    refine (congrArg (fun t => t ⊵ₗ m) ht).trans ?_
    refine (centralModuleRightAction_tensor (toCentre e) N.carrier (π.functor.obj p)
      (π.functor.obj q) m (μ π.functor p q) (δ D.functor p q).f (e.iso.inv.app p).f
      (e.iso.inv.app q).f).trans ?_
    have hπ : μ π.functor p q = (μ (π.functor ⋙ Center.ofBraided W.carrier) p q).f :=
      (Category.id_comp _).symm
    rw [hπ]
    rfl

/-- In `BrFus` the cell of a finite semisimple left module category is a 2-morphism. -/
theorem two_copointModuleCell {S : SubBrTens k} (hS : S.IsBrFus) (hX : S.obj X) (hY : S.obj Y)
    (hD : S.one D) (hN : IsFiniteSemisimple k N.carrier) : S.two (copointModuleCell e N) :=
  (hS.2.2.2.1 (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (C := ⟨D, hD⟩)
    (D := ⟨productAlg π, one_productAlg π hS hX hY⟩) (copointModuleCell e N)).2 hN

end BraidedDualizability.LevelOne
