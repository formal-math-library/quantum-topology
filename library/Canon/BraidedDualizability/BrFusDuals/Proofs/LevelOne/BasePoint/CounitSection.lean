/-
The counit of a base pair, whiskered by the base point, has a section.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.RegularRight
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.GeneratorInverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointClass
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.SndCentral

/-!
# A section of the whiskered counit

Let `p` be the product algebra of the vector spaces and `Y`, and let `q` go back from `Y`. A
2-morphism `ε` from `q ≫ p` to the identity of `Y` that is free of rank one on the left along `p`
is free of rank one on the right, as the centering exchanges the two actions of `Y`, and so is its
whiskering by `p`. After the cell out of `p` free of rank one on the right it gives such a cell
into `p ≫ 𝟙`, which is invertible.

* `BraidedDualizability.isEquivalence_right_composite`: composites free over the last category.
* `BraidedDualizability.LevelOne.isIso_of_hasRightGenerator_productAlg`: the invertible cells.
* `BraidedDualizability.LevelOne.hasRightGenerator_of_freeOutOfSnd`: counits free along a factor.
* `BraidedDualizability.LevelOne.exists_counit_section`: the section.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k}

variable {C₁ : CentralAlg A₁ A₂} {C₂ : CentralAlg A₂ A₃} {CC D : CentralAlg A₁ A₃}
  (c : CentralAlg.Composite C₁ C₂ CC)

include c in
/-- A composite of algebras free over their targets is free over the last category. -/
theorem isEquivalence_right_composite
    (h₁ : (C₁.right ⋙ Center.forget C₁.carrier).IsEquivalence)
    (h₂ : (C₂.right ⋙ Center.forget C₂.carrier).IsEquivalence) :
    (CC.right ⋙ Center.forget CC.carrier).IsEquivalence :=
  have := h₂
  have := LevelOne.isEquivalence_sndInclusion h₁ c
  Functor.isEquivalence_of_iso (LevelOne.sndCentralIso c ≪≫ (Functor.associator _ _ _).symm)

include c in
/-- Free on the left along a second factor that is free over the last category is free on the
right, when the target is free over it too. -/
theorem isEquivalence_rightAction_of_snd
    (h₂ : (C₂.right ⋙ Center.forget C₂.carrier).IsEquivalence)
    (hD : (D.right ⋙ Center.forget D.carrier).IsEquivalence) (M : CenteredBimod CC D)
    (m : M.carrier) (hm : (c.balanced.functor.obj (𝟙_ C₁.carrier) ⋙
      (MonoidalLeftAction.curriedAction CC.carrier M.carrier).flip.obj m).IsEquivalence) :
    ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).IsEquivalence := by
  have : (sndInclusion c ⋙
      (MonoidalLeftAction.curriedAction CC.carrier M.carrier).flip.obj m).IsEquivalence :=
    Functor.isEquivalence_of_iso (Functor.isoWhiskerRight (sndInclusionIso c).symm _)
  let centre : (CC.right ⋙ Center.forget CC.carrier) ⋙
        (MonoidalLeftAction.curriedAction CC.carrier M.carrier).flip.obj m ≅
      (D.right ⋙ Center.forget D.carrier) ⋙
        (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m :=
    NatIso.ofComponents (fun y => M.centering (𝟙_ A₁.carrier, y) m) fun {y y'} f => by
      have h := M.centering_naturality
        ((Prod.sectR (𝟙_ A₁.carrier) A₃.bop.carrier).map f) (𝟙 m)
      simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
      exact h
  have : ((CC.right ⋙ Center.forget CC.carrier) ⋙
      (MonoidalLeftAction.curriedAction CC.carrier M.carrier).flip.obj m).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := (C₂.right ⋙ Center.forget C₂.carrier) ⋙ sndInclusion c ⋙
      (MonoidalLeftAction.curriedAction CC.carrier M.carrier).flip.obj m)
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (LevelOne.sndCentralIso c ≪≫ (Functor.associator _ _ _).symm) _)
  have := Functor.isEquivalence_of_iso centre
  exact Functor.isEquivalence_of_comp_left (D.right ⋙ Center.forget D.carrier) _

namespace LevelOne

open Reading

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j : (oneLabels P).Bicat C₀} {W : BrTensCat k}

/-- A counit free along the second factor, into the identity, has a right generator when that
factor is free over the target. -/
theorem hasRightGenerator_of_freeOutOfSnd {p : i ⟶ j} {q : j ⟶ i} {ε : q ≫ p ⟶ 𝟙 j}
    (hp : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence)
    (hε : FreeOutOfSnd ε) : HasRightGenerator P ε := by
  obtain ⟨M, m, e, hm⟩ := hε
  exact ⟨M, e, m, isEquivalence_rightAction_of_snd (labelComposite q p) hp
    (isEquivalence_right_regular j.val.1) M.1 m hm⟩

variable [CharZero k] (hS : S.IsBrFus)

include hS

/-- Out of a product algebra free over its target, a cell with a right generator into an algebra
that is free over it too is invertible. -/
theorem isIso_of_hasRightGenerator_productAlg (π : BrTensCat.Product i.val.1 j.val.1.bop W)
    {p : i ⟶ j} (hp : ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π)
    [((TwoCells.productAlg π).right ⋙
      Center.forget (TwoCells.productAlg π).carrier).IsEquivalence] {f : i ⟶ j}
    [(((oneLabels P).label C₀ f).1.right ⋙
      Center.forget ((oneLabels P).label C₀ f).1.carrier).IsEquivalence]
    {φ : p ⟶ f} (hφ : HasRightGenerator P φ) : IsIso φ := by
  obtain ⟨C, hC⟩ := p
  subst hp
  obtain ⟨M, rfl, m, hm⟩ := hφ
  have := hm
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π ((oneLabels P).label C₀ f).1
  let r := Prod.sectR (𝟙_ i.val.1.carrier) j.val.1.bop.carrier
  have : (((TwoCells.productAlg π).right ⋙ Center.forget (TwoCells.productAlg π).carrier) ⋙
      TwoCells.underlying e).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := ((oneLabels P).label C₀ f).1.right ⋙ Center.forget _)
      (NatIso.ofComponents (fun y => ((Center.forget _).mapIso (e.iso.app (r.obj y))).symm)
        fun {y y'} g => congrArg Center.Hom.f (e.iso.inv.naturality (r.map g)))
  have : (TwoCells.underlying e).IsEquivalence :=
    Functor.isEquivalence_of_comp_left
      ((TwoCells.productAlg π).right ⋙ Center.forget (TwoCells.productAlg π).carrier) _
  obtain ⟨θ, -⟩ := TwoCells.exists_balance (TwoCells.restrictRight e M.1) m
  exact isIso_twoMor_of_generator hS M m
    (Functor.isEquivalence_of_iso (F := TwoCells.underlying e ⋙
      (MonoidalRightAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
        M.1.carrier).flip.obj m)
      (NatIso.ofComponents (fun w => θ.app w) fun g => θ.hom.naturality g)) hm

/-- A counit free along a base point has a section after whiskering by that point. -/
theorem exists_counit_section
    (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W) {p : vectObj P C₀ ⟶ j}
    (hp : ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π) {q : j ⟶ vectObj P C₀}
    {ε : q ≫ p ⟶ 𝟙 j} (hε : FreeOutOfSnd ε) :
    ∃ s : p ⟶ p ≫ q ≫ p, s ≫ p ◁ ε ≫ (Bicategory.rightUnitor p).hom = 𝟙 p := by
  have hr := isEquivalence_right_productAlg π
  have hpr : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence := by
    rw [hp]
    exact hr
  have : (((oneLabels P).label C₀ (p ≫ 𝟙 j)).1.right ⋙
      Center.forget ((oneLabels P).label C₀ (p ≫ 𝟙 j)).1.carrier).IsEquivalence :=
    isEquivalence_right_composite (labelComposite p (𝟙 j)) hpr
      (isEquivalence_right_regular j.val.1)
  obtain ⟨s, hs⟩ := exists_hasRightGenerator_productAlg hS P π hp (p ≫ q ≫ p)
  have := isIso_of_hasRightGenerator_productAlg hS π hp (hs.comp
    (hasRightGenerator_whiskerLeft p (hasRightGenerator_of_freeOutOfSnd hpr hε)))
  exact ⟨inv ((s ≫ p ◁ ε) ≫ (Bicategory.rightUnitor p).hom) ≫ s, by simp⟩

end LevelOne

end BraidedDualizability

end
