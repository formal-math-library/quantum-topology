/-
Lifts given by two commutative squares of functors to systems.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.SystemLift
import Mathlib.CategoryTheory.CatCommSq

/-!
# Lifts given by two commutative squares of functors

A functor to systems which is a functor to an intermediate category followed by one to systems
lifts to two square-zero thickenings if both steps lift, commute with the twists compatibly, and
carry the action of the parameter through a map of twists of the intermediate category.

## Main definitions and results

* `CategoryTheory.composeSquares`
* `CategoryTheory.SquareZeroThickening.squaresLift`, `isFlat_squaresLift`
-/

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  [Category* C₅] [Category* C₆] {H₁ : C₁ ⥤ C₂} {L₁ : C₁ ⥤ C₃} {R₁ : C₂ ⥤ C₄} {H₂ : C₃ ⥤ C₄}
  {L₂ : C₃ ⥤ C₅} {R₂ : C₄ ⥤ C₆} {H₃ : C₅ ⥤ C₆}

/-- Two commutative squares of functors, one below the other. -/
def composeSquares (α : H₁ ⋙ R₁ ≅ L₁ ⋙ H₂) (β : H₂ ⋙ R₂ ≅ L₂ ⋙ H₃) :
    H₁ ⋙ R₁ ⋙ R₂ ≅ (L₁ ⋙ L₂) ⋙ H₃ :=
  (CatCommSq.vComp' ⟨α⟩ ⟨β⟩).iso

theorem composeSquares_hom_app (α : H₁ ⋙ R₁ ≅ L₁ ⋙ H₂) (β : H₂ ⋙ R₂ ≅ L₂ ⋙ H₃) (M : C₁) :
    (composeSquares α β).hom.app M = R₂.map (α.hom.app M) ≫ β.hom.app (L₁.obj M) := by
  simp [composeSquares]

namespace SquareZeroThickening

open AlternatingCech

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] {B' : Type u₂} [Category.{v₂} B'] [Abelian B']
  {C : Type u₃} [Category.{v₃} C] [Abelian C] {C' : Type u₄} [Category.{v₄} C'] [Abelian C']
  {Z : Type u₅} [Category.{v₅} Z] [Preadditive Z] {Z' : Type u₆} [Category.{v₆} Z'] [Preadditive Z']
  {𝔗 : SquareZeroThickening B B'} {𝔖 : SquareZeroThickening C C'}
  {ι : Type w} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  {F : B ⥤ Z} [F.Additive] {F' : B' ⥤ Z'} [F'.Additive] [PreservesFiniteColimits F']
  {S : Z ⥤ Finset ι ⥤ C} [S.Additive] {S' : Z' ⥤ Finset ι ⥤ C'} [S'.Additive]
  [∀ s, PreservesFiniteColimits (S' ⋙ (evaluation (Finset ι) C').obj s)]
  {σ : Z ⥤ Z'} {Tw : Z ⥤ Z} {Tw' : Z' ⥤ Z'}
  (e : 𝔗.i ⋙ F' ≅ F ⋙ σ)
  (g : σ ⋙ S' ≅ S ⋙ (Functor.whiskeringRight (Finset ι) C C').obj 𝔖.i)
  (t : 𝔗.T ⋙ F ≅ F ⋙ Tw) (r : Tw ⋙ S ≅ S ⋙ (Functor.whiskeringRight (Finset ι) C C).obj 𝔖.T)
  (t' : 𝔗.T' ⋙ F' ≅ F' ⋙ Tw')
  (r' : Tw' ⋙ S' ≅ S' ⋙ (Functor.whiskeringRight (Finset ι) C' C').obj 𝔖.T')
  (δ : Tw' ⟶ 𝟭 Z') (hδ : ∀ X : B', F'.map (𝔗.ε.app X) = t'.hom.app X ≫ δ.app (F'.obj X))
  (hr : ∀ (Y : Z') (s : Finset ι),
    (S'.map (δ.app Y)).app s = (r'.hom.app Y).app s ≫ 𝔖.ε.app ((S'.obj Y).obj s))
  (v : σ ⋙ Tw' ⟶ Tw ⋙ σ)
  (h₁ : ∀ M : B, F'.map (𝔗.twistIso.hom.app M) ≫ e.hom.app (𝔗.T.obj M) ≫ σ.map (t.hom.app M) =
    t'.hom.app (𝔗.i.obj M) ≫ Tw'.map (e.hom.app M) ≫ v.app (F.obj M))
  (h₂ : ∀ Y : Z, S'.map (v.app Y) ≫ g.hom.app (Tw.obj Y) ≫
      ((Functor.whiskeringRight (Finset ι) C C').obj 𝔖.i).map (r.hom.app Y) =
    r'.hom.app (σ.obj Y) ≫
      ((Functor.whiskeringRight (Finset ι) C' C').obj 𝔖.T').map (g.hom.app Y) ≫
        Functor.whiskerLeft (S.obj Y) 𝔖.twistIso.hom)

instance (s : Finset ι) :
    PreservesFiniteColimits ((F' ⋙ S') ⋙ (evaluation (Finset ι) C').obj s) :=
  comp_preservesFiniteColimits F' (S' ⋙ (evaluation (Finset ι) C').obj s)

include hr hδ in
omit [Preadditive Z'] [LinearOrder ι] [F'.Additive] [PreservesFiniteColimits F'] [S'.Additive]
  [∀ s, PreservesFiniteColimits (S' ⋙ (evaluation (Finset ι) C').obj s)] in

/-- The composite map of twists carries the action. -/
theorem composeSquares_ε (X : B') (s : Finset ι) :
    ((composeSquares t' r').hom.app X).app s ≫ 𝔖.ε.app (((F' ⋙ S').obj X).obj s) =
      ((F' ⋙ S').map (𝔗.ε.app X)).app s := by
  rw [composeSquares_hom_app, Functor.comp_map, hδ, Functor.map_comp, NatTrans.comp_app,
    NatTrans.comp_app, assoc]
  exact congrArg (_ ≫ ·) (hr (F'.obj X) s).symm

include v h₁ h₂ in
omit [Preadditive Z] [Preadditive Z'] [F.Additive] [S.Additive]
  [LinearOrder ι] [F'.Additive] [PreservesFiniteColimits F'] [S'.Additive]
  [∀ s, PreservesFiniteColimits (S' ⋙ (evaluation (Finset ι) C').obj s)] in

/-- The composite maps of twists agree. -/
theorem composeSquares_twist_comp (M : B) :
    S'.map (F'.map (𝔗.twistIso.hom.app M)) ≫ (composeSquares e g).hom.app (𝔗.T.obj M) ≫
        ((Functor.whiskeringRight (Finset ι) C C').obj 𝔖.i).map
          ((composeSquares t r).hom.app M) =
      (composeSquares t' r').hom.app (𝔗.i.obj M) ≫
        ((Functor.whiskeringRight (Finset ι) C' C').obj 𝔖.T').map
          ((composeSquares e g).hom.app M) ≫
        Functor.whiskerLeft (S.obj (F.obj M)) 𝔖.twistIso.hom := by
  simp only [composeSquares_hom_app, Functor.map_comp, assoc]
  have hg : g.hom.app (F.obj (𝔗.T.obj M)) ≫
      ((Functor.whiskeringRight (Finset ι) C C').obj 𝔖.i).map (S.map (t.hom.app M)) =
      S'.map (σ.map (t.hom.app M)) ≫ g.hom.app (Tw.obj (F.obj M)) :=
    (g.hom.naturality (t.hom.app M)).symm
  have hr' : r'.hom.app (F'.obj (𝔗.i.obj M)) ≫
      ((Functor.whiskeringRight (Finset ι) C' C').obj 𝔖.T').map (S'.map (e.hom.app M)) =
      S'.map (Tw'.map (e.hom.app M)) ≫ r'.hom.app (σ.obj (F.obj M)) :=
    (r'.hom.naturality (e.hom.app M)).symm
  have h := congrArg S'.map (h₁ M)
  simp only [Functor.map_comp] at h
  rw [reassoc_of% hg, reassoc_of% h, reassoc_of% hr', h₂ (F.obj M)]

/-- **The lift given by two commutative squares.** -/
def squaresLift : Lift (𝔗.mapComplexes (ComplexShape.up ℤ)) (𝔖.mapComplexes (ComplexShape.up ℤ)) :=
  systemLift hU (F ⋙ S) (F' ⋙ S') (composeSquares e g) (composeSquares t' r').hom
    (fun X s _ => inferInstanceAs (Epi ((((composeSquares t' r').app X).app s).hom)))
    (composeSquares t r).hom (composeSquares_ε t' r' δ hδ hr)
    fun M s => congrArg (fun z => NatTrans.app z s)
      (composeSquares_twist_comp e g t r t' r' v h₁ h₂ M)

/-- A degree of its value is flat if the values of the systems are. -/
theorem isFlat_squaresLift {W : CochainComplex B' ℤ}
    (h : ∀ s ∈ U, ∀ p, 𝔖.IsFlat ((S'.obj (F'.obj (W.X p))).obj s)) :
    (𝔖.mapComplexes (ComplexShape.up ℤ)).IsFlat
      ((squaresLift hU e g t r t' r' δ hδ hr v h₁ h₂).G'.obj W) :=
  isFlat_systemLift hU (F ⋙ S) (F' ⋙ S') _ _ _ _ _ _ h

end SquareZeroThickening

end CategoryTheory

end
