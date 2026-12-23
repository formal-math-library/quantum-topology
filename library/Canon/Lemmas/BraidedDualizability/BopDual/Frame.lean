/-
The data from which a zigzag composite of central algebras is computed.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Basic
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.PrTensor.RegularAlgebra
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Crossed pairs, pair presentations and zigzag frames

The two zigzags of the duality between a braided tensor category `A` and its braiding reverse
are one computation. This file holds the notions through which it is stated.

* `BraidedDualizability.BrDual.IsCrossed`: a monoidal isomorphism `F (R w, 𝟙) ≅ F (𝟙, L w)`
  that respects the crossings made by the half-braidings of `R` and of `L`. It is what a
  balancing compatible with tensor products amounts to.
* `BraidedDualizability.BrDual.PairIso`: a functor into the Drinfeld centre of a product,
  presented by two functors into the centres of the factors.
* `BraidedDualizability.BrDual.ZigzagFrame`: two central algebras `A ⟶ X ⟶ A`, both presented
  on `A × A`, with the four central functors of a zigzag on the generators of `X`.
* `BraidedDualizability.BrDual.ZigzagChain`: the functor that composes such a pair to the
  regular algebra of `A`.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

section Crossed

variable {C D E W : Type*} [Category C] [Category D] [Category E] [Category W]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- The functor `c ↦ F (c, 𝟙)` is monoidal. -/
@[instance_reducible]
noncomputable def sectLCompMonoidal (F : C × D ⥤ E) [F.Monoidal] :
    (Prod.sectL C (𝟙_ D) ⋙ F).Monoidal :=
  letI := PrTensor.sectLMonoidal C D
  inferInstance

/-- The functor `d ↦ F (𝟙, d)` is monoidal. -/
@[instance_reducible]
noncomputable def sectRCompMonoidal (F : C × D ⥤ E) [F.Monoidal] :
    (Prod.sectR (𝟙_ C) D ⋙ F).Monoidal :=
  letI := PrTensor.sectRMonoidal C D
  inferInstance

attribute [local instance] sectLCompMonoidal sectRCompMonoidal

/-- The functor `w ↦ F (R w, 𝟙)`. -/
abbrev firstLeg (R : W ⥤ Center C) (F : C × D ⥤ E) : W ⥤ E :=
  (R ⋙ Center.forget C) ⋙ Prod.sectL C (𝟙_ D) ⋙ F

/-- The functor `w ↦ F (𝟙, L w)`. -/
abbrev secondLeg (L : W ⥤ Center D) (F : C × D ⥤ E) : W ⥤ E :=
  (L ⋙ Center.forget D) ⋙ Prod.sectR (𝟙_ C) D ⋙ F

variable (F : C × D ⥤ E) [F.Monoidal]

/-- The crossing of `F (x, 𝟙)` past `F p` by the half-braiding of an object `x` of the
centre of the first factor. -/
def crossFirst (x : Center C) (p : C × D) :
    F.obj (x.1, 𝟙_ D) ⊗ F.obj p ⟶ F.obj p ⊗ F.obj (x.1, 𝟙_ D) :=
  μ F (x.1, 𝟙_ D) p ≫ F.map (Prod.mkHom (x.2.β p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv)) ≫
    δ F p (x.1, 𝟙_ D)

/-- The crossing of `F (𝟙, y)` past `F p` by the half-braiding of an object `y` of the
centre of the second factor. -/
def crossSecond (y : Center D) (p : C × D) :
    F.obj (𝟙_ C, y.1) ⊗ F.obj p ⟶ F.obj p ⊗ F.obj (𝟙_ C, y.1) :=
  μ F (𝟙_ C, y.1) p ≫ F.map (Prod.mkHom ((λ_ p.1).hom ≫ (ρ_ p.1).inv) (y.2.β p.2).hom) ≫
    δ F p (𝟙_ C, y.1)

variable [MonoidalCategory W] {R : W ⥤ Center C} {L : W ⥤ Center D} [R.Monoidal] [L.Monoidal]

/-- A monoidal isomorphism `σ : F (R w, 𝟙) ≅ F (𝟙, L w)` is crossed when it carries the
crossing by the half-braiding of `R w` to the crossing by that of `L w`. -/
structure IsCrossed (σ : firstLeg R F ≅ secondLeg L F) : Prop where
  /-- The isomorphism is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal σ.hom
  /-- The isomorphism respects the crossings past every `F p`. -/
  cross (w : W) (p : C × D) :
    σ.hom.app w ▷ F.obj p ≫ crossSecond F (L.obj w) p =
      crossFirst F (R.obj w) p ≫ F.obj p ◁ σ.hom.app w

end Crossed

section Pair

variable {C C' E V : Type*} [Category C] [Category C'] [Category E] [Category V]
  [MonoidalCategory C] [MonoidalCategory C'] [MonoidalCategory E] [MonoidalCategory V]

/-- A presentation of `G : V ⥤ Center E` as the pair of `G₁` and `G₂` through `T : C × C' ⥤ E`:
a monoidal isomorphism `T (G₁ v, G₂ v) ≅ G v` under which the half-braiding of `G v` with
`T (c, c')` is the pair of the half-braidings with `c` and with `c'`. -/
structure PairIso (T : C × C' ⥤ E) [T.Monoidal] (G₁ : V ⥤ Center C) (G₂ : V ⥤ Center C')
    (G : V ⥤ Center E) [G₁.Monoidal] [G₂.Monoidal] [G.Monoidal] where
  /-- The isomorphism `T (G₁ v, G₂ v) ≅ G v`. -/
  iso : (G₁ ⋙ Center.forget C).prod' (G₂ ⋙ Center.forget C') ⋙ T ≅ G ⋙ Center.forget E
  /-- The isomorphism is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal iso.hom
  /-- The half-braiding of `G v` with `T (c, c')` is the pair of half-braidings. -/
  halfBraiding (v : V) (c : C) (c' : C') :
    iso.hom.app v ▷ T.obj (c, c') ≫ ((G.obj v).2.β (T.obj (c, c'))).hom =
      μ T ((G₁.obj v).1, (G₂.obj v).1) (c, c') ≫
        T.map (Prod.mkHom ((G₁.obj v).2.β c).hom ((G₂.obj v).2.β c').hom) ≫
          δ T (c, c') ((G₁.obj v).1, (G₂.obj v).1) ≫ T.obj (c, c') ◁ iso.hom.app v

end Pair

section Frame

universe u

open PrTensor

attribute [local instance] sectLMonoidal sectRMonoidal PrTensorLemmas.constUnitMonoidalB
  TensorCat.prodFstMonoidal TensorCat.prodSndMonoidal

variable {k : Type u} [Field k]

/-- The canonical central functor `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)` of a braided tensor
category, as a functor to the centre of the category itself. -/
noncomputable abbrev regularPair (A : BrTensCat k) :
    A.carrier × A.carrier ⥤ Center A.carrier :=
  CentralAlg.regular.centralFunctor A

/-- The canonical central functor of a braided tensor category is monoidal. -/
@[instance_reducible]
noncomputable def regularPairMonoidal (A : BrTensCat k) : (regularPair A).Monoidal :=
  PrTensorLemmas.regularFunctorMonoidal A.carrier

attribute [local instance] regularPairMonoidal

/-- A zigzag frame over `A` on central algebras `I : A ⟶ X` and `J : X ⟶ A`: presentations of
`I` and of `J` on `A × A`, generators `A × (A × A) ⥤ X`, and the central functors on them. At
`(x, (y, z))` that of `I` for `X` is the pair of `x`, crossing as from the right, and of the
canonical functor at `(y, z)`; that of `J` is the pair of the canonical functor at `(x, y)`
and of `z`, crossing as from the left. The central functors for `A` are those of the outer
factors. -/
structure ZigzagFrame (A X : BrTensCat k) (I : CentralAlg A X) (J : CentralAlg X A) where
  /-- The generators of `I`. -/
  first : A.carrier × A.carrier ⥤ I.carrier
  /-- They are monoidal. -/
  [firstMonoidal : first.Monoidal]
  /-- They exhibit `I` as a Deligne–Kelly product. -/
  first_universal : IsDeligneKellyProduct k (Functor.curry.obj first)
  /-- The generators of `J`. -/
  second : A.carrier × A.carrier ⥤ J.carrier
  /-- They are monoidal. -/
  [secondMonoidal : second.Monoidal]
  /-- They exhibit `J` as a Deligne–Kelly product. -/
  second_universal : IsDeligneKellyProduct k (Functor.curry.obj second)
  /-- The generators of `X`. -/
  middle : A.carrier × (A.carrier × A.carrier) ⥤ X.carrier
  /-- They are monoidal. -/
  [middleMonoidal : middle.Monoidal]
  /-- They detect transformations of cocontinuous linear functors. -/
  middle_dense : TensDual.IsCocontDense k middle
  /-- At a neutral middle slot they are cocontinuous and linear in the two outer slots. -/
  middle_outer : IsCocontinuousBilinear k (Functor.curry.obj
    ((CategoryTheory.Prod.fst A.carrier A.carrier).prod'
        (((Functor.const _).obj (𝟙_ A.carrier)).prod'
          (CategoryTheory.Prod.snd A.carrier A.carrier)) ⋙ middle))
  /-- The central functor of `I` for `X`. -/
  firstMiddle : PairIso first
    (CategoryTheory.Prod.fst _ _ ⋙ Center.ofBraided A.bop.carrier)
    (CategoryTheory.Prod.snd _ _ ⋙ regularPair A)
    (middle ⋙ (I.right : X.carrier ⥤ Center I.carrier))
  /-- The central functor of `J` for `X`. -/
  secondMiddle : PairIso second
    ((CategoryTheory.Prod.fst A.carrier (A.carrier × A.carrier)).prod'
        (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst A.carrier A.carrier) ⋙
      regularPair A)
    (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd A.carrier A.carrier ⋙
      Center.ofBraided A.carrier)
    (middle ⋙ J.left)
  /-- The central functor of `I` for `A`. -/
  outerLeft : PairIso first (Center.ofBraided A.carrier)
    ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier))) I.left
  /-- The central functor of `J` for `A`. -/
  outerRight : PairIso second ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier)))
    (Center.ofBraided A.bop.carrier) (J.right : A.carrier ⥤ Center J.carrier)

instance ZigzagFrame.instMonoidalFirst {A X : BrTensCat k} {I : CentralAlg A X}
    {J : CentralAlg X A} (fr : ZigzagFrame A X I J) : fr.first.Monoidal :=
  fr.firstMonoidal

instance ZigzagFrame.instMonoidalSecond {A X : BrTensCat k} {I : CentralAlg A X}
    {J : CentralAlg X A} (fr : ZigzagFrame A X I J) : fr.second.Monoidal :=
  fr.secondMonoidal

instance ZigzagFrame.instMonoidalMiddle {A X : BrTensCat k} {I : CentralAlg A X}
    {J : CentralAlg X A} (fr : ZigzagFrame A X I J) : fr.middle.Monoidal :=
  fr.middleMonoidal

attribute [local instance] sectLCompMonoidal sectRCompMonoidal

/-- A chain on a zigzag frame: a monoidal functor `(i, j) ↦ P (i, j)` from `I × J` to `A`,
cocontinuous and linear in each variable, with a crossed middle isomorphism over `X`, the
identity on the generators of the outer left factor, and the central structure of the regular
algebra of `A`. It is what makes the regular algebra the composite of `I` and `J`. -/
structure ZigzagChain {A X : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X A}
    (fr : ZigzagFrame A X I J) where
  /-- The functor of two variables. -/
  functor : I.carrier ⥤ J.carrier ⥤ A.carrier
  /-- It is monoidal. -/
  [monoidal : (Functor.uncurry.obj functor).Monoidal]
  /-- It is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k functor
  /-- The middle isomorphism `P (R w, 𝟙) ≅ P (𝟙, L w)`. -/
  middleIso : firstLeg (I.right : X.carrier ⥤ Center I.carrier) (Functor.uncurry.obj functor) ≅
    secondLeg J.left (Functor.uncurry.obj functor)
  /-- The middle isomorphism is crossed. -/
  middleIso_isCrossed : IsCrossed (Functor.uncurry.obj functor) middleIso
  /-- On the outer left factor the functor is the identity. -/
  slotIso : (Prod.sectL A.carrier (𝟙_ A.carrier) ⋙ fr.first) ⋙
      Prod.sectL I.carrier (𝟙_ J.carrier) ⋙ Functor.uncurry.obj functor ≅ 𝟭 A.carrier
  /-- The isomorphism `P (I.left a, J.right q) ≅ a ⊗ q` of central functors. -/
  centralIso : ((I.left ⋙ Center.forget I.carrier).prod (J.right ⋙ Center.forget J.carrier)) ⋙
      Functor.uncurry.obj functor ≅
    regularPair A ⋙ Center.forget A.carrier
  /-- The isomorphism of central functors is monoidal. -/
  centralIso_isMonoidal : NatTrans.IsMonoidal centralIso.hom
  /-- The half-braiding of the regular algebra at `P (c, d)` is the pair of half-braidings. -/
  centralIso_halfBraiding (p : A.carrier × A.carrier) (c : I.carrier) (d : J.carrier) :
    (centralIso.hom.app p ▷ (Functor.uncurry.obj functor).obj (c, d)) ≫
        (((regularPair A).obj p).2.β ((Functor.uncurry.obj functor).obj (c, d))).hom =
      μ (Functor.uncurry.obj functor) ((I.left.obj p.1).1, (J.right.obj p.2).1) (c, d) ≫
        (Functor.uncurry.obj functor).map
          (Prod.mkHom ((I.left.obj p.1).2.β c).hom ((J.right.obj p.2).2.β d).hom) ≫
          δ (Functor.uncurry.obj functor) (c, d) ((I.left.obj p.1).1, (J.right.obj p.2).1) ≫
            ((Functor.uncurry.obj functor).obj (c, d) ◁ centralIso.hom.app p)

instance ZigzagChain.instMonoidal {A X : BrTensCat k} {I : CentralAlg A X}
    {J : CentralAlg X A} {fr : ZigzagFrame A X I J} (ch : ZigzagChain fr) :
    (Functor.uncurry.obj ch.functor).Monoidal :=
  ch.monoidal

end Frame

end BraidedDualizability.BrDual
