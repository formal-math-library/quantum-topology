import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenImmersionAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicPoint
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicSupport
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProperComparison

/-!
# The operations on holonomic complexes satisfy the formal properties

The facts about closed immersions and projections from which all the formal properties follow
are collected; given them, the operations on holonomic complexes over an algebraically closed
field form an instance of `ClassicalLanglands.ProperComparison.Operations`, to which the
comparison of the two direct images along proper maps applies.

## Main definitions

* `ClassicalLanglands.ProperComparison.HolonomicInputs`
* `ClassicalLanglands.ProperComparison.HolonomicInputs.operations`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The facts about closed immersions and projections behind the formal properties. -/
structure HolonomicInputs (P : HolonomicPreservation.{w} k) where
  closedAdj {X Y : SmoothVariety k} (g : X ⟶ Y) : IsClosedImmersion (toSchemeHom g) →
    ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit
  closedDual {X Y : SmoothVariety k} (g : X ⟶ Y) : IsClosedImmersion (toSchemeHom g) →
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y)
  starAdj (X Y : SmoothVariety k) :
    Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      P.holPush (pullbackSnd (toPoint X) (toPoint Y)))
  graphComp {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)) :
    IsClosedImmersion (toSchemeHom g) →
    Nonempty (P.holPush g ⋙ P.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
      P.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z)))
  /-- The shift between `p^*` and `p^!` for a projection. -/
  twist (X Y : SmoothVariety k) : Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) ⥤
    Hol.{w} (pullbackVariety (toPoint X) (toPoint Y))
  isEquivalence_twist (X Y : SmoothVariety k) : (twist X Y).IsEquivalence
  pullAdj (X Y : SmoothVariety k) :
    Nonempty (P.holPull (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      twist X Y ⋙ P.holPush (pullbackSnd (toPoint X) (toPoint Y)))
  twistComm (X Y Y' : SmoothVariety k) (h : Y' ⟶ Y)
    (q : pullbackVariety (toPoint X) (toPoint Y') ⟶ pullbackVariety (toPoint X) (toPoint Y)) :
    q ≫ pullbackFst _ _ = pullbackFst _ _ → q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ h →
      Nonempty (twist X Y ⋙ P.holPull q ≅ P.holPull q ⋙ twist X Y')

namespace HolonomicInputs

variable {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
theorem nonempty_pushComp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (P.holPush f ⋙ P.holPush g ≅ P.holPush (f ≫ g)) :=
  P.nonempty_holPushComp (fun g hg => ⟨(I.closedAdj g hg).choose⟩) I.closedDual
    I.starAdj I.graphComp f g

include I in
theorem nonempty_adjunctions {X Y : SmoothVariety k} (f : X ⟶ Y) :
    Nonempty (P.holBang f ⊣ P.holPull f) ∧ Nonempty (P.holStar f ⊣ P.holPush f) :=
  P.nonempty_adjunctions (fun g hg => ⟨(I.closedAdj g hg).choose⟩) I.closedDual
    I.starAdj I.graphComp f

variable [IsAlgClosed k]

/-- The operations on holonomic complexes. -/
def operations : Operations (fun X : SmoothVariety k => Hol.{w} X) where
  pull f := P.holPull f
  push f := P.holPush f
  bang f := P.holBang f
  star f := P.holStar f
  pullCommShift _ := inferInstance
  pushCommShift _ := inferInstance
  isTriangulated_pull _ := inferInstance
  isTriangulated_push _ := inferInstance
  bangAdj f := (I.nonempty_adjunctions f).1.some
  starAdj f := (I.nonempty_adjunctions f).2.some
  pullComp := P.nonempty_holPullComp
  pushComp f g := I.nonempty_pushComp f g
  push_id := P.nonempty_holPush_id fun g hg => ⟨(I.closedAdj g hg).choose⟩
  baseChange g' f' f g h := P.nonempty_holBaseChange (fun f g => I.nonempty_pushComp f g)
    I.closedAdj I.twist I.isEquivalence_twist I.pullAdj I.twistComm
    g' f' f g h
  bangIsoPush_of_isClosedImmersion f _ :=
    P.nonempty_holBang_iso_holPush I.closedDual f ‹_›
  pushFullyFaithful_of_isClosedImmersion f _ :=
    haveI := (I.closedAdj f ‹_›).choose_spec
    (I.closedAdj f ‹_›).choose.fullyFaithfulLOfIsIsoUnit
  openAdj f _ := P.holOpenAdjunction f
  isIso_openAdj_counit f _ := P.isIso_counit_holOpenAdjunction f
  isZero_of_point _ h := P.isZero_of_holStar_at_points P.holBiduality h
  exists_support_leftAdjoint U := P.exists_holSupport_leftAdjoint P.holBiduality _ U
  unitObject := holUnit
  isIso_of_ne_zero := isIso_of_ne_zero_holUnit
  prop_point Q := fun hQ N => prop_holUnit_generates Q hQ N

end HolonomicInputs

end ClassicalLanglands.ProperComparison
