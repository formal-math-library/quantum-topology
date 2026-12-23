/-
Braidings of `DiscDeloop G A` whose inverse has unit and counit cells that are not identities.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Supplements.Bicategory.DiscDeloopLaws

/-!
# Twisted braidings

For a function `t` of two objects, the braiding of `DiscDeloop G A` has the same inverse with unit
`-t` and counit `t`.
-/

universe u w

open CategoryTheory Bicategory CategoryTheory.Bicategory.DiscDeloop Supplements
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.CrossingCharge

variable {G : Type u} {A : Type w} [AddCommMonoid G] [AddCommGroup A] (t : G → G → A)

@[simp] theorem val_braiding_hom {X Y : DiscDeloop G A × DiscDeloop G A} (f : X ⟶ Y) :
    val A ((braiding G A).hom.naturality f).hom = 0 := rfl

@[simp] theorem val_braiding_inv {X Y : DiscDeloop G A × DiscDeloop G A} (f : X ⟶ Y) :
    val A ((braiding G A).inv.naturality f).hom = 0 := rfl

/-- The braiding with unit `-t` and counit `t`. -/
def twistBraiding : Braiding (tensorAssociator G A) where
  hom := (braiding G A).hom
  inv := (braiding G A).inv
  unit := Pseudofunctor.StrongTrans.isoMk (fun X => isoOf (-t X.1.pt X.2.pt)) fun {X Y} f => by
    obtain rfl : X = Y := Prod.ext f.1.eq f.2.eq
    exact val_injective (by simp)
  counit := Pseudofunctor.StrongTrans.isoMk (fun X => isoOf (t X.1.pt X.2.pt)) fun {X Y} f => by
    obtain rfl : X = Y := Prod.ext f.1.eq f.2.eq
    exact val_injective (by simp)
  left_triangle := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro X
    apply val_injective
    simp [leftZigzagIso, leftZigzag, bicategoricalComp]

@[simp] theorem val_bCounitIso_twist (X Y : DiscDeloop G A) :
    val A ((twistBraiding t).bCounitIso X Y).hom = t X.pt Y.pt := rfl

@[simp] theorem val_bAdjunction_unit_twist (X Y : DiscDeloop G A) :
    val A ((twistBraiding t).bAdjunction X Y).unit = -t X.pt Y.pt := rfl

@[simp] theorem val_bAdjunction_counit_twist (X Y : DiscDeloop G A) :
    val A ((twistBraiding t).bAdjunction X Y).counit = t X.pt Y.pt := rfl

variable (R S : G → G → G → A)

/-- The hexagonators with values `R` and `S`. -/
def twistHexagonators : Hexagonators (twistBraiding t) where
  hexR := (DiscDeloopLaws.hexagonators R S).hexR
  hexR_naturality := (DiscDeloopLaws.hexagonators R S).hexR_naturality
  hexS := (DiscDeloopLaws.hexagonators R S).hexS
  hexS_naturality := (DiscDeloopLaws.hexagonators R S).hexS_naturality

variable {R S}

@[simp] theorem val_hexR_twist (X Y Z : DiscDeloop G A) :
    val A ((twistHexagonators t R S).hexR X Y Z).hom = R X.pt Y.pt Z.pt := rfl

@[simp] theorem val_hexS_twist (X Y Z : DiscDeloop G A) :
    val A ((twistHexagonators t R S).hexS X Y Z).hom = S X.pt Y.pt Z.pt := rfl

/-- The syllepsis with value zero. -/
def twistSyllepsis : Syllepsis (twistBraiding t) where
  app := (syllepsis fun _ _ => 0).app
  naturality := (syllepsis fun _ _ => 0).naturality

@[simp] theorem val_app_twist (X Y : DiscDeloop G A) :
    val A ((twistSyllepsis t).app X Y).hom = 0 := rfl

attribute [local simp] DiscDeloopLaws.val_bicategoricalComp

theorem val_compatRSide_twist (X Y Z : DiscDeloop G A) :
    val A ((twistSyllepsis t).compatRSide (twistHexagonators t R S) X Y Z) =
      t (Y.pt + Z.pt) X.pt - S Y.pt Z.pt X.pt - t Y.pt X.pt - t Z.pt X.pt := by
  simp [Syllepsis.compatRSide, Hexagonators.hexSConj]
  abel

theorem val_compatSSide_twist (X Y Z : DiscDeloop G A) :
    val A ((twistSyllepsis t).compatSSide (twistHexagonators t R S) X Y Z) =
      t Z.pt (X.pt + Y.pt) - R Z.pt X.pt Y.pt - t Z.pt X.pt - t Z.pt Y.pt := by
  simp [Syllepsis.compatSSide, Hexagonators.hexRConj]
  abel

theorem val_fullTwistIso_twist (X Y : DiscDeloop G A) :
    val A ((twistSyllepsis t).fullTwistIso X Y).hom = t Y.pt X.pt := by
  simp [Syllepsis.fullTwistIso]

theorem val_shuffleTwoTwoA_twist (X Y Z W : DiscDeloop G A) :
    val A ((twistHexagonators t R S).shuffleTwoTwoA (pentagonator A fun _ _ _ _ => 0) X Y Z W) =
      S X.pt Y.pt (Z.pt + W.pt) - R (X.pt + Y.pt) Z.pt W.pt := by
  simp [Hexagonators.shuffleTwoTwoA]
  abel

theorem val_shuffleTwoTwoB_twist (X Y Z W : DiscDeloop G A) :
    val A ((twistHexagonators t R S).shuffleTwoTwoB (pentagonator A fun _ _ _ _ => 0) X Y Z W) =
      S X.pt Y.pt Z.pt + S X.pt Y.pt W.pt - R X.pt Z.pt W.pt - R Y.pt Z.pt W.pt := by
  simp only [Hexagonators.shuffleTwoTwoB, DiscDeloopLaws.val_bicategoricalComp, val_whiskerLeft,
    val_whiskerRight, val_id, zero_add, add_zero]
  simp
  abel

variable (R S) in
/-- The equations between functions that make them hexagonators, and the counit of the braiding, of
a symmetric monoidal bicategory with zero syllepsis. -/
structure Equations : Prop where
  oneThree (a b c d : G) : R a b (c + d) + R a c d = R a (b + c) d + R a b c
  threeOne (a b c d : G) : S (a + b) c d + S a b d = S a (b + c) d + S b c d
  twoTwo (a b c d : G) : S a b (c + d) - R (a + b) c d = S a b c + S a b d - R a c d - R b c d
  breen (a b c : G) : R a c b + S b a c = R a b c + S a b c
  compatR (a b c : G) : R a b c = t (b + c) a - S b c a - t b a - t c a
  compatS (a b c : G) : S a b c = t c (a + b) - R c a b - t c a - t c b
  symmetric (a b : G) : t a b = t b a

namespace Equations

variable {t} (h : Equations t R S)
include h

theorem shuffleOneThree :
    (twistHexagonators t R S).ShuffleOneThree (pentagonator A fun _ _ _ _ => 0) :=
  (DiscDeloopLaws.shuffleOneThree_iff (DiscDeloopLaws.hexagonators R S) fun _ _ _ _ => 0).2
    fun a b c d => by simpa using h.oneThree a b c d

theorem shuffleThreeOne :
    (twistHexagonators t R S).ShuffleThreeOne (pentagonator A fun _ _ _ _ => 0) :=
  (DiscDeloopLaws.shuffleThreeOne_iff (DiscDeloopLaws.hexagonators R S) fun _ _ _ _ => 0).2
    fun a b c d => by simpa using h.threeOne a b c d

theorem shuffleTwoTwo :
    (twistHexagonators t R S).ShuffleTwoTwo (pentagonator A fun _ _ _ _ => 0) := fun X Y Z W =>
  val_injective ((val_shuffleTwoTwoA_twist t X Y Z W).trans
    ((h.twoTwo _ _ _ _).trans (val_shuffleTwoTwoB_twist t X Y Z W).symm))

theorem breenPolytope : (twistHexagonators t R S).BreenPolytope :=
  (DiscDeloopLaws.breenPolytope_iff (DiscDeloopLaws.hexagonators R S)).2 h.breen

theorem syllepsis_compatR : (twistSyllepsis t).CompatR (twistHexagonators t R S) := fun X Y Z =>
  val_injective ((h.compatR _ _ _).trans (val_compatRSide_twist t X Y Z).symm)

theorem syllepsis_compatS : (twistSyllepsis t).CompatS (twistHexagonators t R S) := fun X Y Z =>
  val_injective ((h.compatS _ _ _).trans (val_compatSSide_twist t X Y Z).symm)

theorem syllepsis_symmetric : (twistSyllepsis t).Symmetric := fun X Y =>
  val_injective (by simp [leftZigzag, val_fullTwistIso_twist, h.symmetric X.pt])

end Equations

variable {t} in
/-- The symmetric monoidal bicategory with hexagonators `R` and `S`, counit `t` of the braiding and
zero syllepsis. -/
def twistSymMonBicat (h : Equations t R S) : SymMonBicat.{w, 0, u} where
  carrier := DiscDeloop G A
  monoidal := strictMonoidal G A
  sylleptic :=
    { unitLaws := ⟨rfl, (strictMonoidal G A).unitPrism₂, (strictMonoidal G A).unitPrism₃⟩
      braiding := twistBraiding t
      hexagonators := twistHexagonators t R S
      shuffleOneThree := h.shuffleOneThree
      shuffleThreeOne := h.shuffleThreeOne
      shuffleTwoTwo := h.shuffleTwoTwo
      breenPolytope := h.breenPolytope
      syllepsis := twistSyllepsis t
      compatR := h.syllepsis_compatR
      compatS := h.syllepsis_compatS }
  isSymmetric := h.syllepsis_symmetric

end ComplementaryLemmas.CrossingCharge
