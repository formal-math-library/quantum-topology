/-
Tests of the sylleptic centre, for sylleptic monoidal bicategories and in five models: the discrete
delooping of a monoid with an abelian group of 2-cells, the double delooping of `ℤ/4` with nonzero
hexagonators, the connected model of integers, the linearised points of a monoid and 2-vector
spaces, graded or not.
-/
import Canon.HigherFusion.FusionTwo.SyllepticCentre
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Syllepsis
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.DeloopFourBase
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.CentreAtUnit
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectCarry
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectCentre
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic

namespace HigherFusion.SyllepticCentreSanity

universe u v w

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section General

variable {M : Type u} [Bicategory.{w, v} M] {MB : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}

/-- A 2-morphism between compatible 1-morphisms is compatible with the trivialisations: tensored
with any object it commutes with the squares of the double braiding followed by them. -/
theorem map₂_compatible {a b : SyllepticCentre Br} {f g : a ⟶ b} (η : f ⟶ g) (y : M) :
    MB.tensor.map₂ (show f.1 ×ₘ 𝟙 y ⟶ g.1 ×ₘ 𝟙 y from η.hom ×ₘ 𝟙 _) ▷
        (doubleBraiding Br.braiding).app (b.obj, y) ≫
      ((doubleBraiding Br.braiding).naturality (g.1 ×ₘ 𝟙 y)).hom ≫
        (a.trivialisation y).hom ▷ MB.tensor.map (g.1 ×ₘ 𝟙 y) ≫ (λ_ _).hom =
    ((doubleBraiding Br.braiding).naturality (f.1 ×ₘ 𝟙 y)).hom ≫
      (a.trivialisation y).hom ▷ MB.tensor.map (f.1 ×ₘ 𝟙 y) ≫ (λ_ _).hom ≫
        MB.tensor.map₂ (show f.1 ×ₘ 𝟙 y ⟶ g.1 ×ₘ 𝟙 y from η.hom ×ₘ 𝟙 _) := by
  rw [← Category.assoc, (doubleBraiding Br.braiding).naturality_naturality, Category.assoc]
  erw [whisker_exchange_assoc, leftUnitor_naturality]
  rfl

end General

section Disc

open DiscDeloop

variable {G : Type u} [AddCommMonoid G] {A : Type w} [AddCommGroup A]

/-- Trivialisations with the values `t`. -/
abbrev trivOf (t : G → A) (x : DiscDeloop G A) :
    ∀ y, (braiding G A).bApp x y ≫ (braiding G A).bApp y x ≅ 𝟙 _ := fun y => isoOf (t y.pt)

/-- The bicategory of the centre of a discrete delooping, whose coherence data instance search
does not unfold. -/
local instance centre :
    Bicategory.{w, 0} (SyllepticCentre (MB := strictMonoidal G A) (braided G A)) :=
  SyllepticCentre.bicategory

/-- The tensor of two 2-cells has the sum of their values. -/
theorem val_map₂ {p q : DiscDeloop G A × DiscDeloop G A} {g g' : p ⟶ q} (θ : g ⟶ g') :
    val A ((tensorAssociator G A).tensor.map₂ θ) = val A θ.1 + val A θ.2 := rfl

/-- Tensoring a composite with an object costs nothing. -/
theorem val_rightComp {p q r : DiscDeloop G A} (g : p ⟶ q) (g' : q ⟶ r) (x : DiscDeloop G A) :
    val A (rightComp g g' x : (tensorAssociator G A).tensorHom (g ≫ g') (𝟙 x) ≅ _).hom = 0 ∧
      val A (leftComp x g g' : (tensorAssociator G A).tensorHom (𝟙 x) (g ≫ g') ≅ _).hom = 0 := by
  constructor <;> (show (0 + 0 : A) + 0 = 0; simp)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
-- the pasting is evaluated cell by cell
/-- Through the hexagonators the trivialisation at `y ⊗ z` is the sum of those at `y` and at
`z`. -/
theorem val_trivialiseFactors (t : G → A) (x y z : DiscDeloop G A) :
    val A (trivialiseFactors (hexagonators G A) (trivOf t x) y z) = t y.pt + t z.pt := by
  simp [trivialiseFactors, rightMap₂, leftMap₂, val_map₂, (val_rightComp _ _ _).1,
    (val_rightComp _ _ _).2, bicategoricalComp, BicategoricalCoherence.iso, add_comm]

/-- At once it is the trivialisation at `y ⊗ z`. -/
theorem val_trivialiseTensor (t : G → A) (x y z : DiscDeloop G A) :
    val A (trivialiseTensor (trivOf t x) y z) = t (y.pt + z.pt) := by
  simp [trivialiseTensor, bicategoricalComp, BicategoricalCoherence.iso]

/-- Two trivialisations commute with a square of the double braiding exactly when they have the
same value. -/
theorem commutesWith_iff {p q : DiscDeloop G A × DiscDeloop G A} (f : p ⟶ q)
    (η : (doubleBraiding (braiding G A)).app p ≅ 𝟙 _)
    (η' : (doubleBraiding (braiding G A)).app q ≅ 𝟙 _) :
    CommutesWith (doubleBraiding (braiding G A)) η η' f ↔ val A η.hom = val A η'.hom := by
  have e : val A ((doubleBraiding (braiding G A)).naturality f).hom = 0 := by
    show val A ((α_ _ _ _).inv ≫ ((braiding G A).bNat f.1 f.2).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ ((braiding G A).bNat f.2 f.1).hom ≫ (α_ _ _ _).inv) = 0
    simp
  constructor
  · intro h
    have h' := congrArg (val A) h
    simp [e] at h'
    exact h'
  · intro h
    apply val_injective
    simp [e, h]

/-- An additive map is a trivialisation at every object. -/
def ofCharacter (a : DiscDeloop G A) (t : G →+ A) :
    SyllepticCentre (MB := strictMonoidal G A) (braided G A) where
  obj := a
  trivialisation := trivOf t a
  natural g := by
    obtain ⟨rfl⟩ := g
    exact (commutesWith_iff _ _ _).2 rfl
  tensor y z := val_injective ((val_trivialiseTensor t a y z).trans ((map_add t y.pt z.pt).trans
    (val_trivialiseFactors t a y z).symm))

/-- The trivialisation of an object of the centre is additive. -/
theorem trivialisation_add (X : SyllepticCentre (MB := strictMonoidal G A) (braided G A))
    (y z : G) :
    val A (X.trivialisation ⟨y + z⟩).hom =
      val A (X.trivialisation ⟨y⟩).hom + val A (X.trivialisation ⟨z⟩).hom := by
  let t : G → A := fun p => val A (X.trivialisation ⟨p⟩).hom
  have e : X.trivialisation = trivOf t X.obj := funext fun _ => Iso.ext rfl
  have h := congrArg (val A) (X.tensor ⟨y⟩ ⟨z⟩)
  rw [e] at h
  exact (val_trivialiseTensor t X.obj ⟨y⟩ ⟨z⟩).symm.trans
    (h.trans (val_trivialiseFactors t X.obj ⟨y⟩ ⟨z⟩))

/-- Not every family of 2-cells is a trivialisation. -/
theorem not_exists_square : ¬ ∃ X : SyllepticCentre (MB := strictMonoidal ℤ ℤ) (braided ℤ ℤ),
    ∀ y, val ℤ (X.trivialisation y).hom = y.pt * y.pt := by
  rintro ⟨X, hX⟩
  have := trivialisation_add X 1 1
  rw [hX, hX] at this
  simp at this

/-- A 1-morphism of the centre between two trivialisations of one object exists exactly when
they are equal. -/
theorem nonempty_hom_iff (a : DiscDeloop G A) (t t' : G →+ A) :
    Nonempty (ofCharacter a t ⟶ ofCharacter a t') ↔ t = t' := by
  constructor
  · rintro ⟨f⟩
    exact AddMonoidHom.ext fun y => (commutesWith_iff _ _ _).1 (f.property ⟨y⟩)
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- The centre is not a full sub-bicategory: two objects over one object of `B` can have no
1-morphism between them. -/
theorem exists_isEmpty_hom : ∃ X Y : SyllepticCentre (MB := strictMonoidal ℤ ℤ) (braided ℤ ℤ),
    Nonempty (X.obj ⟶ Y.obj) ∧ IsEmpty (X ⟶ Y) :=
  ⟨ofCharacter ⟨0⟩ 0, ofCharacter ⟨0⟩ (AddMonoidHom.id ℤ), ⟨𝟙 _⟩, ⟨fun f => one_ne_zero
    (DFunLike.congr_fun ((nonempty_hom_iff _ _ _).1 ⟨f⟩) 1).symm⟩⟩

/-- The identity of an object is not compatible with two different trivialisations. -/
theorem not_isCompatible_int :
    ¬ SyllepticCentre.IsCompatible (ofCharacter (⟨0⟩ : DiscDeloop ℤ ℤ) 0)
      (ofCharacter ⟨0⟩ (AddMonoidHom.id ℤ)) (𝟙 _) := fun h =>
  zero_ne_one ((commutesWith_iff _ _ _).1 (h ⟨1⟩) : (0 : ℤ) = 1)

/-- Every 2-cell between compatible 1-cells is a 2-morphism of the centre. -/
theorem exists_hom₂ {X Y : SyllepticCentre (MB := strictMonoidal G A) (braided G A)}
    (f g : X ⟶ Y) (c : A) :
    ∃ η : f ⟶ g, val A η.hom = c :=
  ⟨ObjectProperty.homMk (DiscDeloop.cell c), rfl⟩

end Disc

section Four

open DeloopFour

/-- With hexagonators `R` and `S` the only trivialisation is `-(R + S)`, as for the syllepsis. -/
theorem trivialisation_four : ∀ p y c : ZMod 4,
    (val (trivialiseTensor (β := braiding) (x := pt) (fun _ => isoOf c) pt pt) =
      val (trivialiseFactors (hexagonators (2 * p + y) y) (x := pt) (fun _ => isoOf c) pt pt)) ↔
    c = -((2 * p + y) + y) := by
  decide +kernel

/-- With nonzero hexagonators the object, which is the unit, is central, trivialised by the full
twist of the syllepsis, and in no other way. -/
theorem central_four (p m y : ZMod 4) :
    ∃ X : SyllepticCentre (MB := monoidal p m)
        (symmetric p p m p y).toBraidedMonoidalBicategory, X.obj = pt ∧
      (∀ a, val (X.trivialisation a).hom =
        val ((symmetric p p m p y).syllepsis.fullTwistIso X.obj a).hom) ∧
      ∀ Y : SyllepticCentre (MB := monoidal p m) (symmetric p p m p y).toBraidedMonoidalBicategory,
        val (Y.trivialisation pt).hom = val (X.trivialisation pt).hom := by
  refine ⟨⟨pt, fun _ => isoOf (-((2 * p + y) + y)), fun {a b} g => ?_, fun a b => ?_⟩, rfl,
    fun a => ?_, fun Y => ?_⟩
  · cases a; cases b; cases g
    generalize -((2 * p + y) + y) = c
    show CommutesWith (doubleBraiding braiding) (isoOf c) (isoOf c) _
    unfold CommutesWith
    revert c
    decide +kernel
  · cases a; cases b
    exact (trivialisation_four p y _).2 rfl
  · cases a
    show val (isoOf (a := pt) (b := pt) (x := ()) (y := ()) (-((2 * p + y) + y))).hom =
      val ((syllepsis (-(2 * p + y + y))).fullTwistIso pt pt).hom
    revert p y
    decide +kernel
  · obtain ⟨o, τ, hn, ht⟩ := Y
    cases o
    have e : τ = fun _ => isoOf (val (τ pt).hom) := funext fun a => by cases a; exact Iso.ext rfl
    have h := congrArg val (ht pt pt)
    rw [e] at h
    exact (trivialisation_four p y _).1 h

end Four

section Connected

open ConnectedIntegerModel

/-- A trivialisation must be natural: in the connected model of integers none has the values
`y`, which are additive. -/
theorem not_exists_connected : ¬ ∃ X : SyllepticCentre (MB := kM) kSm.toBraidedMonoidalBicategory,
    ∀ y, ConnectedIntegerModel.val (X.trivialisation y).hom = y.n := by
  rintro ⟨X, hX⟩
  have e : (0 + (0 + (0 + (0 + 0)))) +
      (ConnectedIntegerModel.val (X.trivialisation ⟨0⟩).hom + 0) =
      ConnectedIntegerModel.val (X.trivialisation ⟨1⟩).hom + 0 :=
    congrArg ConnectedIntegerModel.val (X.natural (oneCell ⟨0⟩ ⟨1⟩ 0))
  rw [hX, hX] at e
  simp at e

end Connected

section Carry

open GradedTwoVect

/-- Nonzero hexagonators keep objects out of the centre: in the carry braiding of rational
2-vector spaces graded by `ℤ/3` no line of a degree other than zero has a trivialisation of its
double braiding, though every line commutes with every other. -/
theorem not_exists_line_carry (g : Three) (hg : g ≠ 1) :
    ¬ ∃ X : SyllepticCentre carryBraided, X.obj = (⟨Unit, fun _ => g⟩ : GradedTwoVect ℚ Three) := by
  rintro ⟨X, hX⟩
  have h : ∀ i : X.obj.ι, X.obj.deg i = 1 := deg_eq_one X
  rw [hX] at h
  exact hg (h ())

end Carry

section Plain

open GradedTwoVect

/-- Every 2-vector space is central in exactly one way: since trivialisations are natural for all
1-morphisms, not only for the equivalences, the trivialisation at the unit fixes the others. -/
theorem existsUnique_twoVect (k : Type u) [Field k] (X : GradedTwoVect k PUnit.{1}) :
    ∃! Z : SyllepticCentre (braided k PUnit.{1}), Z.obj = X := by
  refine ⟨centreOf X, rfl, ?_⟩
  rintro Z rfl
  exact SyllepticCentre.ext rfl (heq_of_eq (funext fun y => Iso.ext (trivialisation_hom_eq Z y)))

end Plain

section Linear

open HigherFusion.Linearisation CategoryTheory.Linearisation

attribute [local instance] LocallyDiscrete.discreteSymmetricCategory isIso_bicategoricalComp

/-- The braiding of the linearised points of a commutative monoid. -/
def pointsBraided (M : Type) [CommMonoid M] :
    BraidedMonoidalBicategory (monoidalBicategory (ZMod 2) (Discrete M)).toTensorAssociator
      (monoidalBicategory (ZMod 2) (Discrete M)).pentagonator
      (monoidalBicategory (ZMod 2) (Discrete M)).associahedron
      (monoidalBicategory (ZMod 2) (Discrete M)).tensorUnit
      (monoidalBicategory (ZMod 2) (Discrete M)).twoUnitors :=
  (symmetricMonoidalBicategory (ZMod 2) (Discrete M)).toBraidedMonoidalBicategory

/-- The categories of 1-morphisms of the centre of linearised points are linear, with the scalars
of the underlying 2-morphisms. -/
theorem scalar_smul (M : Type) [CommMonoid M] (X Y : SyllepticCentre (pointsBraided M))
    (f g : X ⟶ Y) (r : ZMod 2) (η : f ⟶ g) :
    scalar (r • η).hom = r * scalar η.hom := rfl

set_option backward.isDefEq.respectTransparency false in
-- instance search must unfold the cells of the double braiding
/-- Every object of the linearisation of a symmetric monoidal category is central, trivialised
by the full twist of the syllepsis. -/
theorem exists_central (R : Type u) [CommRing R] [Subsingleton Rˣ] (C : Type w) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] (x : Linearisation R C) :
    ∃ X : SyllepticCentre (MB := monoidalBicategory R C)
      (symmetricMonoidalBicategory R C).toBraidedMonoidalBicategory, X.obj = x := by
  refine ⟨⟨x, (symmetricMonoidalBicategory R C).syllepsis.fullTwistIso x, fun g => ?_,
    fun y z => ?_⟩, rfl⟩
  · refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;> infer_instance
  · refine @eq_of_isIso _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ <;>
      (dsimp only [trivialiseTensor, trivialiseFactors, rightMap₂, leftMap₂]; infer_instance)

end Linear

end HigherFusion.SyllepticCentreSanity

namespace Supplements.SyllepticCentreSanity

universe u v w

open CategoryTheory Bicategory HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {MB : MonoidalBicategory M}
  {Sy : SyllepticMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}

/-- Every object of a sylleptic monoidal bicategory is central, trivialised by the full twist of
the syllepsis. -/
theorem exists_obj_eq (x : M) : ∃ X : SyllepticCentre Sy.toBraidedMonoidalBicategory,
    X.obj = x ∧ ∀ y, X.trivialisation y = Sy.syllepsis.fullTwistIso X.obj y :=
  ⟨{ obj := x
     trivialisation := Sy.syllepsis.fullTwistIso x
     natural := commutesWith_fullTwistIso Sy.syllepsis (𝟙 x)
     tensor := trivialiseTensor_fullTwistIso Sy.syllepsis Sy.compatR x }, rfl, fun _ => rfl⟩

/-- Between the trivialisations by the full twist every 1-morphism is compatible, so that the
sylleptic monoidal bicategory is a full part of its centre. -/
theorem isCompatible_of_fullTwist {X Y : SyllepticCentre Sy.toBraidedMonoidalBicategory}
    (hX : ∀ y, X.trivialisation y = Sy.syllepsis.fullTwistIso X.obj y)
    (hY : ∀ y, Y.trivialisation y = Sy.syllepsis.fullTwistIso Y.obj y) (f : X.obj ⟶ Y.obj) :
    SyllepticCentre.IsCompatible X Y f := fun y => by
  rw [hX, hY]
  exact commutesWith_fullTwistIso Sy.syllepsis f (𝟙 y)

/-- Compatibility with the unit object `I` follows from the laws: the trivialisation of the double
braiding of `x` with `I` consists of the canonical 2-morphisms `β_{x,I} ≫ l_x ≅ r_x` and
`β_{I,x} ≫ r_x ≅ l_x`. -/
theorem exists_trivialisation_unit {Br : BraidedMonoidalBicategory MB.toTensorAssociator
    MB.pentagonator MB.associahedron MB.tensorUnit MB.twoUnitors} (X : SyllepticCentre Br) :
    ∃ (u : Br.braiding.bApp MB.tensorUnit.unit X.obj ≫ MB.tensorUnit.rApp X.obj ≅
        MB.tensorUnit.lApp X.obj)
      (v : Br.braiding.bApp X.obj MB.tensorUnit.unit ≫ MB.tensorUnit.lApp X.obj ≅
        MB.tensorUnit.rApp X.obj),
      UnitCentre.IsLeft Br.hexagonators MB.twoUnitors u ∧
        UnitCentre.IsRight Br.hexagonators MB.twoUnitors v ∧
          whiskerRightIso (X.trivialisation MB.tensorUnit.unit) (MB.tensorUnit.rApp X.obj) ≪≫
              λ_ (MB.tensorUnit.rApp X.obj) =
            α_ _ _ _ ≪≫ whiskerLeftIso (Br.braiding.bApp X.obj MB.tensorUnit.unit) u ≪≫ v :=
  let ⟨u, hu⟩ := UnitCentre.exists_isLeft Br.hexagonators MB.twoUnitors X.obj
  let ⟨v, hv⟩ := UnitCentre.exists_isRight Br.hexagonators MB.twoUnitors X.obj
  ⟨u, v, hu, hv, SyllepticCentre.trivialisation_unit X hu hv⟩

end Supplements.SyllepticCentreSanity
