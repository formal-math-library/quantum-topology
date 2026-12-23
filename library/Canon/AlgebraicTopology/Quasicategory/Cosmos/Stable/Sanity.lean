import Canon.AlgebraicTopology.Quasicategory.Cosmos.Stable
import Canon.Lemmas.ComplementaryLemmas.Cosmos.CospanCategory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for loops, suspensions, fibres and cofibres

The definitions are tested in three 2-categories.

* In the 2-category of categories, whatever the objects of arrows, cospans and spans are, the fibre
  of an arrow is the pullback of a zero object and the cofibre the pushout to one, so loops and
  suspensions are zero.  The categories of arrows, cospans and spans are such objects, and with them
  every such pullback and pushout is a fibre or cofibre sequence.
* In the 2-category of sets, where all 2-cells are identities, two points are no object of cospans
  of one point.
* `Chaos` has functions as 1-cells and one 2-cell between any two parallel functions, so that
  every lifting is absolute and only the equations between functors are tested.
-/

namespace StableSanity

open CategoryTheory Bicategory Limits ComplementaryLemmas ComplementaryLemmas.CategoryComma

section Chaos

/-- A type, as an object of `Chaos`. -/
structure Chaos where
  /-- The underlying type. -/
  carrier : Type

/-- The functions `X → Y`, the 1-cells of `Chaos`. -/
def ChaosHom (X Y : Chaos) : Type := X.carrier → Y.carrier

/-- Exactly one 2-cell between any two parallel functions. -/
instance (X Y : Chaos) : Category.{0} (ChaosHom X Y) where
  Hom _ _ := PLift True
  id _ := ⟨trivial⟩
  comp _ _ := ⟨trivial⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- 1-cells are functions; exactly one 2-cell between any two parallel functions. -/
instance : Bicategory.{0, 0} Chaos where
  Hom X Y := ChaosHom X Y
  id _ := (id : _ → _)
  comp f g := (g ∘ f : _ → _)
  homCategory X Y := inferInstanceAs (Category (ChaosHom X Y))
  whiskerLeft _ _ _ _ := ⟨trivial⟩
  whiskerRight _ _ := ⟨trivial⟩
  associator _ _ _ := ⟨⟨trivial⟩, ⟨trivial⟩, rfl, rfl⟩
  leftUnitor _ := ⟨⟨trivial⟩, ⟨trivial⟩, rfl, rfl⟩
  rightUnitor _ := ⟨⟨trivial⟩, ⟨trivial⟩, rfl, rfl⟩
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- Evaluating an equation of 1-cells of `Chaos` at a point. -/
theorem chaos_ev {X Y : Chaos} {f g : X ⟶ Y} (h : f = g) (x : X.carrier) :
    (f : X.carrier → Y.carrier) x = (g : X.carrier → Y.carrier) x := congrFun h x

/-- The point `PUnit`. -/
abbrev cOne : Chaos := ⟨PUnit⟩

/-- `Bool`. -/
abbrev cBool : Chaos := ⟨Bool⟩

/-- The arrow object `Bool × Bool`. -/
abbrev cArr : Chaos := ⟨Bool × Bool⟩

/-- The cospan and span object `Bool × Bool × Bool`. -/
abbrev cTri : Chaos := ⟨Bool × Bool × Bool⟩

/-- `PUnit` is 2-terminal in `Chaos`. -/
def cT : TwoTerminal cOne where
  hom _ := fun _ => PUnit.unit
  hom_ext _ := funext fun _ => Subsingleton.elim _ _
  cell_ext _ _ := Subsingleton.elim (α := PLift True) _ _

/-- In `Chaos` every pair of 1-cells is an adjunction. -/
def cAdj {X Y : Chaos} (f : X ⟶ Y) (g : Y ⟶ X) : f ⊣ g :=
  { unit := ⟨trivial⟩, counit := ⟨trivial⟩, left_triangle := rfl, right_triangle := rfl }

/-- `Bool` pointed at `false`. -/
def cZ : ZeroElement cT cBool := ⟨fun _ => false, cAdj _ _, cAdj _ _⟩

/-- `dom = Prod.fst`. -/
def cDom : cArr ⟶ cBool := Prod.fst

/-- `cod = Prod.snd`. -/
def cCod : cArr ⟶ cBool := Prod.snd

/-- The generic 2-cell `κ : dom ⟶ cod`. -/
def cκ : cDom ⟶ cCod := ⟨trivial⟩

/-- `b ↦ (false, b)`, the arrows `∗ → b`. -/
def cPts : cBool ⟶ cArr := fun b => (false, b)

/-- `b ↦ (b, false)`, the arrows `b → ∗`. -/
def cCopts : cBool ⟶ cArr := fun b => (b, false)

/-- Cospan arms `(x, m, y) ↦ (x, m)` and `(x, m, y) ↦ (y, m)`, sharing the codomain `m`. -/
def cl : cTri ⟶ cArr := fun t => (t.1, t.2.1)

/-- The second cospan arm. -/
def cr : cTri ⟶ cArr := fun t => (t.2.2, t.2.1)

/-- Span arms `(x, m, y) ↦ (m, x)` and `(x, m, y) ↦ (m, y)`, sharing the domain `m`. -/
def sl : cTri ⟶ cArr := fun t => (t.2.1, t.1)

/-- The second span arm. -/
def sr : cTri ⟶ cArr := fun t => (t.2.1, t.2.2)

/-- The constant diagram `b ↦ (b, b, b)`. -/
def cδ : cBool ⟶ cTri := fun b => (b, b, b)

/-- The diagrams `b ↦ (false, b, false)`: `∗ → b ← ∗` in cospan arms, `∗ ← b → ∗` in span
arms. -/
def cGlue : cBool ⟶ cTri := fun b => (false, b, false)

/-- The diagrams `b ↦ (b, false, b)`: `b → ∗ ← b` in cospan arms. -/
def cGlueBad : cBool ⟶ cTri := fun b => (b, false, b)

/-- In `Chaos` every right lifting is absolute. -/
theorem chaos_rightLift_isAbsKan {X Y Z : Chaos} {f : X ⟶ Y} {g : Z ⟶ Y} (t : RightLift f g) :
    Nonempty t.IsAbsKan :=
  ⟨fun {_} _ => RightLift.IsKan.mk (fun _ => CostructuredArrow.homMk ⟨trivial⟩ rfl)
    (fun _ _ => CostructuredArrow.hom_ext _ _ rfl)⟩

/-- In `Chaos` every left lifting is absolute. -/
theorem chaos_leftLift_isAbsKan {X Y Z : Chaos} {f : X ⟶ Y} {g : Z ⟶ Y} (t : LeftLift f g) :
    Nonempty t.IsAbsKan :=
  ⟨fun {_} _ => LeftLift.IsKan.mk (fun _ => StructuredArrow.homMk ⟨trivial⟩ rfl)
    (fun _ _ => StructuredArrow.hom_ext _ _ rfl)⟩

/-- In `Chaos` every square with a nonempty corner is a weak comma square. -/
theorem chaos_isWeakCommaSquare {d x y z : Chaos} [hd : Nonempty d.carrier] {p : d ⟶ x} {q : d ⟶ y}
    {f : x ⟶ z} {g : y ⟶ z} (φ : p ≫ f ⟶ q ≫ g) : IsWeakCommaSquare φ where
  lift _ _ _ _ := ⟨fun _ => hd.some, ⟨⟨trivial⟩, ⟨trivial⟩, rfl, rfl⟩,
    ⟨⟨trivial⟩, ⟨trivial⟩, rfl, rfl⟩, rfl⟩
  lift₂ _ _ _ _ _ _ := ⟨⟨trivial⟩, rfl, rfl⟩
  conservative _ _ _ _ _ _ := ⟨⟨trivial⟩, rfl, rfl⟩

/-- `Bool × Bool × Bool` is an object of cospans of `Bool`. -/
theorem chaos_isCospanObject : IsCospanObject cκ cl cr :=
  ⟨chaos_isWeakCommaSquare _, rfl, chaos_isWeakCommaSquare _⟩

/-- `Bool × Bool × Bool` is an object of spans of `Bool`. -/
theorem chaos_isSpanObject : IsSpanObject cκ sl sr :=
  ⟨chaos_isWeakCommaSquare _, rfl, chaos_isWeakCommaSquare _⟩

/-- `b ↦ (b, b, b)` gives the constant cospans. -/
theorem chaos_isConstantPair : IsConstantPair cκ cl cr cδ :=
  ⟨fun b => (b, b), rfl, rfl, rfl, rfl, rfl⟩

/-- `b ↦ (b, b, b)` gives the constant spans. -/
theorem chaos_isConstantPair_span : IsConstantPair cκ sl sr cδ :=
  ⟨fun b => (b, b), rfl, rfl, rfl, rfl, rfl⟩

/-- Non-instance: `Bool` is not 2-terminal: `id` and `const false` are two 1-cells into it.
Catalogue: ht-def-pointed-category. -/
theorem isEmpty_twoTerminal_bool : IsEmpty (TwoTerminal cBool) :=
  ⟨fun T => absurd ((chaos_ev (T.hom_ext (𝟙 cBool)) true).trans
    (chaos_ev (T.hom_ext (fun _ => false : cBool ⟶ cBool)) true).symm) (by decide)⟩

/-- Degenerate case: the terminal ∞-category is pointed, with zero element its unique element.
Catalogue: ht-def-pointed-category. -/
theorem nonempty_zeroElement_one : Nonempty (ZeroElement cT cOne) :=
  ⟨⟨𝟙 cOne, cAdj _ _, cAdj _ _⟩⟩

/-- Characterisation: `⌜ρ⌝ = (b ↦ (∗ → b))` is the family of points of `Bool`.
Catalogue: ht-con-family-of-points-of-a-pointed-category. -/
theorem isFamilyOfPoints_chaos : cZ.IsFamilyOfPoints cκ cPts := ⟨rfl, rfl, rfl⟩

/-- Non-instance: the copoints `b ↦ (b → ∗)` are not a family of points: their domain component
is not constant at `∗`. Catalogue: ht-con-family-of-points-of-a-pointed-category. -/
theorem not_isFamilyOfPoints_copoints : ¬ cZ.IsFamilyOfPoints cκ cCopts := by
  rintro ⟨h₀, -, -⟩
  exact absurd (chaos_ev h₀ true) (by decide)

/-- Characterisation: `⌜ξ⌝ = (b ↦ (b → ∗))` is the family of copoints of `Bool`.
Catalogue: ht-con-family-of-copoints-of-a-pointed-category. -/
theorem isFamilyOfCopoints_chaos : cZ.IsFamilyOfCopoints cκ cCopts := ⟨rfl, rfl, rfl⟩

/-- Non-instance: the points `b ↦ (∗ → b)` are not a family of copoints: their codomain component
is not constant at `∗`. Catalogue: ht-con-family-of-copoints-of-a-pointed-category. -/
theorem not_isFamilyOfCopoints_points : ¬ cZ.IsFamilyOfCopoints cκ cPts := by
  rintro ⟨-, h₁, -⟩
  exact absurd (chaos_ev h₁ true) (by decide)

/-- Characterisation: `b ↦ (∗ → b ← ∗)` is the family of cospans `ρ̌` in cospan arms.
Catalogue: ht-con-family-of-cospans-glued-family-of-points. -/
theorem isFamilyOfCospans_chaos : cZ.IsFamilyOfCospans cκ cl cr cGlue :=
  ⟨chaos_isCospanObject, cPts, isFamilyOfPoints_chaos, rfl, rfl⟩

/-- Non-instance: arms sharing their domain (span arms) carry no family of cospans.
Catalogue: ht-con-family-of-cospans-glued-family-of-points. -/
theorem not_isFamilyOfCospans_spanArms (c : cBool ⟶ cTri) :
    ¬ cZ.IsFamilyOfCospans cκ sl sr c := by
  rintro ⟨h, -⟩
  exact absurd (chaos_ev h.comp_cod (true, false, false)) (by decide)

/-- Characterisation: `b ↦ (∗ ← b → ∗)` is the family of spans `ξ̂` in span arms.
Catalogue: ht-con-family-of-spans-glued-family-of-copoints. -/
theorem isFamilyOfSpans_chaos : cZ.IsFamilyOfSpans cκ sl sr cGlue :=
  ⟨chaos_isSpanObject, cCopts, isFamilyOfCopoints_chaos, rfl, rfl⟩

/-- Non-instance: arms sharing their codomain (cospan arms) carry no family of spans.
Catalogue: ht-con-family-of-spans-glued-family-of-copoints. -/
theorem not_isFamilyOfSpans_cospanArms (c : cBool ⟶ cTri) :
    ¬ cZ.IsFamilyOfSpans cκ cl cr c := by
  rintro ⟨h, -⟩
  exact absurd (chaos_ev h.comp_dom (true, false, false)) (by decide)

/-- Characterisation: a limit of `ρ̌ = (b ↦ (∗ → b ← ∗))` is a loops functor.
Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem isLoopsFunctor_chaos (Ω : cBool ⟶ cBool) :
    cZ.IsLoopsFunctor cκ cl cr cδ (RightLift.mk (f := cδ) (g := cGlue) Ω ⟨trivial⟩) :=
  ⟨isFamilyOfCospans_chaos, chaos_isCospanObject, chaos_isConstantPair, chaos_rightLift_isAbsKan _⟩

/-- Non-instance: a limit of the cospans `b → ∗ ← b` (glued copoints) is not a loops functor.
Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem not_isLoopsFunctor_gluedCopoints (Ω : cBool ⟶ cBool) :
    ¬ cZ.IsLoopsFunctor cκ cl cr cδ (RightLift.mk (f := cδ) (g := cGlueBad) Ω ⟨trivial⟩) := by
  rintro ⟨⟨-, p, ⟨-, h₁, -⟩, hl, -⟩, -⟩
  subst hl
  exact absurd (chaos_ev h₁ true) (by decide)

/-- Non-instance: a lifting through `b ↦ (∗ → b ← ∗)`, which is not the functor of constant
cospans, is not a loops functor. -/
theorem not_isLoopsFunctor_glue (Ω : cBool ⟶ cBool) :
    ¬ cZ.IsLoopsFunctor cκ cl cr cGlue (RightLift.mk (f := cGlue) (g := cGlue) Ω ⟨trivial⟩) := by
  rintro ⟨-, -, ⟨i, h₀, -, -, rfl, -⟩, -⟩
  exact absurd (chaos_ev h₀ true) (by decide)

/-- Characterisation: a colimit of `ξ̂ = (b ↦ (∗ ← b → ∗))` is a suspension functor.
Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem isSuspensionFunctor_chaos (S : cBool ⟶ cBool) :
    cZ.IsSuspensionFunctor cκ sl sr cδ (LeftLift.mk (f := cδ) (g := cGlue) S ⟨trivial⟩) :=
  ⟨isFamilyOfSpans_chaos, chaos_isSpanObject, chaos_isConstantPair_span,
    chaos_leftLift_isAbsKan _⟩

/-- Non-instance: a colimit of the diagrams `b ↦ (b, false, b)` in span arms, the spans
`∗ → b ← ∗` of glued points read backwards, is not a suspension functor.
Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem not_isSuspensionFunctor_gluedPoints (S : cBool ⟶ cBool) :
    ¬ cZ.IsSuspensionFunctor cκ sl sr cδ (LeftLift.mk (f := cδ) (g := cGlueBad) S ⟨trivial⟩) := by
  rintro ⟨⟨-, q, ⟨h₀, -, -⟩, hl, -⟩, -⟩
  subst hl
  exact absurd (chaos_ev h₀ true) (by decide)

/-- The arrow `f : true → false` of `Bool`. -/
def cF : cOne ⟶ cArr := fun _ => (true, false)

/-- Characterisation: the fiber sequence of `f : true → false` is a pullback of the cospan
`∗ → false ← true`, i.e. `(false, false, true)`: the point at the codomain `y = false` of `f`.
Catalogue: ht-def-fiber-sequence-and-cofiber-sequence. -/
theorem isFiberSequence_chaos (φ : cOne ⟶ cBool) :
    cZ.IsFiberSequence cκ cl cr cδ cF
      (RightLift.mk (f := cδ) (g := (fun _ => (false, false, true) : cOne ⟶ cTri)) φ ⟨trivial⟩) :=
  ⟨⟨cPts, isFamilyOfPoints_chaos, rfl⟩, rfl, chaos_isCospanObject, chaos_isConstantPair,
    chaos_rightLift_isAbsKan _⟩

/-- Non-instance: the cospan with `f` in the first arm, `true → false ← ∗`, gives no fiber
sequence: the first arm is the point `⌜ρ_y⌝`, the second is `f`.
Catalogue: ht-def-fiber-sequence-and-cofiber-sequence. -/
theorem not_isFiberSequence_swapped (φ : cOne ⟶ cBool) :
    ¬ cZ.IsFiberSequence cκ cl cr cδ cF
      (RightLift.mk (f := cδ) (g := (fun _ => (true, false, false) : cOne ⟶ cTri)) φ
        ⟨trivial⟩) := by
  rintro ⟨-, h, -⟩
  exact absurd (chaos_ev h PUnit.unit) (by decide)

/-- The arrow `g : false → true` of `Bool`, out of the zero element. -/
def cG : cOne ⟶ cArr := fun _ => (false, true)

/-- Characterisation: the cofiber sequence of `g : false → true` is a pushout of the span
`∗ ← false → true`, i.e. `(false, false, true)`: the copoint at the domain `x = false` of `g`.
Catalogue: ht-def-fiber-sequence-and-cofiber-sequence. -/
theorem isCofiberSequence_chaos (φ : cOne ⟶ cBool) :
    cZ.IsCofiberSequence cκ sl sr cδ cG
      (LeftLift.mk (f := cδ) (g := (fun _ => (false, false, true) : cOne ⟶ cTri)) φ ⟨trivial⟩) :=
  ⟨⟨cCopts, isFamilyOfCopoints_chaos, rfl⟩, rfl, chaos_isSpanObject, chaos_isConstantPair_span,
    chaos_leftLift_isAbsKan _⟩

/-- Non-instance: the span with `g` in the first arm, `true ← false → ∗`, gives no cofiber
sequence: the first arm is the copoint `⌜ξ_x⌝`, the second is `g`.
Catalogue: ht-def-fiber-sequence-and-cofiber-sequence. -/
theorem not_isCofiberSequence_swapped (φ : cOne ⟶ cBool) :
    ¬ cZ.IsCofiberSequence cκ sl sr cδ cG
      (LeftLift.mk (f := cδ) (g := (fun _ => (true, false, false) : cOne ⟶ cTri)) φ ⟨trivial⟩) := by
  rintro ⟨-, h, -⟩
  exact absurd (chaos_ev h PUnit.unit) (by decide)

end Chaos

section Sets

/-- The 2-category of sets, in which all 2-cells are identities. -/
abbrev Dis := LocallyDiscrete Type

/-- The one-point set. -/
abbrev dOne : Dis := ⟨PUnit⟩

/-- The map to the one-point set. -/
def dHom (x : Dis) : x ⟶ dOne := Discrete.mk (TypeCat.ofHom fun _ => PUnit.unit)

/-- There is one. -/
theorem dHom_ext {x : Dis} (f g : x ⟶ dOne) : f = g :=
  Discrete.ext (TypeCat.Hom.ext (by ext))

/-- The one-point set is 2-terminal. -/
def dT : TwoTerminal dOne where
  hom := dHom
  hom_ext f := dHom_ext f _
  cell_ext _ _ := Subsingleton.elim _ _

/-- In the one-point set the point is a zero element. -/
def dZ : ZeroElement dT dOne where
  pt := 𝟙 _
  initial := ⟨eqToHom (dHom_ext _ _), eqToHom (dHom_ext _ _), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  terminal := ⟨eqToHom (dHom_ext _ _), eqToHom (dHom_ext _ _), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- A point of the two-element set. -/
def dBool (b : Bool) : dOne ⟶ (⟨Bool⟩ : Dis) := Discrete.mk (TypeCat.ofHom fun _ => b)

/-- The two points differ. -/
theorem isEmpty_dBool : IsEmpty (dBool true ⟶ dBool false) :=
  ⟨fun θ => Bool.noConfusion (congrArg (fun w : dOne ⟶ (⟨Bool⟩ : Dis) => w.as PUnit.unit)
    (LocallyDiscrete.eq_of_hom θ))⟩

/-- Non-instance: the two-element set is no object of cospans of the one-point set, so it carries no
family of cospans. -/
theorem not_isFamilyOfCospans_bool (c : dOne ⟶ (⟨Bool⟩ : Dis)) :
    ¬ dZ.IsFamilyOfCospans (𝟙 (𝟙 dOne)) (dHom ⟨Bool⟩) (dHom ⟨Bool⟩) c := by
  rintro ⟨h, -⟩
  obtain ⟨θ, -⟩ := h.isWeakCommaSquare.lift₂ dOne (dBool true) (dBool false)
    (eqToHom (dHom_ext _ _)) (eqToHom (dHom_ext _ _)) (Subsingleton.elim _ _)
  exact isEmpty_dBool.false θ

/-- Non-instance: nor is it an object of spans. -/
theorem not_isFamilyOfSpans_bool (c : dOne ⟶ (⟨Bool⟩ : Dis)) :
    ¬ dZ.IsFamilyOfSpans (𝟙 (𝟙 dOne)) (dHom ⟨Bool⟩) (dHom ⟨Bool⟩) c := by
  rintro ⟨h, -⟩
  obtain ⟨θ, -⟩ := h.isWeakCommaSquare.lift₂ dOne (dBool true) (dBool false)
    (eqToHom (dHom_ext _ _)) (eqToHom (dHom_ext _ _)) (Subsingleton.elim _ _)
  exact isEmpty_dBool.false θ

/-- Non-instance: the two-element set is no object of arrows of the one-point set, although it is
then its own object of cospans. -/
theorem not_isFamilyOfCospans_arrows (c : dOne ⟶ (⟨Bool⟩ : Dis)) :
    ¬ dZ.IsFamilyOfCospans (𝟙 (dHom ⟨Bool⟩)) (𝟙 _) (𝟙 _) c := by
  rintro ⟨h, -⟩
  obtain ⟨θ, -⟩ := h.isGenericArrow.lift₂ dOne (dBool true) (dBool false)
    (eqToHom (dHom_ext _ _)) (eqToHom (dHom_ext _ _)) (Subsingleton.elim _ _)
  exact isEmpty_dBool.false θ

end Sets

section General

variable {B : Type*} [Bicategory B] {one a : B} {T : TwoTerminal one} (Z : ZeroElement T a)

/-- Characterisation: the counit `ρ` of initiality is the only 2-cell `! ≫ ∗ ⟶ 𝟙 a`; so the
2-cell clause of a family of points is forced by its boundary.
Catalogue: ht-con-family-of-points-of-a-pointed-category. -/
theorem ZeroElement.counit_unique (θ : T.hom a ≫ Z.pt ⟶ 𝟙 a) : θ = Z.initial.counit :=
  Z.initial.homEquiv₂.injective (T.cell_ext _ _)

/-- Characterisation: the unit `ξ` of terminality is the only 2-cell `𝟙 a ⟶ ! ≫ ∗`; so the 2-cell
clause of a family of copoints is forced by its boundary.
Catalogue: ht-con-family-of-copoints-of-a-pointed-category. -/
theorem ZeroElement.unit_unique (θ : 𝟙 a ⟶ T.hom a ≫ Z.pt) : θ = Z.terminal.unit :=
  Z.terminal.homEquiv₂.symm.injective (T.cell_ext _ _)

/-- Agreement: a 2-terminal object in the strict sense of `TwoTerminal` is 2-terminal in the sense
of `IsTwoTerminal` (`Cosmos.KanExtension`): every hom-category into it is nonempty, with a unique
2-cell between any two 1-cells. Catalogue: ht-def-pointed-category. -/
theorem TwoTerminal.isTwoTerminal (T : TwoTerminal one) : IsTwoTerminal one := fun x =>
  ⟨⟨T.hom x⟩, fun u u' => ⟨⟨⟨eqToHom ((T.hom_ext u).trans (T.hom_ext u').symm)⟩,
    fun _ => T.cell_ext _ _⟩⟩⟩

end General

section CatModel

/-- The terminal category `1 = Codiscrete PUnit`, in `Cat.{0, 1}`. -/
abbrev catOne : Cat.{0, 1} := Cat.of (Codiscrete PUnit.{2})

/-- `1` is 2-terminal in `Cat`. -/
def catT : TwoTerminal catOne where
  hom X := ((Functor.const X).obj (Codiscrete.mk PUnit.unit)).toCatHom
  hom_ext _ := Cat.ext (CategoryTheory.Functor.ext (fun _ => Codiscrete.ext (Subsingleton.elim _ _))
    (fun _ _ _ => Subsingleton.elim (α := Unit) _ _))
  cell_ext _ _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Subsingleton.elim (α := Unit) _ _))

/-- A category `A` with a zero object `z` is pointed in `Cat`, with zero element `z`. -/
noncomputable def catZero (A : Cat.{0, 1}) (z : A) (hz : IsZero z) : ZeroElement catT A where
  pt := ((Functor.const catOne).obj z).toCatHom
  initial :=
    { unit := eqToHom ((catT.hom_ext _).trans (catT.hom_ext _).symm)
      counit := ⟨{ app := fun X => hz.to_ X, naturality := fun _ _ _ => hz.eq_of_src _ _ }⟩
      left_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hz.eq_of_src _ _))
      right_triangle := catT.cell_ext _ _ }
  terminal :=
    { unit := ⟨{ app := fun X => hz.from_ X, naturality := fun _ _ _ => hz.eq_of_tgt _ _ }⟩
      counit := eqToHom ((catT.hom_ext _).trans (catT.hom_ext _).symm)
      left_triangle := catT.cell_ext _ _
      right_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hz.eq_of_tgt _ _)) }

/-- `ℤ`-modules, in `Cat.{0, 1}`. -/
abbrev catMod : Cat.{0, 1} := Cat.of (ModuleCat.{0} ℤ)

/-- `ℤ`-modules pointed at the zero module. -/
noncomputable def modZ : ZeroElement catT catMod :=
  catZero catMod (ModuleCat.of ℤ PUnit) (ModuleCat.isZero_of_subsingleton _)

/-- The zero morphisms of `ℤ`-modules, on the object `catMod` of `Cat`. -/
instance : HasZeroMorphisms catMod := inferInstanceAs (HasZeroMorphisms (ModuleCat.{0} ℤ))

/-- The `ℤ`-module `ℤ`, as an object of `catMod`. -/
abbrev zZ : catMod := ModuleCat.of ℤ ℤ

/-- Agreement: in `Cat`, every component of the canonical zero map between functors into
`ℤ`-modules is Mathlib's zero morphism. Catalogue: ht-def-zero-morphism-2. -/
theorem zeroMap_app_eq_zero {X : Cat.{0, 1}} (f g : X ⟶ catMod) (x : X) :
    (modZ.zeroMap f g).toNatTrans.app x = 0 := by
  have key : ∀ {M N : ModuleCat.{0} ℤ} (ψ : M ⟶ ModuleCat.of ℤ PUnit)
      (φ : ModuleCat.of ℤ PUnit ⟶ N), ψ ≫ φ = 0 := fun ψ φ => by
    rw [(ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_zero_of_src φ,
      Limits.comp_zero]
  simp only [ZeroElement.zeroMap, Cat.Hom₂.comp_app]
  rw [← Category.assoc]
  exact key _ _

/-- Non-instance: the zero endomorphism of `𝟙` on `ℤ`-modules is not the identity 2-cell: its
component at `ℤ` is `0 ≠ 𝟙`. Catalogue: ht-def-zero-morphism-2. -/
theorem zeroMap_id_ne_id : modZ.zeroMap (𝟙 catMod) (𝟙 catMod) ≠ 𝟙 _ := by
  intro h
  have h1 := zeroMap_app_eq_zero (𝟙 catMod) (𝟙 catMod) zZ
  rw [h, Cat.Hom₂.id_app] at h1
  change (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ _) = 0 at h1
  have h2 := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => φ.hom (1 : ℤ)) h1
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply,
    one_ne_zero] at h2

/-- The poset `0 < 1`, on a type in `Type 1` with small hom-sets. -/
structure Two : Type 1 where
  /-- The element of `Fin 2`. -/
  val : Fin 2

/-- `Two` is the poset `0 < 1` as a category. -/
instance : Category.{0} Two where
  Hom a b := PLift (a.val ≤ b.val)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The poset `0 < 1`, in `Cat.{0, 1}`. -/
abbrev catFin2 : Cat.{0, 1} := Cat.of Two

/-- Non-instance: the poset `0 < 1` has an initial element but is not pointed: a zero element
`z` would satisfy `1 ≤ z ≤ 0`. Catalogue: ht-def-pointed-category. -/
theorem isEmpty_zeroElement_fin2 : IsEmpty (ZeroElement catT catFin2) := by
  refine ⟨fun Z => ?_⟩
  have h := (Z.terminal.unit.toNatTrans.app (⟨1⟩ : Two) ≫
    Z.initial.counit.toNatTrans.app (⟨0⟩ : Two)).down
  exact absurd (h : (1 : Fin 2) ≤ 0) (by decide)

end CatModel

section AnyObjects

variable {A : Cat.{0, 1}} {z : A} {arr e : Cat.{0, 1}} {dom cod : arr ⟶ A} {κ : dom ⟶ cod}
  {l r : e ⟶ arr} {δ : A ⟶ e}

/-- The object of the terminal category. -/
abbrev catPt : catOne := Codiscrete.mk PUnit.unit

/-- The identity arrow of `y`, an element `1 ⟶ A^𝟚`. -/
abbrev idArrow (A : Cat.{0, 1}) (y : A) : catOne ⟶ catArr A :=
  ((Functor.const catOne).obj (Arrow.mk (𝟙 y))).toCatHom

/-- An object is zero if its endomorphisms agree. -/
theorem isZero_of_eq (hz : IsZero z) {x : A} (h : ∀ s s' : x ⟶ x, s = s') : IsZero x :=
  hz.of_iso ⟨hz.from_ x, hz.to_ x, h _ _, hz.eq_of_src _ _⟩

/-- The family of points consists of arrows out of zero objects. -/
theorem isZero_dom {hz : IsZero z} {X : Cat.{0, 1}} {c : X ⟶ e} {u : X ⟶ A} {p : A ⟶ arr}
    (hp : (catZero A z hz).IsFamilyOfPoints κ p) (h : c ≫ l = u ≫ p) (x : X) :
    IsZero (dom.toFunctor.obj (l.toFunctor.obj (c.toFunctor.obj x))) := by
  obtain ⟨h₀, -, -⟩ := hp
  refine hz.of_iso (eqToIso ((congrArg (fun F : X ⟶ arr => dom.toFunctor.obj (F.toFunctor.obj x))
    h).trans (congrArg (fun F : A ⟶ A => F.toFunctor.obj (u.toFunctor.obj x)) h₀)))

/-- The family of copoints consists of arrows to zero objects. -/
theorem isZero_cod {hz : IsZero z} {X : Cat.{0, 1}} {c : X ⟶ e} {u : X ⟶ A} {q : A ⟶ arr}
    (hq : (catZero A z hz).IsFamilyOfCopoints κ q) (h : c ≫ l = u ≫ q) (x : X) :
    IsZero (cod.toFunctor.obj (l.toFunctor.obj (c.toFunctor.obj x))) := by
  obtain ⟨-, h₁, -⟩ := hq
  refine hz.of_iso (eqToIso ((congrArg (fun F : X ⟶ arr => cod.toFunctor.obj (F.toFunctor.obj x))
    h).trans (congrArg (fun F : A ⟶ A => F.toFunctor.obj (u.toFunctor.obj x)) h₁)))

/-- **Loops in a category are zero**, whatever its objects of arrows and cospans are. -/
theorem isZero_of_isLoopsFunctor {hz : IsZero z} {c : A ⟶ e} {t : RightLift δ c}
    (h : (catZero A z hz).IsLoopsFunctor κ l r δ t) (x : A) : IsZero (t.lift.toFunctor.obj x) := by
  obtain ⟨⟨hc, p, hp, hl, hr⟩, ht⟩ := h
  exact isZero_of_eq hz fun s s' => ((isPullbackOfDiagram_iff t hc ht.2.1).1 ht x).hom_ext
    ((isZero_dom hp (u := 𝟙 A) hl x).eq_of_tgt _ _) ((isZero_dom hp (u := 𝟙 A) hr x).eq_of_tgt _ _)

/-- **Suspensions in a category are zero**, whatever its objects of arrows and spans are. -/
theorem isZero_of_isSuspensionFunctor {hz : IsZero z} {c : A ⟶ e} {t : LeftLift δ c}
    (h : (catZero A z hz).IsSuspensionFunctor κ l r δ t) (x : A) :
    IsZero (t.lift.toFunctor.obj x) := by
  obtain ⟨⟨hc, q, hq, hl, hr⟩, ht⟩ := h
  exact isZero_of_eq hz fun s s' => ((isPushoutOfDiagram_iff t hc ht.2.1).1 ht x).hom_ext
    ((isZero_cod hq (u := 𝟙 A) hl x).eq_of_src _ _) ((isZero_cod hq (u := 𝟙 A) hr x).eq_of_src _ _)

/-- **Fibres in a category are pullbacks** of a zero object, whatever its objects of arrows and
cospans are. -/
theorem exists_isPullback_of_isFiberSequence {hz : IsZero z} {f : catOne ⟶ arr} {c : catOne ⟶ e}
    {t : RightLift δ c} (h : (catZero A z hz).IsFiberSequence κ l r δ f t) :
    ∃ i : t.lift.toFunctor.obj catPt ⟶ dom.toFunctor.obj (f.toFunctor.obj catPt),
      IsPullback (hz.from_ _) i (hz.to_ _) (κ.toNatTrans.app (f.toFunctor.obj catPt)) := by
  obtain ⟨⟨p, hp, hl⟩, hr, hc, hδ, ht⟩ := h
  have H := (isPullbackOfDiagram_iff t hc hδ).1 ⟨hc, hδ, ht⟩ catPt
  have h₁ := isZero_dom hp (u := f ≫ cod) hl catPt
  let E : r.toFunctor.obj (c.toFunctor.obj catPt) ≅ f.toFunctor.obj catPt :=
    (Cat.Hom.toNatIso (eqToIso hr)).app catPt
  let D : cod.toFunctor.obj (r.toFunctor.obj (c.toFunctor.obj catPt)) ≅
      cod.toFunctor.obj (l.toFunctor.obj (c.toFunctor.obj catPt)) :=
    (Cat.Hom.toNatIso (eqToIso hc.comp_cod.symm)).app (c.toFunctor.obj catPt)
  refine ⟨_, H.of_iso (Iso.refl _) (h₁.iso hz) (dom.toFunctor.mapIso E)
    (D.symm ≪≫ cod.toFunctor.mapIso E) (hz.eq_of_tgt _ _) (Category.id_comp _).symm
    (h₁.eq_of_src _ _) ?_⟩
  change (κ.toNatTrans.app (r.toFunctor.obj (c.toFunctor.obj catPt)) ≫ D.hom) ≫ D.inv ≫
    cod.toFunctor.map E.hom = dom.toFunctor.map E.hom ≫ _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact (κ.toNatTrans.naturality E.hom).symm

/-- **Cofibres in a category are pushouts** to a zero object, whatever its objects of arrows and
spans are. -/
theorem exists_isPushout_of_isCofiberSequence {hz : IsZero z} {f : catOne ⟶ arr} {c : catOne ⟶ e}
    {t : LeftLift δ c} (h : (catZero A z hz).IsCofiberSequence κ l r δ f t) :
    ∃ i : cod.toFunctor.obj (f.toFunctor.obj catPt) ⟶ t.lift.toFunctor.obj catPt,
      IsPushout (hz.from_ _) (κ.toNatTrans.app (f.toFunctor.obj catPt)) (hz.to_ _) i := by
  obtain ⟨⟨q, hq, hl⟩, hr, hc, hδ, ht⟩ := h
  have H := (isPushoutOfDiagram_iff t hc hδ).1 ⟨hc, hδ, ht⟩ catPt
  have h₁ := isZero_cod hq (u := f ≫ dom) hl catPt
  let E : r.toFunctor.obj (c.toFunctor.obj catPt) ≅ f.toFunctor.obj catPt :=
    (Cat.Hom.toNatIso (eqToIso hr)).app catPt
  let D : dom.toFunctor.obj (l.toFunctor.obj (c.toFunctor.obj catPt)) ≅
      dom.toFunctor.obj (r.toFunctor.obj (c.toFunctor.obj catPt)) :=
    (Cat.Hom.toNatIso (eqToIso hc.comp_dom)).app (c.toFunctor.obj catPt)
  refine ⟨(cod.toFunctor.mapIso E).inv ≫ sndColeg t hδ catPt, H.of_iso
    (D ≪≫ dom.toFunctor.mapIso E) (h₁.iso hz) (cod.toFunctor.mapIso E) (Iso.refl _)
    (hz.eq_of_tgt _ _) ?_ (h₁.eq_of_src _ _) ?_⟩
  · change (D.hom ≫ κ.toNatTrans.app (r.toFunctor.obj (c.toFunctor.obj catPt))) ≫
      cod.toFunctor.map E.hom = (D.hom ≫ dom.toFunctor.map E.hom) ≫ _
    rw [Category.assoc, Category.assoc]
    exact congrArg (D.hom ≫ ·) (κ.toNatTrans.naturality E.hom).symm
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm

/-- A functor with zero values is constant at the zero object. -/
theorem nonempty_iso_pt (hz : IsZero z) {F : catOne ⟶ A}
    (h : IsZero (F.toFunctor.obj catPt)) : Nonempty (F ≅ (catZero A z hz).pt) :=
  ⟨{ hom := ⟨{ app := fun _ => hz.from_ _, naturality := fun _ _ _ => hz.eq_of_tgt _ _ }⟩
     inv := ⟨{ app := fun _ => hz.to_ _, naturality := fun _ _ _ => hz.eq_of_src _ _ }⟩
     hom_inv_id := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => h.eq_of_src _ _))
     inv_hom_id := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hz.eq_of_src _ _)) }⟩

/-- The fibre and the cofibre of an invertible arrow are isomorphic to the zero element. -/
theorem fib_cofib_iso (hz : IsZero z) {f : catOne ⟶ arr}
    (hf : IsIso (κ.toNatTrans.app (f.toFunctor.obj catPt))) :
    (∀ {c : catOne ⟶ e} (t : RightLift δ c), (catZero A z hz).IsFiberSequence κ l r δ f t →
      Nonempty (t.lift ≅ (catZero A z hz).pt)) ∧
    ∀ {c : catOne ⟶ e} (t : LeftLift δ c), (catZero A z hz).IsCofiberSequence κ l r δ f t →
      Nonempty (t.lift ≅ (catZero A z hz).pt) := by
  refine ⟨fun t h => ?_, fun t h => ?_⟩
  · obtain ⟨i, H⟩ := exists_isPullback_of_isFiberSequence h
    have := H.isIso_fst_of_isIso
    exact nonempty_iso_pt hz (hz.of_iso (asIso (hz.from_ _)))
  · obtain ⟨i, H⟩ := exists_isPushout_of_isCofiberSequence h
    have := H.isIso_inl_of_isIso
    exact nonempty_iso_pt hz (hz.of_iso (asIso (hz.to_ _)).symm)

/-- The fibre of an arrow to a zero object is its source. -/
theorem nonempty_fib_iso_dom {hz : IsZero z} {f : catOne ⟶ arr}
    (hf : IsZero (cod.toFunctor.obj (f.toFunctor.obj catPt))) {c : catOne ⟶ e} {t : RightLift δ c}
    (h : (catZero A z hz).IsFiberSequence κ l r δ f t) :
    Nonempty (t.lift.toFunctor.obj catPt ≅ dom.toFunctor.obj (f.toFunctor.obj catPt)) := by
  obtain ⟨i, H⟩ := exists_isPullback_of_isFiberSequence h
  have : IsIso (hz.to_ (cod.toFunctor.obj (f.toFunctor.obj catPt))) :=
    ⟨hz.from_ _, hz.eq_of_src _ _, hf.eq_of_src _ _⟩
  have := H.isIso_snd_of_isIso
  exact ⟨asIso i⟩

/-- The cofibre of an arrow from a zero object is its target. -/
theorem nonempty_cod_iso_cofib {hz : IsZero z} {f : catOne ⟶ arr}
    (hf : IsZero (dom.toFunctor.obj (f.toFunctor.obj catPt))) {c : catOne ⟶ e} {t : LeftLift δ c}
    (h : (catZero A z hz).IsCofiberSequence κ l r δ f t) :
    Nonempty (cod.toFunctor.obj (f.toFunctor.obj catPt) ≅ t.lift.toFunctor.obj catPt) := by
  obtain ⟨i, H⟩ := exists_isPushout_of_isCofiberSequence h
  have : IsIso (hz.from_ (dom.toFunctor.obj (f.toFunctor.obj catPt))) :=
    ⟨hz.to_ _, hf.eq_of_src _ _, hz.eq_of_src _ _⟩
  have := H.isIso_inr_of_isIso
  exact ⟨asIso i⟩

end AnyObjects

section Existence

variable {A : Cat.{0, 1}} {z : A} (hz : IsZero z)

/-- The family of points of a category with a zero object. -/
noncomputable abbrev catPts : A ⟶ catArr A :=
  Functor.toCatHom
    { obj x := Arrow.mk (hz.to_ x)
      map g := Arrow.homMk (𝟙 z) g (hz.eq_of_src _ _)
      map_id _ := rfl
      map_comp _ _ := Arrow.hom_ext _ _ (Category.comp_id _).symm rfl }

/-- It is one. -/
theorem isFamilyOfPoints_catPts : (catZero A z hz).IsFamilyOfPoints (catκ A) (catPts hz) :=
  ⟨rfl, rfl, Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hz.eq_of_src _ _))⟩

/-- **Pullbacks give fibre sequences**, with the categories of arrows and cospans. -/
theorem exists_isFiberSequence {P x y : A} {m : x ⟶ y} {i : P ⟶ x}
    (h : IsPullback (hz.from_ P) i (hz.to_ y) m) :
    ∃ (c : catOne ⟶ catCsp A) (t : RightLift (catδ A) c),
      t.lift = ((Functor.const catOne).obj P).toCatHom ∧
      (catZero A z hz).IsFiberSequence (catκ A) (catL A) (catR A) (catδ A)
        ((Functor.const catOne).obj (Arrow.mk m)).toCatHom t := by
  let c : catOne ⟶ catCsp A := ((Functor.const catOne).obj (cospan (hz.to_ y) m)).toCatHom
  let t : RightLift (catδ A) c := .mk ((Functor.const catOne).obj P).toCatHom
    ⟨{ app _ := cospanHomMk (i ≫ m) (hz.from_ P) i ((Category.id_comp _).trans h.w.symm)
         (Category.id_comp _)
       naturality _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm }⟩
  refine ⟨c, t, rfl, ⟨catPts hz, isFamilyOfPoints_catPts hz, rfl⟩, rfl, ?_⟩
  refine (isPullbackOfDiagram_iff t (isCospanObject_cat A) (isConstantPair_cat A)).2 fun _ => ?_
  exact (by simpa using h : IsPullback (𝟙 P ≫ hz.from_ P) (𝟙 P ≫ i) (hz.to_ y) (m ≫ 𝟙 y))

/-- The family of copoints of a category with a zero object. -/
noncomputable abbrev catCopts : A ⟶ catArr A :=
  Functor.toCatHom
    { obj x := Arrow.mk (hz.from_ x)
      map g := Arrow.homMk g (𝟙 z) (hz.eq_of_tgt _ _)
      map_id _ := rfl
      map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.comp_id _).symm }

/-- It is one. -/
theorem isFamilyOfCopoints_catCopts : (catZero A z hz).IsFamilyOfCopoints (catκ A) (catCopts hz) :=
  ⟨rfl, rfl, Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hz.eq_of_tgt _ _))⟩

/-- **Pushouts give cofibre sequences**, with the categories of arrows and spans. -/
theorem exists_isCofiberSequence {P x y : A} {m : x ⟶ y} {i : y ⟶ P}
    (h : IsPushout (hz.from_ x) m (hz.to_ P) i) :
    ∃ (c : catOne ⟶ catSpn A) (t : LeftLift (catSδ A) c),
      t.lift = ((Functor.const catOne).obj P).toCatHom ∧
      (catZero A z hz).IsCofiberSequence (catκ A) (catSL A) (catSR A) (catSδ A)
        ((Functor.const catOne).obj (Arrow.mk m)).toCatHom t := by
  let c : catOne ⟶ catSpn A := ((Functor.const catOne).obj (span (hz.from_ x) m)).toCatHom
  let t : LeftLift (catSδ A) c := .mk ((Functor.const catOne).obj P).toCatHom
    ⟨{ app _ := spanHomMk (m ≫ i) (hz.to_ P) i (h.w.trans (Category.comp_id _).symm)
         (Category.comp_id _).symm
       naturality _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm }⟩
  refine ⟨c, t, rfl, ⟨catCopts hz, isFamilyOfCopoints_catCopts hz, rfl⟩, rfl, ?_⟩
  refine (isPushoutOfDiagram_iff t (isSpanObject_cat A) (isConstantPair_cat_span A)).2 fun _ => ?_
  exact (by simpa using h : IsPushout (hz.from_ x) (𝟙 x ≫ m) (hz.to_ P ≫ 𝟙 P) (i ≫ 𝟙 P))

/-- **A category with a zero object has loops**, constant at the zero object. -/
theorem exists_isLoopsFunctor : ∃ (c : A ⟶ catCsp A) (t : RightLift (catδ A) c),
    (catZero A z hz).IsLoopsFunctor (catκ A) (catL A) (catR A) (catδ A) t := by
  let c : A ⟶ catCsp A := Functor.toCatHom
    { obj x := cospan (hz.to_ x) (hz.to_ x)
      map g := cospanHomMk g (𝟙 z) (𝟙 z) (hz.eq_of_src _ _) (hz.eq_of_src _ _)
      map_id _ := NatTrans.ext (funext (by rintro (_ | _ | _) <;> rfl))
      map_comp _ _ := NatTrans.ext (funext (by
        rintro (_ | _ | _)
        exacts [rfl, hz.eq_of_src _ _, hz.eq_of_src _ _])) }
  let t : RightLift (catδ A) c := .mk ((Functor.const A).obj z).toCatHom
    ⟨{ app x := cospanHomMk (hz.to_ x) (𝟙 z) (𝟙 z) (hz.eq_of_src _ _) (hz.eq_of_src _ _)
       naturality _ _ _ := NatTrans.ext (funext fun _ => hz.eq_of_src _ _) }⟩
  refine ⟨c, t, ⟨isCospanObject_cat A, catPts hz, isFamilyOfPoints_catPts hz, rfl, rfl⟩, ?_⟩
  refine (isPullbackOfDiagram_iff t (isCospanObject_cat A) (isConstantPair_cat A)).2 fun x => ?_
  have : Mono (hz.to_ x) := ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
  have : IsPullback (𝟙 z) (𝟙 z) (hz.to_ x) (hz.to_ x) := .of_horiz_isIso_mono ⟨rfl⟩
  exact (by simpa using this :
    IsPullback (𝟙 z ≫ 𝟙 z) (𝟙 z ≫ 𝟙 z) (hz.to_ x) (hz.to_ x ≫ 𝟙 x))

/-- **A category with a zero object has suspensions**, constant at the zero object. -/
theorem exists_isSuspensionFunctor : ∃ (c : A ⟶ catSpn A) (t : LeftLift (catSδ A) c),
    (catZero A z hz).IsSuspensionFunctor (catκ A) (catSL A) (catSR A) (catSδ A) t := by
  let c : A ⟶ catSpn A := Functor.toCatHom
    { obj x := span (hz.from_ x) (hz.from_ x)
      map g := spanHomMk g (𝟙 z) (𝟙 z) (hz.eq_of_tgt _ _) (hz.eq_of_tgt _ _)
      map_id _ := NatTrans.ext (funext (by rintro (_ | _ | _) <;> rfl))
      map_comp _ _ := NatTrans.ext (funext (by
        rintro (_ | _ | _)
        exacts [rfl, hz.eq_of_src _ _, hz.eq_of_src _ _])) }
  let t : LeftLift (catSδ A) c := .mk ((Functor.const A).obj z).toCatHom
    ⟨{ app x := spanHomMk (hz.from_ x) (𝟙 z) (𝟙 z) (hz.eq_of_tgt _ _) (hz.eq_of_tgt _ _)
       naturality _ _ _ := NatTrans.ext (funext fun _ => hz.eq_of_tgt _ _) }⟩
  refine ⟨c, t, ⟨isSpanObject_cat A, catCopts hz, isFamilyOfCopoints_catCopts hz, rfl, rfl⟩, ?_⟩
  refine (isPushoutOfDiagram_iff t (isSpanObject_cat A) (isConstantPair_cat_span A)).2 fun x => ?_
  have : Epi (hz.from_ x) := ⟨fun _ _ _ => hz.eq_of_src _ _⟩
  have : IsPushout (hz.from_ x) (hz.from_ x) (𝟙 z) (𝟙 z) := .of_horiz_isIso_epi ⟨rfl⟩
  exact (by simpa using this :
    IsPushout (hz.from_ x) (𝟙 x ≫ hz.from_ x) (𝟙 z ≫ 𝟙 z) (𝟙 z ≫ 𝟙 z))

end Existence

section Modules

variable {arr e : Cat.{0, 1}} {dom cod : arr ⟶ catMod} {κ : dom ⟶ cod} {l r : e ⟶ arr}
  {δ : catMod ⟶ e}

/-- The `ℤ`-module `ℤ` is not a zero object. -/
theorem not_isZero_zZ : ¬ IsZero zZ := by
  intro h
  have h2 := congrArg (fun φ : zZ ⟶ zZ => φ.hom (1 : ℤ)) (h.eq_of_src (𝟙 zZ) 0)
  exact one_ne_zero (h2 : (1 : ℤ) = 0)

/-- The fibre and the cofibre of an identity arrow are isomorphic to the zero element.
Catalogue: ht-def-fiber-sequence-and-cofiber-sequence. -/
theorem fib_cofib_id_iso (A : Cat.{0, 1}) (z : A) (hz : IsZero z) :
    (∀ (y : A) (c : catOne ⟶ catCsp A) (t : RightLift (catδ A) c),
      (catZero A z hz).IsFiberSequence (catκ A) (catL A) (catR A) (catδ A) (idArrow A y) t →
        Nonempty (t.lift ≅ (catZero A z hz).pt)) ∧
    (∀ (x : A) (c : catOne ⟶ catSpn A) (t : LeftLift (catSδ A) c),
      (catZero A z hz).IsCofiberSequence (catκ A) (catSL A) (catSR A) (catSδ A) (idArrow A x) t →
        Nonempty (t.lift ≅ (catZero A z hz).pt)) :=
  ⟨fun y _ t => (fib_cofib_iso hz (inferInstanceAs (IsIso (𝟙 y)))).1 t,
    fun x _ t => (fib_cofib_iso hz (inferInstanceAs (IsIso (𝟙 x)))).2 t⟩

/-- Non-instance: on `ℤ`-modules, a cone whose apex is constant at `ℤ` is no fibre sequence of an
invertible arrow.  Catalogue: ht-def-fiber-sequence-and-cofiber-sequence. -/
theorem not_isFiberSequence_const {f : catOne ⟶ arr}
    (hf : IsIso (κ.toNatTrans.app (f.toFunctor.obj catPt))) {c : catOne ⟶ e} {t : RightLift δ c}
    (ht : t.lift = ((Functor.const catOne).obj zZ).toCatHom) :
    ¬ modZ.IsFiberSequence κ l r δ f t := by
  intro h
  obtain ⟨i⟩ := (fib_cofib_iso (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)) hf).1 t h
  have hL := (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).of_iso
    ((Cat.Hom.toNatIso i).app catPt)
  rw [ht] at hL
  exact not_isZero_zZ hL

/-- Non-instance: on `ℤ`-modules, a cocone whose apex is constant at `ℤ` is no cofibre sequence of
an invertible arrow.  Catalogue: ht-def-fiber-sequence-and-cofiber-sequence. -/
theorem not_isCofiberSequence_const {f : catOne ⟶ arr}
    (hf : IsIso (κ.toNatTrans.app (f.toFunctor.obj catPt))) {c : catOne ⟶ e} {t : LeftLift δ c}
    (ht : t.lift = ((Functor.const catOne).obj zZ).toCatHom) :
    ¬ modZ.IsCofiberSequence κ l r δ f t := by
  intro h
  obtain ⟨i⟩ := (fib_cofib_iso (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)) hf).2 t h
  have hL := (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).of_iso
    ((Cat.Hom.toNatIso i).app catPt)
  rw [ht] at hL
  exact not_isZero_zZ hL

/-- Characterisation: on `ℤ`-modules the identity of a loops functor is its zero map.
Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem id_eq_zeroMap_of_isLoopsFunctor {c : catMod ⟶ e} {t : RightLift δ c}
    (h : modZ.IsLoopsFunctor κ l r δ t) : 𝟙 t.lift = modZ.zeroMap t.lift t.lift :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun x => (isZero_of_isLoopsFunctor h x).eq_of_src _ _))

/-- Characterisation: on `ℤ`-modules the identity of a suspension functor is its zero map.
Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem id_eq_zeroMap_of_isSuspensionFunctor {c : catMod ⟶ e} {t : LeftLift δ c}
    (h : modZ.IsSuspensionFunctor κ l r δ t) : 𝟙 t.lift = modZ.zeroMap t.lift t.lift :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun x => (isZero_of_isSuspensionFunctor h x).eq_of_src _ _))

/-- Non-instance: the identity is no loops functor of `ℤ`-modules, whatever the objects of arrows
and cospans are.  Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem not_isLoopsFunctor_id {c : catMod ⟶ e} {t : RightLift δ c} (ht : t.lift = 𝟙 catMod) :
    ¬ modZ.IsLoopsFunctor κ l r δ t := by
  intro h
  have := isZero_of_isLoopsFunctor h zZ
  rw [ht] at this
  exact not_isZero_zZ this

/-- Non-instance: the identity is no suspension functor of `ℤ`-modules, whatever the objects of
arrows and spans are.  Catalogue: ht-def-loop-space-and-suspension-functors. -/
theorem not_isSuspensionFunctor_id {c : catMod ⟶ e} {t : LeftLift δ c} (ht : t.lift = 𝟙 catMod) :
    ¬ modZ.IsSuspensionFunctor κ l r δ t := by
  intro h
  have := isZero_of_isSuspensionFunctor h zZ
  rw [ht] at this
  exact not_isZero_zZ this

end Modules

end StableSanity
