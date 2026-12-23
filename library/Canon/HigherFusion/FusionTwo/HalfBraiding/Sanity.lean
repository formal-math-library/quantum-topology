/-
Tests of half-braidings and of the cells from which the Drinfeld centre is built, in four
models: the discrete delooping of a monoid with an abelian group of 2-cells, the connected model
of integers, the graded line over the field with two elements, whose 2-cells need not be invertible,
and a cartesian category as a locally discrete bicategory. The laws of these cells are also tested
for module endofunctors of any linear module 2-category.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.AssociatorCell
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.BraidingCell
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.TensorMonoidality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.AssociatorMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCocycle
import Canon.Models.GradedLineF2Bicat
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace HigherFusion.HalfBraidingSanity

universe u w

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

open DiscDeloop TensorAssociator

section Disc

variable {G : Type u} [AddCommMonoid G] {A : Type w} [AddCommGroup A]

/-- In a commutative monoid of objects, every object passes every other one. -/
def pass (a : DiscDeloop G A) : BraidFamily (tensorAssociator G A) a := fun _ =>
  ⟨DiscDeloop.ext (add_comm _ _)⟩

/-- Monoidality cells with the values `r`. -/
def cellsOf (r : G → G → A) (a : DiscDeloop G A) :
    ∀ x y, MonoidalityCell (tensorAssociator G A) (pass a) x y :=
  fun x y => isoOf (r x.pt y.pt)

/-- Squares of the value `c`. -/
def squaresOf (c : A) (a : DiscDeloop G A) : FamilySquares (tensorAssociator G A) (pass a) :=
  fun _ => isoOf c

/-- The tensor of two 2-cells has the sum of their values. -/
theorem val_map₂ {p q : DiscDeloop G A × DiscDeloop G A} {g g' : p ⟶ q} (θ : g ⟶ g') :
    val A ((tensorAssociator G A).tensor.map₂ θ) = val A θ.1 + val A θ.2 := rfl

/-- Tensoring a composite with an object on the right costs nothing. -/
theorem val_rightComp {p q r : DiscDeloop G A} (g : p ⟶ q) (g' : q ⟶ r) (x : DiscDeloop G A) :
    val A (rightComp g g' x : (tensorAssociator G A).tensorHom (g ≫ g') (𝟙 x) ≅ _).hom = 0 := by
  show (0 + 0 : A) + 0 = 0
  simp

/-- Tensoring a composite with an object on the left costs nothing. -/
theorem val_leftComp (x : DiscDeloop G A) {p q r : DiscDeloop G A} (g : p ⟶ q) (g' : q ⟶ r) :
    val A (leftComp x g g' : (tensorAssociator G A).tensorHom (𝟙 x) (g ≫ g') ≅ _).hom = 0 := by
  show (0 + 0 : A) + 0 = 0
  simp

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
-- the pasting has many cells to evaluate
/-- The monoidality cell of a tensor product adds the two monoidality cells and corrects by the
alternating sum of the six pentagonators that shuffle `a, b` past `x, y`. -/
theorem val_tensorMonoidality (f : G → G → G → G → A) (r s : G → G → A)
    (a b x y : DiscDeloop G A) :
    val A (tensorMonoidality (pentagonator A f) (cellsOf r a) (cellsOf s b) x y).hom =
      r x.pt y.pt + s x.pt y.pt -
        (f a.pt b.pt x.pt y.pt - f a.pt x.pt b.pt y.pt + f a.pt x.pt y.pt b.pt +
          f x.pt a.pt b.pt y.pt - f x.pt a.pt y.pt b.pt + f x.pt y.pt a.pt b.pt) := by
  simp [tensorMonoidality, interchangePast, gatherRight, gatherLeft, middleAssociators,
    pentagonLeftIso, pentagonRightIso, val_rightComp, val_leftComp, cellsOf, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  abel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- The cell of the associator at `x` is the alternating sum of the four pentagonators that
shuffle `a, b, c` past `x`. -/
theorem val_associatorCell (f : G → G → G → G → A) (a b c x : DiscDeloop G A) :
    val A (associatorCell (pentagonator A f) (pass a) (pass b) (pass c) x).hom =
      f a.pt b.pt c.pt x.pt - f a.pt b.pt x.pt c.pt + f a.pt x.pt b.pt c.pt -
        f x.pt a.pt b.pt c.pt := by
  simp [associatorCell, pentagonLeftIso, pentagonRightIso, val_rightComp, val_leftComp,
    bicategoricalIsoComp, BicategoricalCoherence.iso]
  abel

/-- The cell of the braiding at `x` compares the monoidality of the first half-braiding at
`(x, c)` and at `(c, x)` and subtracts its square at the second half-braiding. -/
theorem val_braidingCell (r : G → G → A) (t : A) (a c x : DiscDeloop G A) :
    val A (braidingCell (squaresOf t a) (cellsOf r a) (pass c) x).hom =
      r x.pt c.pt - r c.pt x.pt - t := by
  simp [braidingCell, cellsOf, squaresOf, bicategoricalIsoComp, BicategoricalCoherence.iso]
  abel

/-- The cell of the braiding has that value whatever the second family, as there is one
1-morphism between two objects. -/
theorem val_braidingCell_apply (r : G → G → A) (t : A) {a c : DiscDeloop G A}
    (l : BraidFamily (tensorAssociator G A) c) (x : DiscDeloop G A) :
    val A (braidingCell (squaresOf t a) (cellsOf r a) l x).hom =
      r x.pt c.pt - r c.pt x.pt - t := by
  obtain rfl : l = pass c := funext fun _ => rfl
  exact val_braidingCell r t a c x

/-- The two sides of the cocycle law differ by the coboundary of the monoidality cells and the
alternating sum of the four pentagonators that shuffle `a` past `x, y, z`. -/
theorem val_cocycleA_sub_cocycleB (f : G → G → G → G → A) (r : G → G → A)
    (a x y z : DiscDeloop G A) :
    val A (cocycleA (pentagonator A f) (squaresOf 0 a) (cellsOf r a) x y z) -
        val A (cocycleB (pentagonator A f) (cellsOf r a) x y z) =
      r x.pt (y.pt + z.pt) + r y.pt z.pt - r (x.pt + y.pt) z.pt - r x.pt y.pt -
        (f x.pt y.pt z.pt a.pt - f a.pt x.pt y.pt z.pt + f x.pt a.pt y.pt z.pt -
          f x.pt y.pt a.pt z.pt) := by
  simp [cocycleA, cocycleB, cellsOf, squaresOf, bicategoricalComp, BicategoricalCoherence.iso]
  abel

end Disc

section Twisted

variable {G : Type u} [AddCommMonoid G] {A : Type w} [AddCommGroup A]

/-- The composite half-braiding is a half-braiding again: with a pentagonator that satisfies the
associahedron axiom, its monoidality cells satisfy the cocycle law when those of the factors
do. -/
theorem tensorMonoidality_cocycle (f : G → G → G → G → A)
    (hf : (pentagonator A f).Associahedron) (r s : G → G → A) (a b : DiscDeloop G A)
    (hr : ∀ x y z, cocycleA (pentagonator A f) (squaresOf 0 a) (cellsOf r a) x y z =
      cocycleB (pentagonator A f) (cellsOf r a) x y z)
    (hs : ∀ x y z, cocycleA (pentagonator A f) (squaresOf 0 b) (cellsOf s b) x y z =
      cocycleB (pentagonator A f) (cellsOf s b) x y z) (x y z : DiscDeloop G A) :
    let ab := (tensorAssociator G A).tensorObj a b
    let R : ∀ p q, MonoidalityCell (tensorAssociator G A) (pass ab) p q :=
      tensorMonoidality (pentagonator A f) (cellsOf r a) (cellsOf s b)
    cocycleA (pentagonator A f) (tensorFamilySquares (squaresOf 0 a) (squaresOf 0 b))
        (h := tensorFamily (pass a) (pass b)) R x y z =
      cocycleB (pentagonator A f) R x y z := by
  intro ab R
  have hn : (tensorFamilySquares (squaresOf 0 a) (squaresOf 0 b) :
      FamilySquares (tensorAssociator G A) (pass ab)) = @squaresOf G _ A _ 0 ab := by
    funext p q g
    obtain ⟨rfl⟩ := g
    refine Iso.ext (val_injective ?_)
    simp [tensorFamilySquares, squaresOf]
  obtain ⟨t, ht⟩ : ∃ t : G → G → A, R = cellsOf t ab :=
    ⟨fun p q => val A (R ⟨p⟩ ⟨q⟩).hom, by funext p q; exact Iso.ext rfl⟩
  have e : ∀ p q, t p q = r p q + s p q -
        (f a.pt b.pt p q - f a.pt p b.pt q + f a.pt p q b.pt +
          f p a.pt b.pt q - f p a.pt q b.pt + f p q a.pt b.pt) := fun p q => by
    refine Eq.trans ?_ (val_tensorMonoidality f r s a b ⟨p⟩ ⟨q⟩)
    exact (congrArg (fun T => val A (T ⟨p⟩ ⟨q⟩).hom) ht).symm
  have h := (associahedron_iff f).1 hf
  have hr' := (val_cocycleA_sub_cocycleB f r a x y z).symm.trans (by rw [hr, sub_self])
  have hs' := (val_cocycleA_sub_cocycleB f s b x y z).symm.trans (by rw [hs, sub_self])
  erw [hn, ht]
  refine val_injective (sub_eq_zero.1 ((val_cocycleA_sub_cocycleB f t ab x y z).trans ?_))
  have h₁ := h a.pt b.pt x.pt y.pt z.pt
  have h₂ := h a.pt x.pt b.pt y.pt z.pt
  have h₃ := h a.pt x.pt y.pt b.pt z.pt
  have h₄ := h a.pt x.pt y.pt z.pt b.pt
  have h₅ := h x.pt a.pt b.pt y.pt z.pt
  have h₆ := h x.pt a.pt y.pt b.pt z.pt
  have h₇ := h x.pt a.pt y.pt z.pt b.pt
  have h₈ := h x.pt y.pt a.pt b.pt z.pt
  have h₉ := h x.pt y.pt a.pt z.pt b.pt
  have h₀ := h x.pt y.pt z.pt a.pt b.pt
  simp only [e, show ab.pt = a.pt + b.pt from rfl, add_comm b.pt x.pt, add_comm b.pt y.pt,
    add_comm b.pt z.pt, add_comm a.pt x.pt, add_comm a.pt y.pt, add_comm a.pt z.pt]
    at hr' hs' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ ⊢
  linear_combination (norm := abel) hr' + hs' - h₁ + h₂ - h₃ + h₄ - h₅ + h₆ - h₇ - h₈ + h₉ - h₀

/-- The braiding is monoidal: the cells of `h_c` carry the composite monoidality of `h ⊗ l` to
that of `l ⊗ h`. -/
theorem braidingCell_monoidal (f : G → G → G → G → A) (r s : G → G → A) (a c : DiscDeloop G A)
    (hr : ∀ x y z, cocycleA (pentagonator A f) (squaresOf 0 a) (cellsOf r a) x y z =
      cocycleB (pentagonator A f) (cellsOf r a) x y z) :
    CellMonoidal (tensorMonoidality (pentagonator A f) (cellsOf r a) (cellsOf s c))
      (tensorMonoidality (pentagonator A f) (cellsOf s c) (cellsOf r a))
      (braidingCell (squaresOf 0 a) (cellsOf r a) (pass c)) := by
  intro x y
  have hr' : ∀ p q o : G, _ = (0 : A) := fun p q o =>
    (val_cocycleA_sub_cocycleB f r a ⟨p⟩ ⟨q⟩ ⟨o⟩).symm.trans (by rw [hr, sub_self])
  have h₁ := hr' x.pt y.pt c.pt
  have h₂ := hr' x.pt c.pt y.pt
  have h₃ := hr' c.pt x.pt y.pt
  apply val_injective
  simp [cellAtTensor, val_tensorMonoidality, val_braidingCell]
  simp only [add_comm c.pt x.pt, add_comm c.pt y.pt] at h₁ h₂ h₃ ⊢
  linear_combination (norm := abel) h₁ - h₂ + h₃

/-- The value of the composite monoidality for any families: there is one 1-morphism between
two objects. -/
theorem val_tensorMonoidality_apply (f : G → G → G → G → A) {a b : DiscDeloop G A}
    {h : BraidFamily (tensorAssociator G A) a} {k : BraidFamily (tensorAssociator G A) b}
    (R : ∀ p q, MonoidalityCell (tensorAssociator G A) h p q)
    (S : ∀ p q, MonoidalityCell (tensorAssociator G A) k p q) (x y : DiscDeloop G A) :
    val A (tensorMonoidality (pentagonator A f) R S x y).hom =
      val A (R x y).hom + val A (S x y).hom -
        (f a.pt b.pt x.pt y.pt - f a.pt x.pt b.pt y.pt + f a.pt x.pt y.pt b.pt +
          f x.pt a.pt b.pt y.pt - f x.pt a.pt y.pt b.pt + f x.pt y.pt a.pt b.pt) := by
  obtain rfl : h = pass a := funext fun _ => rfl
  obtain rfl : k = pass b := funext fun _ => rfl
  have hR : R = cellsOf (fun p q => val A (R ⟨p⟩ ⟨q⟩).hom) a := by funext p q; exact Iso.ext rfl
  have hS : S = cellsOf (fun p q => val A (S ⟨p⟩ ⟨q⟩).hom) b := by funext p q; exact Iso.ext rfl
  rw [hR, hS]
  exact val_tensorMonoidality f _ _ a b x y

/-- The associator is monoidal: its cells carry the monoidality of `(h ⊗ k) ⊗ l` to that of
`h ⊗ (k ⊗ l)`. -/
theorem associatorCell_monoidal (f : G → G → G → G → A)
    (hf : (pentagonator A f).Associahedron) (r s t : G → G → A) (a b c : DiscDeloop G A) :
    let π := pentagonator A f
    CellMonoidal
      (tensorMonoidality π (tensorMonoidality π (cellsOf r a) (cellsOf s b)) (cellsOf t c))
      (tensorMonoidality π (cellsOf r a) (tensorMonoidality π (cellsOf s b) (cellsOf t c)))
      (associatorCell π (pass a) (pass b) (pass c)) := by
  intro π x y
  have h := (associahedron_iff f).1 hf
  have h₁ := h a.pt b.pt c.pt x.pt y.pt
  have h₂ := h a.pt b.pt x.pt c.pt y.pt
  have h₃ := h a.pt b.pt x.pt y.pt c.pt
  have h₄ := h a.pt x.pt b.pt c.pt y.pt
  have h₅ := h a.pt x.pt b.pt y.pt c.pt
  have h₆ := h a.pt x.pt y.pt b.pt c.pt
  have h₇ := h x.pt a.pt b.pt c.pt y.pt
  have h₈ := h x.pt a.pt b.pt y.pt c.pt
  have h₉ := h x.pt a.pt y.pt b.pt c.pt
  have h₀ := h x.pt y.pt a.pt b.pt c.pt
  apply val_injective
  simp [π, cellsOf, cellAtTensor, val_tensorMonoidality_apply, val_associatorCell]
  simp only [add_comm b.pt x.pt, add_comm b.pt y.pt, add_comm a.pt x.pt,
    add_comm a.pt y.pt, add_comm c.pt x.pt, add_comm c.pt y.pt]
    at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ ⊢
  linear_combination (norm := abel) -h₁ + h₂ - h₃ - h₄ + h₅ - h₆ + h₇ - h₈ + h₉ - h₀

/-- Pasting cells over composites adds values. -/
theorem val_compCell {a b c : DiscDeloop G A} {h : BraidFamily (tensorAssociator G A) a}
    {h' : BraidFamily (tensorAssociator G A) b} {h'' : BraidFamily (tensorAssociator G A) c}
    {f : a ⟶ b} {g : b ⟶ c} (γ : CellOver _ h h' f) (δ : CellOver _ h' h'' g)
    (x : DiscDeloop G A) :
    val A (compCell γ δ x).hom = val A (γ x).hom + val A (δ x).hom := by
  simp [compCell, val_rightComp, val_leftComp, add_comm]

/-- The cells over a tensor product of 1-cells add values. -/
theorem val_tensorCell {a b a' b' : DiscDeloop G A} {h : BraidFamily (tensorAssociator G A) a}
    {k : BraidFamily (tensorAssociator G A) b} {h' : BraidFamily (tensorAssociator G A) a'}
    {k' : BraidFamily (tensorAssociator G A) b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (γ : CellOver _ h h' f) (δ : CellOver _ k k' g) (x : DiscDeloop G A) :
    val A (tensorCell γ δ x).hom = val A (γ x).hom + val A (δ x).hom := by
  simp [tensorCell, add_comm]

set_option maxRecDepth 20000 in
/-- The first hexagon of the centre: the monoidality cell of `h` at `(c, d)` is a 2-morphism of the
centre from the braiding at `c ⊗ d`, between two associators, to the braidings at `c` and at `d`,
with an associator between them. -/
theorem monoidality_compatible_hexagon (f : G → G → G → G → A) (r : G → G → A)
    (a c d : DiscDeloop G A)
    (hr : ∀ x y z, cocycleA (pentagonator A f) (squaresOf 0 a) (cellsOf r a) x y z =
      cocycleB (pentagonator A f) (cellsOf r a) x y z) :
    CellCompatible
      (compCell (associatorCell (pentagonator A f) (pass a) (pass c) (pass d))
        (compCell (braidingCell (squaresOf 0 a) (cellsOf r a) (tensorFamily (pass c) (pass d)))
          (associatorCell (pentagonator A f) (pass c) (pass d) (pass a))))
      (compCell (tensorCell (braidingCell (squaresOf 0 a) (cellsOf r a) (pass c))
          (idCell (pass d)))
        (compCell (associatorCell (pentagonator A f) (pass c) (pass a) (pass d))
          (tensorCell (idCell (pass c))
            (braidingCell (squaresOf 0 a) (cellsOf r a) (pass d)))))
      (cellsOf r a c d).hom := by
  intro x
  have hr' : ∀ p q o : G, _ = (0 : A) := fun p q o =>
    (val_cocycleA_sub_cocycleB f r a ⟨p⟩ ⟨q⟩ ⟨o⟩).symm.trans (by rw [hr, sub_self])
  have h₁ := hr' x.pt c.pt d.pt
  have h₂ := hr' c.pt x.pt d.pt
  have h₃ := hr' c.pt d.pt x.pt
  apply val_injective
  simp [rightMap₂, leftMap₂, val_map₂, val_compCell, val_tensorCell, idCell, val_associatorCell,
    val_braidingCell_apply, cellsOf]
  simp only [add_comm c.pt x.pt, add_comm d.pt x.pt] at h₁ h₂ h₃ ⊢
  linear_combination (norm := abel) -h₁ + h₂ - h₃

set_option maxRecDepth 20000 in
/-- The second hexagon of the centre: the braiding of `a ⊗ b` at `c`, built from the composite
monoidality, is pasted from the braidings of `b` and of `a` at `c` and the cells of three
associators. -/
theorem braidingCell_second_hexagon (f : G → G → G → G → A) (r s : G → G → A)
    (a b c x : DiscDeloop G A) :
    val A (braidingCell (tensorFamilySquares (squaresOf 0 a) (squaresOf 0 b))
          (tensorMonoidality (pentagonator A f) (cellsOf r a) (cellsOf s b)) (pass c) x).hom +
        val A (associatorCell (pentagonator A f) (pass a) (pass c) (pass b) x).hom =
      val A (compCell (associatorCell (pentagonator A f) (pass a) (pass b) (pass c))
          (tensorCell (idCell (pass a))
            (braidingCell (squaresOf 0 b) (cellsOf s b) (pass c))) x).hom +
        val A (compCell (tensorCell (braidingCell (squaresOf 0 a) (cellsOf r a) (pass c))
            (idCell (pass b)))
          (associatorCell (pentagonator A f) (pass c) (pass a) (pass b)) x).hom := by
  simp [braidingCell, tensorFamilySquares, bicategoricalIsoComp, BicategoricalCoherence.iso,
    squaresOf, val_compCell, val_tensorCell, idCell, val_associatorCell, val_tensorMonoidality,
    cellsOf]
  abel

end Twisted

section Strict

variable {G : Type u} [AddCommMonoid G] {A : Type w} [AddCommGroup A]

/-- The pseudonatural family of the passes, with zero squares. -/
def braidOf (a : DiscDeloop G A) :
    tensorLeftBy (tensorAssociator G A) a ⟶ tensorRightBy (tensorAssociator G A) a :=
  transOfEq (fun _ => DiscDeloop.ext (add_comm _ _)) (fun _ => add_comm (0 : A) _)
    (fun _ => rfl) fun _ _ => rfl

/-- The squares of the passes are zero. -/
theorem val_braidOf {a x x' : DiscDeloop G A} (g : x ⟶ x') :
    val A (squaresOf 0 a g).hom = 0 := rfl

/-- The identity constraints of tensoring with an object are zero. -/
theorem val_tensorBy_mapId (a x : DiscDeloop G A) :
    val A ((tensorLeftBy (tensorAssociator G A) a).mapId x).hom = 0 ∧
      val A ((tensorRightBy (tensorAssociator G A) a).mapId x).hom = 0 := by
  constructor <;> (show (0 + 0 : A) + 0 = 0; simp)

/-- A monoidality cell of any value is natural along identities. -/
theorem monoidalityLaw (c : A) {a x y : DiscDeloop G A} (g : x ⟶ x) (g' : y ⟶ y) :
    let S := tensorAssociator G A
    let R : MonoidalityCell S (pass a) x y := isoOf c
    S.tensorHom (S.tensorHom (𝟙 a) g) g' ◁ R.hom ≫
        (pasteNat (S.tensorNat (squaresOf 0 a g) (idNat g'))
          (pasteNat (S.assocNat g (𝟙 a) g')
            (S.tensorNat (idNat g) (squaresOf 0 a g')))).hom =
      (pasteNat (S.assocNat (𝟙 a) g g')
          (pasteNat (squaresOf 0 a (S.tensorHom g g')) (S.assocNat g g' (𝟙 a)))).hom ≫
        R.hom ▷ S.tensorHom g (S.tensorHom g' (𝟙 a)) := by
  intro S R
  apply val_injective
  simp [S, R, squaresOf]

/-- A 2-cocycle is the monoidality of a half-braiding of every object. -/
def halfBraidingOf (r : G → G → A)
    (hr : ∀ x y z, r x (y + z) + r y z = r (x + y) z + r x y) (a : DiscDeloop G A) :
    TwoHalfBraiding (strictMonoidal G A) a where
  braid := braidOf a
  isEquivalence x := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := (braidOf a).app x) (g := ⟨DiscDeloop.ext (add_comm _ _)⟩) (isoOf 0) (isoOf 0), rfl⟩
  monoidality x y := isoOf (r x.pt y.pt)
  monoidality_naturality g g' := by
    obtain ⟨rfl⟩ := g
    obtain ⟨rfl⟩ := g'
    exact monoidalityLaw (r _ _) _ _
  cocycle x y z := by
    apply val_injective
    have e := val_cocycleA_sub_cocycleB (fun _ _ _ _ => 0) r a x y z
    simp only [sub_zero, add_zero, sub_self] at e
    refine eq_of_sub_eq_zero (e.trans ?_)
    rw [hr]
    abel

/-- The squares of a half-braiding of the strict model are zero. -/
theorem val_squares {a : DiscDeloop G A} (h : TwoHalfBraiding (strictMonoidal G A) a)
    {x x' : DiscDeloop G A} (g : x ⟶ x') : val A (h.squares g).hom = 0 := by
  obtain ⟨rfl⟩ := g
  have e : val A (h.squares (𝟙 x)).hom +
      val A ((tensorRightBy (tensorAssociator G A) a).mapId x).hom =
      val A ((tensorLeftBy (tensorAssociator G A) a).mapId x).hom + (0 + 0) :=
    congrArg (val A) (h.braid.naturality_id x)
  rw [(val_tensorBy_mapId a x).1, (val_tensorBy_mapId a x).2] at e
  simp only [add_zero] at e
  exact e

/-- The monoidality cells of a half-braiding form a 2-cocycle. -/
theorem monoidality_isCocycle {a : DiscDeloop G A} (h : TwoHalfBraiding (strictMonoidal G A) a)
    (x y z : DiscDeloop G A) :
    val A (h.monoidality x (tensorObj (tensorAssociator G A) y z)).hom +
        val A (h.monoidality y z).hom =
      val A (h.monoidality (tensorObj (tensorAssociator G A) x y) z).hom +
        val A (h.monoidality x y).hom := by
  let r : G → G → A := fun p q => val A (h.monoidality ⟨p⟩ ⟨q⟩).hom
  have hn : (fun g => h.braid.naturality g : FamilySquares (tensorAssociator G A) (pass a)) =
      @squaresOf G _ A _ 0 a := by
    funext p q g
    exact Iso.ext (val_injective (val_squares h g))
  have hR : (h.monoidality : ∀ p q, MonoidalityCell (tensorAssociator G A) (pass a) p q) =
      cellsOf r a := by
    funext p q
    exact Iso.ext rfl
  have e : cocycleA (pentagonator A fun _ _ _ _ => 0) (squaresOf 0 a) (cellsOf r a) x y z =
      cocycleB (pentagonator A fun _ _ _ _ => 0) (cellsOf r a) x y z := by
    rw [← hn, ← hR]
    exact h.cocycle x y z
  have e' := val_cocycleA_sub_cocycleB (fun _ _ _ _ => 0) r a x y z
  rw [e, sub_self] at e'
  simp only [sub_zero, add_zero, sub_self] at e'
  show r x.pt (y.pt + z.pt) + r y.pt z.pt = r (x.pt + y.pt) z.pt + r x.pt y.pt
  rw [← sub_eq_zero, e']
  abel

/-- A function is the monoidality of a half-braiding exactly when it is a 2-cocycle. -/
theorem exists_halfBraiding_iff (r : G → G → A) (a : DiscDeloop G A) :
    (∃ h : TwoHalfBraiding (strictMonoidal G A) a,
      ∀ x y, val A (h.monoidality x y).hom = r x.pt y.pt) ↔
      ∀ x y z, r x (y + z) + r y z = r (x + y) z + r x y := by
  refine ⟨?_, fun hr => ⟨halfBraidingOf r hr a, fun _ _ => rfl⟩⟩
  rintro ⟨h, hh⟩ x y z
  simpa [hh] using monoidality_isCocycle h ⟨x⟩ ⟨y⟩ ⟨z⟩

/-- Not every function is the monoidality of a half-braiding. -/
theorem not_exists_halfBraiding_square :
    ¬ ∃ h : TwoHalfBraiding (strictMonoidal ℤ ℤ) ⟨0⟩,
      ∀ x y, val ℤ (h.monoidality x y).hom = x.pt * x.pt * y.pt := fun hh => by
  have := (exists_halfBraiding_iff (fun x y : ℤ => x * x * y) ⟨0⟩).1 hh 1 1 1
  simp at this

/-- A bilinear form is the monoidality of a half-braiding. -/
theorem exists_halfBraiding_mul :
    ∃ h : TwoHalfBraiding (strictMonoidal ℤ ℤ) ⟨0⟩,
      ∀ x y, val ℤ (h.monoidality x y).hom = x.pt * y.pt :=
  (exists_halfBraiding_iff (fun x y : ℤ => x * y) ⟨0⟩).2 fun x y z => by ring

/-- Cells over the identity with the values `γ`. -/
def cochain (γ : G → A) (a : DiscDeloop G A) :
    CellOver (tensorAssociator G A) (pass a) (pass a) (𝟙 a) := fun x => isoOf (γ x.pt)

/-- Naturality of cells compares the squares of the two families. -/
theorem cellNatural_iff (c c' : A) (γ : G → A) (a : DiscDeloop G A) :
    CellNatural (squaresOf c a) (squaresOf c' a) (cochain γ a) ↔ ∀ _ : G, c = c' := by
  constructor
  · intro h x
    have e := congrArg (val A) (h (𝟙 (⟨x⟩ : DiscDeloop G A)))
    simp [squaresOf, cochain] at e
    rw [add_comm] at e
    exact add_right_cancel e
  · intro h x x' g
    obtain ⟨rfl⟩ := g
    apply val_injective
    simp [squaresOf, cochain, h x.pt, add_comm]

/-- Monoidality of cells says that their coboundary is the difference of the monoidality cells
of the two families. -/
theorem cellMonoidal_iff (r s : G → G → A) (γ : G → A) (a : DiscDeloop G A) :
    CellMonoidal (cellsOf r a) (cellsOf s a) (cochain γ a) ↔
      ∀ x y, s x y + (γ x + γ y) = γ (x + y) + r x y := by
  constructor
  · intro h x y
    have e := congrArg (val A) (h ⟨x⟩ ⟨y⟩)
    simp [cellsOf, cochain, cellAtTensor] at e
    exact e
  · intro h x y
    apply val_injective
    simpa [cellsOf, cochain, cellAtTensor] using h x.pt y.pt

/-- A 2-cell is compatible with two families of cells exactly when they have the same values. -/
theorem cellCompatible_iff (γ δ : G → A) (a : DiscDeloop G A) (η : (𝟙 a : a ⟶ a) ⟶ 𝟙 a) :
    CellCompatible (cochain γ a) (cochain δ a) η ↔ ∀ x, γ x = δ x := by
  constructor
  · intro h x
    have e := congrArg (val A) (h ⟨x⟩)
    simp [rightMap₂, leftMap₂, cochain, val_map₂] at e
    rw [add_comm] at e
    exact (add_right_cancel e).symm
  · intro h x
    apply val_injective
    simp [rightMap₂, leftMap₂, cochain, val_map₂, h x.pt, add_comm]

variable {r s : G → G → A} {hr : ∀ x y z, r x (y + z) + r y z = r (x + y) z + r x y}
  {hs : ∀ x y z, s x (y + z) + s y z = s (x + y) z + s x y} {a : DiscDeloop G A}

/-- A cochain whose coboundary compares two cocycles is a 1-morphism of the centre. -/
def homOf (γ : G → A) (hγ : ∀ x y, s x y + (γ x + γ y) = γ (x + y) + r x y) :
    TwoHalfBraiding.Hom (halfBraidingOf r hr a) (halfBraidingOf s hs a) where
  hom := 𝟙 a
  cell := cochain γ a
  natural := (cellNatural_iff 0 0 γ a).2 fun _ => rfl
  monoidal := (cellMonoidal_iff r s γ a).2 hγ

/-- Two half-braidings of an object are connected by a 1-morphism of the centre exactly when
their cocycles differ by a coboundary. -/
theorem nonempty_hom_iff :
    Nonempty (TwoHalfBraiding.Hom (halfBraidingOf r hr a) (halfBraidingOf s hs a)) ↔
      ∃ γ : G → A, ∀ x y, s x y + (γ x + γ y) = γ (x + y) + r x y := by
  refine ⟨?_, fun ⟨γ, hγ⟩ => ⟨homOf γ hγ⟩⟩
  rintro ⟨⟨hom, γ, -, hm⟩⟩
  refine ⟨fun x => val A (γ ⟨x⟩).hom, (cellMonoidal_iff r s _ a).1 ?_⟩
  have e : cochain (fun x => val A (γ ⟨x⟩).hom) a = (γ : CellOver (tensorAssociator G A) (pass a)
      (pass a) (𝟙 a)) := funext fun x => Iso.ext rfl
  rw [e]
  exact hm

/-- Between two 1-morphisms with the same cells every element of `A` is a 2-morphism of the
centre, and between two with different cells none is. -/
theorem nonempty_hom₂_iff (γ δ : G → A)
    (hγ : ∀ x y, s x y + (γ x + γ y) = γ (x + y) + r x y)
    (hδ : ∀ x y, s x y + (δ x + δ y) = δ (x + y) + r x y) :
    (Nonempty ((homOf γ hγ : TwoHalfBraiding.Hom (halfBraidingOf r hr a)
      (halfBraidingOf s hs a)) ⟶ homOf δ hδ) ↔ ∀ x, γ x = δ x) :=
  ⟨fun ⟨η, hη⟩ => (cellCompatible_iff γ δ a η).1 hη,
    fun h => ⟨cell 0, (cellCompatible_iff γ δ a _).2 h⟩⟩

/-- A 2-cell between different cells is no 2-cell of the centre. -/
theorem not_cellCompatible_int :
    ¬ CellCompatible (cochain (A := ℤ) (fun _ => (0 : ℤ)) (⟨0⟩ : DiscDeloop ℤ ℤ))
      (cochain (fun x => x) ⟨0⟩) (𝟙 _) := fun h =>
  absurd ((cellCompatible_iff _ _ _ _).1 h 1) (by decide)

/-- The cocycle `x₁ y₂` is not symmetric, so it is no coboundary and there is no 1-morphism of
the centre from the trivial half-braiding to the one it gives. -/
theorem isEmpty_hom_upper :
    IsEmpty (TwoHalfBraiding.Hom
      (halfBraidingOf (G := ℤ × ℤ) (A := ℤ) (fun _ _ => 0) (fun _ _ _ => rfl) ⟨0⟩)
      (halfBraidingOf (fun x y => upperPairing x y)
        (fun x y z => by simp [map_add, add_comm, add_left_comm]) ⟨0⟩)) :=
  ⟨fun f => by
    obtain ⟨γ, hγ⟩ := nonempty_hom_iff.1 ⟨f⟩
    have h₁ := hγ (1, 0) (0, 1)
    have h₂ := hγ (0, 1) (1, 0)
    simp [upperPairing] at h₁ h₂
    omega⟩

/-- Every element of `A` is an endomorphism of each 1-morphism of the centre. -/
theorem exists_endomorphism (γ : G → A) (hγ : ∀ x y, s x y + (γ x + γ y) = γ (x + y) + r x y)
    (c : A) : ∃ η : (homOf γ hγ : TwoHalfBraiding.Hom (halfBraidingOf r hr a)
      (halfBraidingOf s hs a)) ⟶ homOf γ hγ, val A η.1 = c :=
  ⟨⟨cell c, (cellCompatible_iff γ γ a _).2 fun _ => rfl⟩, rfl⟩

end Strict

section Connected

open ConnectedIntegerModel

/-- The monoidality of a half-braiding is a modification: in the connected model of integers no
half-braiding with zero squares has the monoidality `x y`, although this is a 2-cocycle. -/
theorem not_exists_halfBraiding_connected :
    ¬ ∃ h : TwoHalfBraiding kM ⟨0⟩,
      (∀ {x x' : KObj} (g : x ⟶ x'), ConnectedIntegerModel.val (h.squares g).hom = 0) ∧
        ∀ x y, ConnectedIntegerModel.val (h.monoidality x y).hom = x.n * y.n := by
  rintro ⟨h, hn, hR⟩
  let g : (⟨0⟩ : KObj) ⟶ ⟨1⟩ := oneCell _ _ 0
  let g' : (⟨1⟩ : KObj) ⟶ ⟨1⟩ := oneCell _ _ 0
  have e : ConnectedIntegerModel.val (h.monoidality ⟨1⟩ ⟨1⟩).hom +
      ConnectedIntegerModel.val (pasteNat (kS.tensorNat (h.squares g) (idNat g'))
        (pasteNat (kS.assocNat g (𝟙 (⟨0⟩ : KObj)) g')
          (kS.tensorNat (idNat g) (h.squares g')))).hom =
      ConnectedIntegerModel.val (pasteNat (kS.assocNat (𝟙 (⟨0⟩ : KObj)) g g')
          (pasteNat (h.squares (kS.tensorHom g g'))
            (kS.assocNat g g' (𝟙 (⟨0⟩ : KObj))))).hom +
        ConnectedIntegerModel.val (h.monoidality ⟨0⟩ ⟨1⟩).hom :=
    congrArg ConnectedIntegerModel.val (h.monoidality_naturality g g')
  rw [hR, hR,
    val_pasteNat_zero (val_tensorNat_zero (hn g) (val_idNat _))
      (val_pasteNat_zero (val_assocNat _ _ _) (val_tensorNat_zero (val_idNat _) (hn g'))),
    val_pasteNat_zero (val_assocNat _ _ _)
      (val_pasteNat_zero (hn _) (val_assocNat _ _ _))] at e
  simp at e

/-- In the connected model the cells `x` over the identity are monoidal, with zero monoidality of
both families, and are not natural along the 1-morphisms between different objects. -/
theorem cellMonoidal_not_cellNatural_connected :
    let h : BraidFamily kS ⟨0⟩ := fun _ => oneCell _ _ 0
    let γ : CellOver kS h h (𝟙 (⟨0⟩ : KObj)) := fun x => isoOfInt rfl x.n
    let n : FamilySquares kS h := fun {x x'} g =>
      isoOfInt (show (0 + deg g) + 0 = 0 + (deg g + 0) by simp) 0
    CellMonoidal (fun _ _ => isoOfInt rfl 0) (fun _ _ => isoOfInt rfl 0) γ ∧
      ¬ CellNatural n n γ := by
  intro h γ n
  refine ⟨fun x y => hom₂_ext ?_, fun hn =>
    absurd (congrArg ConnectedIntegerModel.val (hn (oneCell ⟨0⟩ ⟨1⟩ 0))) (by decide +kernel)⟩
  have hP : ∀ {a b c a' b' c' : KObj} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
      {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
      (n₂ : v ≫ x₂' ≅ x₂ ≫ w), ConnectedIntegerModel.val (pasteNat n₁ n₂).hom =
        ConnectedIntegerModel.val n₁.hom + ConnectedIntegerModel.val n₂.hom := fun n₁ n₂ => by
    show (0 : ℤ) + (ConnectedIntegerModel.val n₁.hom + (0 + (ConnectedIntegerModel.val n₂.hom + 0)))
      = _
    omega
  have hT : ∀ {a b a' b' c d c' d' : KObj} {u : a ⟶ a'} {u' : b ⟶ b'} {p : a ⟶ b} {p' : a' ⟶ b'}
      {v : c ⟶ c'} {v' : d ⟶ d'} {q : c ⟶ d} {q' : c' ⟶ d'} (σ : u ≫ p' ≅ p ≫ u')
      (τ : v ≫ q' ≅ q ≫ v'), ConnectedIntegerModel.val (kS.tensorNat σ τ).hom =
        ConnectedIntegerModel.val σ.hom + ConnectedIntegerModel.val τ.hom := fun σ τ => by
    show (0 : ℤ) + ((ConnectedIntegerModel.val σ.hom + ConnectedIntegerModel.val τ.hom) + 0) = _
    omega
  have hA : ∀ {a b c a' b' c' : KObj} (u : a ⟶ a') (v : b ⟶ b') (w : c ⟶ c'),
      ConnectedIntegerModel.val (kS.assocNat u v w).hom = 0 := fun _ _ _ => val_assocNat _ _ _
  simp only [val_comp, val_whiskerLeft, val_whiskerRight, hP, hT, hA, val_idNat,
    cellAtTensor, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, γ]
  show (0 : ℤ) + (x.n + 0 + (0 + (0 + y.n))) = 0 + ((0 + 0) + ((x.n + y.n) + (0 + 0)) + 0) + 0
  omega

set_option maxHeartbeats 2000000 in
-- the cocycle law compares two long pastings of zero cells
/-- The half-braiding of the object `0` of the connected model with all cells zero. -/
def zeroBraiding : TwoHalfBraiding kM ⟨0⟩ where
  braid := kTrans _ _ (fun g => by show (0 : ℤ) + deg g = deg g + 0; simp)
    (fun η => by show (0 : ℤ) + ConnectedIntegerModel.val η = ConnectedIntegerModel.val η + 0; simp)
    (fun _ => rfl) (fun _ _ => rfl)
  isEquivalence x := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := oneCell _ _ 0) (g := oneCell _ _ 0) (isoOfInt rfl 0) (isoOfInt rfl 0), rfl⟩
  monoidality _ _ := isoOfInt rfl 0
  monoidality_naturality _ _ := rfl
  cocycle _ _ _ := rfl

/-- Naturality is a law of the 1-morphisms of the centre: no endomorphism of the zero
half-braiding has the cells `x`, which are monoidal. -/
theorem not_exists_hom_connected : ¬ ∃ F : TwoHalfBraiding.Hom zeroBraiding zeroBraiding,
    ∀ x, ConnectedIntegerModel.val (F.cell x).hom = x.n := by
  rintro ⟨F, hF⟩
  have e : ConnectedIntegerModel.val (F.cell ⟨1⟩).hom + (0 + (0 + (0 + (0 + 0)))) =
      (0 + (0 + (0 + (0 + 0)))) + ConnectedIntegerModel.val (F.cell ⟨0⟩).hom :=
    congrArg ConnectedIntegerModel.val (F.natural (oneCell ⟨0⟩ ⟨1⟩ 0))
  rw [hF, hF] at e
  simp at e

/-- Vertical composition in the hom-categories adds values. -/
theorem k_comp {a b : KObj} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    ConnectedIntegerModel.val
        (@CategoryStruct.comp _ (Bicategory.homCategory a b).toCategoryStruct _ _ _ x y) =
      ConnectedIntegerModel.val x + ConnectedIntegerModel.val y := rfl

/-- Identity 2-cells have value zero. -/
theorem k_id {a b : KObj} (f : a ⟶ b) :
    ConnectedIntegerModel.val
      (@CategoryStruct.id _ (Bicategory.homCategory a b).toCategoryStruct f) = 0 := rfl

/-- Tensoring a composite on the left costs nothing. -/
theorem k_leftComp (x : KObj) {p q r : KObj} (g : p ⟶ q) (g' : q ⟶ r) :
    ConnectedIntegerModel.val (leftComp (S := kS) x g g').hom = 0 := rfl

/-- Tensoring a composite on the right costs nothing. -/
theorem k_rightComp {p q r : KObj} (g : p ⟶ q) (g' : q ⟶ r) (x : KObj) :
    ConnectedIntegerModel.val (rightComp (S := kS) g g' x).hom = 0 := rfl

/-- The inverse associator has zero squares. -/
theorem k_assocInvNat {X Y Z X' Y' Z' : KObj} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ConnectedIntegerModel.val (kS.assocInvNat f g h).hom = 0 := rfl

/-- The identity constraints of the tensor are zero. -/
theorem k_tensorIdIso (a b : KObj) : ConnectedIntegerModel.val (kS.tensorIdIso a b).hom = 0 := rfl

/-- The tensor of two 2-cells adds values. -/
theorem k_tensorHomIso {a a' b b' : KObj} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (e : f ≅ f')
    (e' : g ≅ g') : ConnectedIntegerModel.val (kS.tensorHomIso e e').hom =
      ConnectedIntegerModel.val e.hom + ConnectedIntegerModel.val e'.hom := rfl

/-- The unit and counit cells of the associator are zero. -/
theorem k_assocAdjoint (X Y Z : KObj) :
    ConnectedIntegerModel.val (kS.assocUnitIso X Y Z).hom = 0 ∧
      ConnectedIntegerModel.val (kS.assocCounitIso X Y Z).hom = 0 := ⟨rfl, rfl⟩

/-- Interchange cells are zero. -/
theorem k_interchange {a a' b b' : KObj} (f : a ⟶ a') (g : b ⟶ b') :
    ConnectedIntegerModel.val (kS.tensorInterchange f g).hom = 0 := rfl

/-- The tensorators are zero. -/
theorem k_tensorator {a b c a' b' c' : KObj} (f : a ⟶ b) (g : b ⟶ c) (p : a' ⟶ b')
    (q : b' ⟶ c') : ConnectedIntegerModel.val (tensorator kS.tensor f g p q).hom = 0 := rfl

/-- Pasting squares adds values. -/
theorem k_paste {a b c a' b' c' : KObj} {u : a ⟶ a'} {w : b ⟶ b'} {z : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ w)
    (n₂ : w ≫ x₂' ≅ x₂ ≫ z) : ConnectedIntegerModel.val (pasteNat n₁ n₂).hom =
      ConnectedIntegerModel.val n₁.hom + ConnectedIntegerModel.val n₂.hom := by
  show (0 : ℤ) +
    (ConnectedIntegerModel.val n₁.hom + (0 + (ConnectedIntegerModel.val n₂.hom + 0))) = _
  omega

/-- The tensor of two squares adds values. -/
theorem k_tN {a b a' b' c d c' d' : KObj} {u : a ⟶ a'} {u' : b ⟶ b'} {p : a ⟶ b} {p' : a' ⟶ b'}
    {w : c ⟶ c'} {w' : d ⟶ d'} {q : c ⟶ d} {q' : c' ⟶ d'} (σ : u ≫ p' ≅ p ≫ u')
    (τ : w ≫ q' ≅ q ≫ w') : ConnectedIntegerModel.val (kS.tensorNat σ τ).hom =
      ConnectedIntegerModel.val σ.hom + ConnectedIntegerModel.val τ.hom := by
  show (0 : ℤ) + ((ConnectedIntegerModel.val σ.hom + ConnectedIntegerModel.val τ.hom) + 0) = _
  omega

variable {a b c : KObj} {h : BraidFamily kS a} {k : BraidFamily kS b} (π : Pentagonator kS)

/-- The composite squares of a tensor product add the squares of the factors. -/
theorem squares_val (n : FamilySquares kS h) (m : FamilySquares kS k) {x x' : KObj}
    (g : x ⟶ x') : ConnectedIntegerModel.val (tensorFamilySquares n m g).hom =
      ConnectedIntegerModel.val (n g).hom + ConnectedIntegerModel.val (m g).hom := by
  simp only [tensorFamilySquares, tensorFamily, k_comp, k_id, val_whiskerLeft, val_whiskerRight,
    ConnectedIntegerModel.val_assocNat, k_assocInvNat, k_tensorIdIso, k_tensorHomIso, k_paste,
    k_tN, val_idNat, val_inv, Iso.refl_hom, Iso.symm_hom, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, add_zero, zero_add, neg_zero]
  abel

/-- The cell of the associator at `x` is the alternating sum of four pentagonators. -/
theorem assoc_val {l : BraidFamily kS c} (x : KObj) :
    ConnectedIntegerModel.val (associatorCell π h k l x).hom =
      ConnectedIntegerModel.val (π.app a b c x).hom -
          ConnectedIntegerModel.val (π.app a b x c).hom +
        ConnectedIntegerModel.val (π.app a x b c).hom -
          ConnectedIntegerModel.val (π.app x a b c).hom := by
  simp only [associatorCell, pentagonLeftIso, pentagonRightIso, tensorFamily, k_comp, k_id,
    val_whiskerLeft, val_whiskerRight, k_leftComp, k_rightComp,
    ConnectedIntegerModel.val_assocNat, k_tensorIdIso, k_tensorHomIso, val_leftUnitor,
    val_rightUnitor, val_associator, k_assocAdjoint, k_tensorator,
    TensorAssociator.whiskerTensorLeft, TensorAssociator.whiskerTensorRight, val_inv,
    Iso.refl_hom, Iso.symm_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp, BicategoricalCoherence.iso, add_zero, zero_add, neg_zero]
  abel

/-- The cell of the braiding compares two monoidality cells and a square. -/
theorem braid_val (n : FamilySquares kS h) (R : ∀ x y, MonoidalityCell kS h x y)
    (l : BraidFamily kS c) (x : KObj) :
    ConnectedIntegerModel.val (braidingCell n R l x).hom =
      ConnectedIntegerModel.val (R x c).hom - ConnectedIntegerModel.val (R c x).hom -
        ConnectedIntegerModel.val (n (l x)).hom := by
  simp only [braidingCell, tensorFamily, k_comp, k_id, val_whiskerLeft, val_whiskerRight,
    val_leftUnitor, val_associator, k_assocAdjoint, val_inv, Iso.refl_hom, Iso.symm_hom,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp,
    BicategoricalCoherence.iso, add_zero, zero_add, neg_zero]
  abel

/-- The monoidality of a tensor product adds those of the factors, corrected by six
pentagonators. -/
theorem tensor_val (R : ∀ x y, MonoidalityCell kS h x y) (R' : ∀ x y, MonoidalityCell kS k x y)
    (x y : KObj) : ConnectedIntegerModel.val (tensorMonoidality π R R' x y).hom =
      ConnectedIntegerModel.val (R x y).hom + ConnectedIntegerModel.val (R' x y).hom -
        (ConnectedIntegerModel.val (π.app a b x y).hom -
            ConnectedIntegerModel.val (π.app a x b y).hom +
          ConnectedIntegerModel.val (π.app a x y b).hom +
          ConnectedIntegerModel.val (π.app x a b y).hom -
            ConnectedIntegerModel.val (π.app x a y b).hom +
          ConnectedIntegerModel.val (π.app x y a b).hom) := by
  simp only [tensorMonoidality, interchangePast, gatherRight, gatherLeft, middleAssociators,
    pentagonLeftIso, pentagonRightIso, tensorFamily, k_comp, k_id, val_whiskerLeft,
    val_whiskerRight, k_leftComp, k_rightComp, ConnectedIntegerModel.val_assocNat, k_assocInvNat,
    k_tensorIdIso, k_tensorHomIso, val_leftUnitor, val_rightUnitor, val_associator,
    k_assocAdjoint, k_interchange, k_tensorator, TensorAssociator.whiskerTensorLeft,
    TensorAssociator.whiskerTensorRight, TensorAssociator.tensorLeftIso3,
    TensorAssociator.tensorRightIso3, val_inv, Iso.refl_hom, Iso.symm_hom, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, BicategoricalCoherence.iso,
    add_zero, zero_add, neg_zero]
  abel

variable {l : BraidFamily kS c}

/-- The law that monoidality cells are a modification, in values. -/
def KModification {a : KObj} {h : BraidFamily kS a} (n : FamilySquares kS h)
    (R : ∀ x y, MonoidalityCell kS h x y) : Prop :=
  ∀ {x y x' y' : KObj} (g : x ⟶ x') (g' : y ⟶ y'),
    kS.tensorHom (kS.tensorHom (𝟙 a) g) g' ◁ (R x' y').hom ≫
        (pasteNat (kS.tensorNat (n g) (idNat g'))
          (pasteNat (kS.assocNat g (𝟙 a) g') (kS.tensorNat (idNat g) (n g')))).hom =
      (pasteNat (kS.assocNat (𝟙 a) g g')
          (pasteNat (n (kS.tensorHom g g')) (kS.assocNat g g' (𝟙 a)))).hom ≫
        (R x y).hom ▷ kS.tensorHom g (kS.tensorHom g' (𝟙 a))

/-- In values the law compares the cells at the two ends through three squares. -/
theorem kModification_iff {a : KObj} {h : BraidFamily kS a} (n : FamilySquares kS h)
    (R : ∀ x y, MonoidalityCell kS h x y) :
    KModification n R ↔ ∀ {x y x' y' : KObj} (g : x ⟶ x') (g' : y ⟶ y'),
      ConnectedIntegerModel.val (R x' y').hom +
          (ConnectedIntegerModel.val (n g).hom + ConnectedIntegerModel.val (n g').hom) =
        ConnectedIntegerModel.val (n (kS.tensorHom g g')).hom +
          ConnectedIntegerModel.val (R x y).hom := by
  constructor
  · intro h x y x' y' g g'
    have e := congrArg ConnectedIntegerModel.val (h g g')
    simp only [k_comp, val_whiskerLeft, val_whiskerRight, k_paste, k_tN,
      ConnectedIntegerModel.val_assocNat, val_idNat, zero_add, add_zero] at e
    linarith
  · intro h x y x' y' g g'
    apply hom₂_ext
    simp only [k_comp, val_whiskerLeft, val_whiskerRight, k_paste, k_tN,
      ConnectedIntegerModel.val_assocNat, val_idNat, zero_add, add_zero]
    linarith [h g g']

/-- The monoidality of a tensor product is a modification along 1-cells between different objects
when those of the factors are. -/
theorem tensorMonoidality_natural {π : Pentagonator kS} (n : FamilySquares kS h)
    (m : FamilySquares kS k) (R : ∀ x y, MonoidalityCell kS h x y)
    (R' : ∀ x y, MonoidalityCell kS k x y) (hR : KModification n R) (hR' : KModification m R')
    (hπ : ∀ {p q r t p' q' r' t' : KObj},
      ConnectedIntegerModel.val (π.app p q r t).hom =
        ConnectedIntegerModel.val (π.app p' q' r' t').hom) :
    KModification (tensorFamilySquares n m) (tensorMonoidality π R R') := by
  rw [kModification_iff] at hR hR' ⊢
  intro x y x' y' g g'
  simp only [squares_val, tensor_val]
  have h₁ := @hπ a b x y a b x' y'
  have h₂ := @hπ a x b y a x' b y'
  have h₃ := @hπ a x y b a x' y' b
  have h₄ := @hπ x a b y x' a b y'
  have h₅ := @hπ x a y b x' a y' b
  have h₆ := @hπ x y a b x' y' a b
  linarith [hR g g', hR' g g']

/-- The cell of the braiding is natural along 1-cells between different objects when the
monoidality of the first half-braiding is a modification and its squares respect composition and
2-cells. -/
theorem braidingCell_natural (n : FamilySquares kS h) (R : ∀ x y, MonoidalityCell kS h x y)
    (m : FamilySquares kS l) (hR : KModification n R)
    (hn : ∀ {x x' : KObj} {g g' : x ⟶ x'} (_ : g ≅ g'),
      ConnectedIntegerModel.val (n g).hom = ConnectedIntegerModel.val (n g').hom)
    (hcomp : ∀ {x x' x'' : KObj} (g : x ⟶ x') (g' : x' ⟶ x''),
      ConnectedIntegerModel.val (n (g ≫ g')).hom =
        ConnectedIntegerModel.val (n g).hom + ConnectedIntegerModel.val (n g').hom) :
    CellNatural (tensorFamilySquares n m) (tensorFamilySquares m n) (braidingCell n R l) := by
  rw [kModification_iff] at hR
  intro x x' g
  apply hom₂_ext
  simp only [k_comp, val_whiskerLeft, val_whiskerRight, k_paste, k_interchange, squares_val,
    braid_val, Iso.symm_hom, val_inv]
  have h₁ := hR g (𝟙 c)
  have h₂ := hR (𝟙 c) g
  have h₃ := hn (x := kS.tensorObj c x) (x' := kS.tensorObj x' c) (m g)
  have h₄ := hcomp (kS.tensorHom (𝟙 c) g) (l x')
  have h₅ := hcomp (l x) (kS.tensorHom g (𝟙 c))
  linarith

/-- The cell of the associator is natural along 1-cells between different objects. -/
theorem associatorCell_natural (n : FamilySquares kS h) (m : FamilySquares kS k)
    (o : FamilySquares kS l)
    (hπ : ∀ {p q r t p' q' r' t' : KObj}, ConnectedIntegerModel.val (π.app p q r t).hom =
      ConnectedIntegerModel.val (π.app p' q' r' t').hom) :
    CellNatural (tensorFamilySquares (tensorFamilySquares n m) o)
      (tensorFamilySquares n (tensorFamilySquares m o)) (associatorCell π h k l) := by
  intro x x' g
  apply hom₂_ext
  simp only [k_comp, val_whiskerLeft, val_whiskerRight, k_paste, k_interchange, squares_val,
    assoc_val, Iso.symm_hom, val_inv]
  have h₁ := @hπ a b c x a b c x'
  have h₂ := @hπ a b x c a b x' c
  have h₃ := @hπ a x b c a x' b c
  have h₄ := @hπ x a b c x' a b c
  linarith

/-- A natural braiding cell other than zero: with the squares `m(x') - m(x) + deg g` of `m = n²`,
the monoidality of the coboundary of `m`, and a second half-braiding of degree one, the cell is
natural and has the value `-1`. -/
theorem braidingCell_natural_nonzero (c : KObj) :
    let m : KObj → ℤ := fun x => x.n * x.n
    let h : BraidFamily kS ⟨0⟩ := fun x => oneCell _ _ 0
    let l : BraidFamily kS c := fun x => oneCell _ _ 1
    let n : FamilySquares kS h := fun {x x'} g =>
      isoOfInt (show (0 + deg g) + 0 = 0 + (deg g + 0) by simp) (m x' - m x + deg g)
    let o : FamilySquares kS l := fun {x x'} g =>
      isoOfInt (show (0 + deg g) + 1 = 1 + (deg g + 0) by omega) 0
    let R : ∀ x y, MonoidalityCell kS h x y := fun x y =>
      isoOfInt rfl (m (kS.tensorObj x y) - m x - m y)
    CellNatural (tensorFamilySquares n o) (tensorFamilySquares o n) (braidingCell n R l) ∧
      ∀ x, ConnectedIntegerModel.val (braidingCell n R l x).hom = -1 := by
  intro m h l n o R
  refine ⟨braidingCell_natural (h := h) (l := l) n R o
    ((kModification_iff n R).2 fun {x y x' y'} g g' => ?_)
    (fun {x x'} {g g'} e => ?_) (fun {x x' x''} g g' => ?_), fun x => ?_⟩
  · show (m (kS.tensorObj x' y') - m x' - m y') + ((m x' - m x + deg g) + (m y' - m y + deg g')) =
      (m (kS.tensorObj x' y') - m (kS.tensorObj x y) + (deg g + deg g')) +
        (m (kS.tensorObj x y) - m x - m y)
    ring
  · show m x' - m x + deg g = m x' - m x + deg g'
    have := KCell₂.eq e.hom
    exact congrArg _ this
  · show m x'' - m x + (deg g + deg g') = (m x' - m x + deg g) + (m x'' - m x' + deg g')
    ring
  · refine (braid_val n R l x).trans ?_
    have e : kS.tensorObj c x = kS.tensorObj x c := congrArg KObj.mk (add_comm c.n x.n)
    simp only [R, n, l, e]
    show (m _ - m x - m c) - (m _ - m c - m x) - (m _ - m _ + 1) = -1
    ring

end Connected

section Line

open Canon.Models.GradedLineF2Bicat

/-- There is at most one 1-cell between two objects of the graded line. -/
theorem line_hom_eq {a b : LinePt} : ∀ f g : a ⟶ b, f = g
  | ⟨_⟩, ⟨_⟩ => rfl

/-- Over the field with two elements an invertible 2-cell of the graded line is `1`. -/
theorem line_iso_eq {a b : LinePt} {f g : a ⟶ b} (e e' : f ≅ g) : e = e' := by
  have h : ∀ x y : K, x * y = 1 → x = 1 := by decide
  exact Iso.ext ((h _ _ e.hom_inv_id).trans (h _ _ e'.hom_inv_id).symm)

/-- The half-braiding of an object of the graded line whose cells are all `1`. -/
def lineBraiding (a : LinePt) : TwoHalfBraiding lM a where
  braid := lTrans (fun x => LinePt.ext (add_comm a.deg x.deg)) (fun η => mul_comm (1 : K) (v η))
    (fun _ => rfl) fun _ _ => rfl
  isEquivalence x := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := ⟨LinePt.ext (add_comm a.deg x.deg)⟩) (g := ⟨LinePt.ext (add_comm x.deg a.deg)⟩)
    (lIso _ _) (lIso _ _), rfl⟩
  monoidality _ _ := lIso _ _
  monoidality_naturality _ _ := rfl
  cocycle _ _ _ := rfl

/-- The cells of a half-braiding are invertible: over the field with two elements, whose only unit
is `1`, an object of the graded line has no other half-braiding. -/
theorem eq_lineBraiding {a : LinePt} (h : TwoHalfBraiding lM a) : h = lineBraiding a := by
  suffices H : Subsingleton (TwoHalfBraiding lM a) from Subsingleton.elim _ _
  refine ⟨fun ⟨⟨p, n, _, _, _⟩, _, R, _, _⟩ ⟨⟨q, m, _, _, _⟩, _, T, _, _⟩ => ?_⟩
  obtain rfl : p = q := funext fun _ => line_hom_eq _ _
  obtain rfl : @n = @m := by
    funext x y f
    exact line_iso_eq _ _
  obtain rfl : R = T := funext₂ fun _ _ => line_iso_eq _ _
  rfl

/-- The cells of a 1-morphism of the centre are invertible too, so there is one 1-morphism between
two half-braidings of an object of the graded line. -/
theorem nonempty_unique_hom {a : LinePt} (h k : TwoHalfBraiding lM a) :
    Nonempty (Unique (TwoHalfBraiding.Hom h k)) := by
  obtain rfl := eq_lineBraiding h
  obtain rfl := eq_lineBraiding k
  refine ⟨⟨⟨⟨𝟙 a, fun _ => lIso _ _, fun _ => rfl, fun _ _ => rfl⟩⟩, fun ⟨f, γ, _, _⟩ => ?_⟩⟩
  obtain rfl := line_hom_eq f (𝟙 a)
  obtain rfl : γ = fun _ => lIso _ _ := funext fun _ => line_iso_eq _ _
  rfl

end Line

section Discrete

open MonoidalCategory

/-- An object that does not commute with every object has no half-braiding. -/
theorem isEmpty_of_not_commute :
    IsEmpty (TwoHalfBraiding (LocallyDiscrete.monoidalBicategory (Discrete (Equiv.Perm (Fin 3))))
      ⟨⟨Equiv.swap 0 1⟩⟩) :=
  ⟨fun h => absurd (Discrete.eq_of_hom (h.app ⟨⟨Equiv.swap 1 2⟩⟩).as)
    (show ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1) by
      decide)⟩

/-- The family `(p, q) ↦ (q, false)`, natural and monoidal in `X`, is no half-braiding of `Bool`
among sets: its components are not invertible. -/
theorem not_exists_halfBraiding_constant :
    ¬ ∃ h : TwoHalfBraiding (LocallyDiscrete.monoidalBicategory Type) ⟨Bool⟩,
      h.app ⟨PUnit⟩ = ⟨TypeCat.ofHom fun pq => ((pq.2, false) : PUnit × Bool)⟩ := by
  rintro ⟨h, hh⟩
  obtain ⟨e, he⟩ := h.isEquivalence ⟨PUnit⟩
  have u := LocallyDiscrete.eq_of_hom e.unit.hom
  rw [he.trans hh] at u
  have eq : ∀ p : Bool × PUnit, p = e.inv.as ((p.2, false) : PUnit × Bool) := fun p =>
    congrArg (fun m => m.as p) u
  exact absurd (congrArg Prod.fst ((eq (true, ⟨⟩)).trans (eq (false, ⟨⟩)).symm)) (by decide)

attribute [local instance] endofunctorMonoidalCategory in
/-- Among the monotone maps of `{false < true}` under composition the constant `a = true` has
`a ⊗ x ≤ x ⊗ a` for every `x`, naturally and monoidally, with equality at the unit, but no
half-braiding: at the constant `x = false` the two sides differ. -/
theorem isEmpty_of_only_le : IsEmpty (TwoHalfBraiding
    (LocallyDiscrete.monoidalBicategory (Bool ⥤ Bool)) ⟨(Functor.const Bool).obj true⟩) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨e, -⟩ := h.isEquivalence ⟨(Functor.const Bool).obj false⟩
  exact absurd (leOfHom (e.inv.as.app false)) (by decide)

/-- The half-braiding of an object of a braided monoidal category by its braiding. -/
def ofBraiding {C : Type u} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C] (a : C) :
    TwoHalfBraiding (LocallyDiscrete.monoidalBicategory C) ⟨a⟩ where
  braid := LocallyDiscrete.transOfNat (fun x => (β_ a x.as).hom) fun f => by
    exact BraidedCategory.braiding_naturality (𝟙 a) f.as
  isEquivalence x := ⟨LocallyDiscrete.equivOfIso (β_ a x.as), rfl⟩
  monoidality x y := LocallyDiscrete.isoOfEq (by
    show (α_ a x.as y.as).hom ≫ (β_ a (x.as ⊗ y.as)).hom ≫ (α_ x.as y.as a).hom =
      ((β_ a x.as).hom ⊗ₘ 𝟙 y.as) ≫ (α_ x.as a y.as).hom ≫ (𝟙 x.as ⊗ₘ (β_ a y.as).hom)
    rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_forward])
  monoidality_naturality _ _ := Subsingleton.elim _ _
  cocycle _ _ _ := Subsingleton.elim _ _

/-- Every morphism of a braided monoidal category is a 1-morphism of the centre between the
half-braidings by the braiding. -/
theorem exists_hom_of_map {C : Type u} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
    {a b : C} (f : a ⟶ b) :
    ∃ F : TwoHalfBraiding.Hom (ofBraiding a) (ofBraiding b), F.hom = ⟨f⟩ :=
  ⟨{ hom := ⟨f⟩
     cell := fun x => LocallyDiscrete.isoOfEq (by
       exact BraidedCategory.braiding_naturality f (𝟙 x.as))
     natural := fun _ => Subsingleton.elim _ _
     monoidal := fun _ _ => Subsingleton.elim _ _ }, rfl⟩

/-- A 1-morphism of the centre need not be an equivalence: the map from two points to one point is
one. -/
theorem exists_hom_bool_punit :
    ∃ (h : TwoHalfBraiding (LocallyDiscrete.monoidalBicategory Type) ⟨Bool⟩)
      (k : TwoHalfBraiding (LocallyDiscrete.monoidalBicategory Type) ⟨PUnit⟩),
      Nonempty (TwoHalfBraiding.Hom h k) :=
  ⟨ofBraiding Bool, ofBraiding PUnit, ⟨(exists_hom_of_map (TypeCat.ofHom fun _ => ⟨⟩)).choose⟩⟩

end Discrete

section Monoidal

variable {M : Type*} [Bicategory M] {C : MonoidalBicategory M} {a b c : M}

/-- In every monoidal bicategory the cell of the associator of three half-braidings is natural. -/
theorem associatorCell_natural_general (h : TwoHalfBraiding C a) (k : TwoHalfBraiding C b)
    (l : TwoHalfBraiding C c) :
    CellNatural (tensorFamilySquares (tensorFamilySquares h.squares k.squares) l.squares)
      (tensorFamilySquares h.squares (tensorFamilySquares k.squares l.squares))
      (associatorCell C.pentagonator h.app k.app l.app) :=
  associatorCell_cellNatural C.pentagonator h.squares k.squares l.squares

/-- In every monoidal bicategory the cell of the braiding of two half-braidings is natural. -/
theorem braidingCell_natural_general (h : TwoHalfBraiding C a) (l : TwoHalfBraiding C c) :
    CellNatural (tensorFamilySquares h.squares l.squares) (tensorFamilySquares l.squares h.squares)
      (braidingCell h.squares h.monoidality l.app) :=
  braidingCell_cellNatural h l.squares

/-- In every monoidal bicategory the composite of two half-braidings satisfies the law that its
monoidality cells form a modification. -/
theorem tensorMonoidality_natural_general (h : TwoHalfBraiding C a) (k : TwoHalfBraiding C b)
    {x x' y y' : M} (g : x ⟶ x') (g' : y ⟶ y') :
    C.tensorHom (C.tensorHom (𝟙 (C.tensorObj a b)) g) g' ◁
          (tensorMonoidality C.pentagonator h.monoidality k.monoidality x' y').hom ≫
        (pasteNat (C.tensorNat (tensorFamilySquares h.squares k.squares g) (idNat g'))
          (pasteNat (C.assocNat g (𝟙 (C.tensorObj a b)) g')
            (C.tensorNat (idNat g) (tensorFamilySquares h.squares k.squares g')))).hom =
      (pasteNat (C.assocNat (𝟙 (C.tensorObj a b)) g g')
          (pasteNat (tensorFamilySquares h.squares k.squares (C.tensorHom g g'))
            (C.assocNat g g' (𝟙 (C.tensorObj a b))))).hom ≫
        (tensorMonoidality C.pentagonator h.monoidality k.monoidality x y).hom ▷
          C.tensorHom g (C.tensorHom g' (𝟙 (C.tensorObj a b))) :=
  TwoHalfBraiding.tensorMonoidality_naturality h k g g'

end Monoidal

section ModuleEndofunctors

open FarTopology.Fusion

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  (k : Type*) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  (A : ModuleTwoCategory MC M) {a b c : LinearModuleEnd k A}
  (h : TwoHalfBraiding (OppEnd.monoidal k A) a) (g : TwoHalfBraiding (OppEnd.monoidal k A) b)
  (l : TwoHalfBraiding (OppEnd.monoidal k A) c)

/-- **The composite of two half-braidings is one again**: for module endofunctors of every linear
module 2-category its monoidality cells satisfy the cocycle law. -/
theorem tensorMonoidality_cocycle_end (X Y Z : LinearModuleEnd k A) :
    cocycleA (OppEnd.monoidal k A).pentagonator (tensorFamilySquares h.squares g.squares)
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality) X Y Z =
      cocycleB (OppEnd.monoidal k A).pentagonator
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality)
        X Y Z :=
  FurtherProofs.EmergentFermions.cocycle_tensorMonoidality_oppEnd k A h g X Y Z

/-- **The cell of the associator is monoidal** for module endofunctors of every linear module
2-category. -/
theorem associatorCell_monoidal_end :
    CellMonoidal
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality)
        l.monoidality)
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator g.monoidality l.monoidality))
      (associatorCell (OppEnd.monoidal k A).pentagonator h.app g.app l.app) :=
  FurtherProofs.EmergentFermions.associatorCell_cellMonoidal_oppEnd k A h g l

/-- **The cell of the braiding is monoidal** for module endofunctors of every linear module
2-category. -/
theorem braidingCell_monoidal_end :
    CellMonoidal (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality)
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator g.monoidality h.monoidality)
      (braidingCell h.squares h.monoidality g.app) :=
  FurtherProofs.EmergentFermions.braidingCell_cellMonoidal_oppEnd k A h g

end ModuleEndofunctors

end HigherFusion.HalfBraidingSanity
