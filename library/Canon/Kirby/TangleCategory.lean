/-
Kirby tangles up to 2-deformation, presented by sliced planar diagrams.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of Kirby tangles

A Kirby tangle in a cube has dotted unknots, each with a flat disk that it spans, and an undotted
framed tangle transversal to these disks.  It is drawn by a planar diagram made of elementary
pieces: parallel strands, crossings, maxima, minima, and a dotted unknot around some parallel
strands.  A 2-deformation is a sequence of isotopies keeping the intersections with the disks,
pushes of an arc through a disk, births and deaths of cancelling pairs, and slides.  In the
language of diagrams these are relations between composites of the pieces.

## Main definitions

* `Kirby.KirbyDiagram a b`: diagrams with `a` bottom ends and `b` top ends.
* `Kirby.KirbyDiagram.MarkedStrand`: a diagram with one distinguished strand running upwards, whose
  closure is the component that is slid over or cancelled.
* `Kirby.KirbyDiagram.TwoDeformation`: the 2-deformations of diagrams.
* `Kirby.KirbyTangleCat`, with `category` and `monoidalCategory`: the monoidal category of
  numbers of ends and classes of diagrams, braided by the crossings of bundles.
-/

open CategoryTheory

namespace Kirby

/-- A planar diagram of a Kirby tangle with `a` ends on the bottom line and `b` ends on the top
line, written as an expression in elementary diagrams. Every such diagram is the picture of an
embedded Kirby tangle in the cube (`Kirby.CubeTangle.exists_draws_hasClass`), and every Kirby tangle
in the cube is isotopic to one with such a picture (`Kirby.CubeTangle.exists_isIsotopic_draws`).

* `id a`: `a` vertical strands.
* `comp f g`: the diagram `g` on top of the diagram `f`.
* `tensor f g`: the diagram `g` to the right of the diagram `f`.
* `crossing a b`: a bundle of `a` strands entering at the bottom left passes over a bundle of `b`
  strands; `crossingInv a b` is its inverse, so there the bundle of `a` strands enters at the
  bottom right and still passes over.
* `cup` and `cap`: a minimum and a maximum of the undotted tangle.
* `ring n`: a dotted unknot whose flat disk is pierced once by each of `n` vertical strands, the
  unknot passing in front of the strands below the disk's centre and behind them above it.

Undotted components carry the blackboard framing.

See more: bbrp-algebraic-presentation-4 p.32
See more: bbrp-algebraic-presentation-4 p.33
Convention: diagrams are unoriented expressions in elementary pieces with ends numbered from the left; crossings of bundles are composites of simple crossings in the source, which the hexagon relations recover. -/
inductive KirbyDiagram : ℕ → ℕ → Type
  | id (a : ℕ) : KirbyDiagram a a
  | comp {a b c : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c) : KirbyDiagram a c
  | tensor {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
      KirbyDiagram (a + c) (b + d)
  | crossing (a b : ℕ) : KirbyDiagram (a + b) (b + a)
  | crossingInv (a b : ℕ) : KirbyDiagram (b + a) (a + b)
  | cup : KirbyDiagram 0 2
  | cap : KirbyDiagram 2 0
  | ring (n : ℕ) : KirbyDiagram n n

namespace KirbyDiagram

/-- Parallel strands between two equal numbers of ends. -/
def strands {a b : ℕ} (h : a = b) : KirbyDiagram a b :=
  h ▸ KirbyDiagram.id a

/-- The crossing of a bundle of `a` strands over or under a bundle of `b` strands, the bundle of
`a` strands moving from the bottom left to the top right. -/
def bundleCrossing (isOver : Bool) (a b : ℕ) : KirbyDiagram (a + b) (b + a) :=
  if isOver then crossing a b else crossingInv b a

/-- The `n` nested maxima joining the first `n` of `n + n` ends to the last `n`. -/
def nestedCap : (n : ℕ) → KirbyDiagram (n + n) 0
  | 0 => KirbyDiagram.id 0
  | n + 1 =>
    (strands (show n + 1 + (n + 1) = n + 2 + n by omega)).comp
      ((((KirbyDiagram.id n).tensor cap).tensor (KirbyDiagram.id n)).comp (nestedCap n))

/-- The `n` nested minima joining the first `n` of `n + n` ends to the last `n`. -/
def nestedCup : (n : ℕ) → KirbyDiagram 0 (n + n)
  | 0 => KirbyDiagram.id 0
  | n + 1 =>
    ((nestedCup n).comp (((KirbyDiagram.id n).tensor cup).tensor (KirbyDiagram.id n))).comp
      (strands (show n + 2 + n = n + 1 + (n + 1) by omega))

/-- A curl on the right of a band of `k` parallel strands, positive or negative: the blackboard
parallel of a curl of one strand. -/
def bundleKink (positive : Bool) (k : ℕ) : KirbyDiagram k k :=
  (((KirbyDiagram.id k).tensor (nestedCup k)).comp
      (strands (show k + (k + k) = k + k + k by omega))).comp
    (((bundleCrossing positive k k).tensor (KirbyDiagram.id k)).comp
      ((strands (show k + k + k = k + (k + k) by omega)).comp
        ((KirbyDiagram.id k).tensor (nestedCap k))))

/-- The positive curl of one strand drawn on its left side. -/
def kinkLeft : KirbyDiagram 1 1 :=
  (cup.tensor (KirbyDiagram.id 1)).comp
    (((KirbyDiagram.id 1).tensor (crossing 1 1)).comp (cap.tensor (KirbyDiagram.id 1)))

/-- A diagram with one distinguished undotted strand that runs monotonically upwards, with `l`
other ends to its left and `r` to its right at the bottom, and `l'`, `r'` at the top. In the cube it
is a Kirby tangle with a flat strip beside it, and the parallel strands on the strip are the
diagrams `Kirby.KirbyDiagram.MarkedStrand.realize`: `Kirby.CubeTangle.exists_isStripOf`.

* `side f g`: arbitrary diagrams to the left and to the right of the distinguished strand.
* `passRight` and `passLeft`: the strand exchanges places with a neighbour, over or under it.
* `kink`: a curl of the strand, positive or negative.
* `ring l i j r`: a dotted unknot around the strand and `i` neighbours on its left and `j` on its
  right. -/
inductive MarkedStrand : ℕ → ℕ → ℕ → ℕ → Type
  | side {l r l' r' : ℕ} (f : KirbyDiagram l l') (g : KirbyDiagram r r') : MarkedStrand l r l' r'
  | comp {l r l' r' l'' r'' : ℕ} (S : MarkedStrand l r l' r') (T : MarkedStrand l' r' l'' r'') :
      MarkedStrand l r l'' r''
  | passRight (l r : ℕ) (isOver : Bool) : MarkedStrand l (r + 1) (l + 1) r
  | passLeft (l r : ℕ) (isOver : Bool) : MarkedStrand (l + 1) r l (r + 1)
  | kink (l r : ℕ) (positive : Bool) : MarkedStrand l r l r
  | ring (l i j r : ℕ) : MarkedStrand (l + i) (j + r) (l + i) (j + r)

namespace MarkedStrand

/-- The diagram in which the distinguished strand is replaced by `k` blackboard parallel strands:
it is erased for `k = 0`, kept for `k = 1` and doubled for `k = 2`. -/
def realize (k : ℕ) : {l r l' r' : ℕ} → MarkedStrand l r l' r' →
    KirbyDiagram (l + k + r) (l' + k + r')
  | _, _, _, _, side f g => (f.tensor (KirbyDiagram.id k)).tensor g
  | _, _, _, _, comp S T => (S.realize k).comp (T.realize k)
  | _, _, _, _, passRight l r isOver =>
    ((strands (show l + k + (r + 1) = l + (k + 1) + r by omega)).comp
      (((KirbyDiagram.id l).tensor (bundleCrossing isOver k 1)).tensor (KirbyDiagram.id r))).comp
        (strands (show l + (1 + k) + r = l + 1 + k + r by omega))
  | _, _, _, _, passLeft l r isOver =>
    ((strands (show l + 1 + k + r = l + (1 + k) + r by omega)).comp
      (((KirbyDiagram.id l).tensor (bundleCrossing (!isOver) 1 k)).tensor
        (KirbyDiagram.id r))).comp
        (strands (show l + (k + 1) + r = l + k + (r + 1) by omega))
  | _, _, _, _, kink l r positive =>
    ((KirbyDiagram.id l).tensor (bundleKink positive k)).tensor (KirbyDiagram.id r)
  | _, _, _, _, ring l i j r =>
    ((strands (show l + i + k + (j + r) = l + (i + k + j) + r by omega)).comp
      (((KirbyDiagram.id l).tensor (KirbyDiagram.ring (i + k + j))).tensor
        (KirbyDiagram.id r))).comp
        (strands (show l + (i + k + j) + r = l + i + k + (j + r) by omega))

variable {l l' : ℕ}

/-- The closure of a distinguished strand standing at the right edge: its top end returns to its
bottom end by a straight strand on its right.  With `k = 1` this is a diagram with a distinguished
closed component. -/
def closure (T : MarkedStrand l 0 l' 0) : KirbyDiagram l l' :=
  ((KirbyDiagram.id l).tensor KirbyDiagram.cup).comp
    (((T.realize 1).tensor (KirbyDiagram.id 1)).comp
      ((KirbyDiagram.id l').tensor KirbyDiagram.cap))

/-- The closure of the distinguished strand, its return strand passing through a further dotted
unknot whose disk nothing else meets. -/
def ringedClosure (T : MarkedStrand l 0 l' 0) : KirbyDiagram l l' :=
  ((KirbyDiagram.id l).tensor KirbyDiagram.cup).comp
    (((T.realize 1).tensor (KirbyDiagram.ring 1)).comp
      ((KirbyDiagram.id l').tensor KirbyDiagram.cap))

/-- The result of sliding the strand beside the return strand over the closed component: the
component is kept, and a parallel copy of it, drawn outside, is joined to the neighbouring strand
by a straight band. -/
def slid (T : MarkedStrand l 0 l' 0) : KirbyDiagram (l + 1) (l' + 1) :=
  (((KirbyDiagram.id l).tensor (nestedCup 2)).tensor (KirbyDiagram.id 1)).comp
    (((strands (show l + (2 + 2) + 1 = l + 2 + (1 + 2) by omega)).comp
      ((T.realize 2).tensor ((KirbyDiagram.id 1).tensor
        (KirbyDiagram.cap.comp KirbyDiagram.cup)))).comp
      ((strands (show l' + 2 + (1 + 2) = l' + (2 + 2) + 1 by omega)).comp
        (((KirbyDiagram.id l').tensor (nestedCap 2)).tensor (KirbyDiagram.id 1))))

end MarkedStrand

/-- Two diagrams are related by a 2-deformation of Kirby tangles: the Kirby tangles in the cube that
they draw are 2-equivalent (`Kirby.EmbeddedTangle.twoDeformation_iff_twoEquivalent`).  This is the
least equivalence relation, compatible with stacking and juxtaposition, containing the following
moves.

Convention: cancelling and slid-over components are closures of monotone strands with curls, alone framed unknots, placed arbitrarily among the rest; by the cutting in the proposition on p.34 of the source, inductively on self-crossings, slides and pairs with any component reduce to these: the same relation. 

* Plane isotopies: stacking and juxtaposition are associative, have units and commute.
* Isotopies in space fixing the piercings of the disks: crossings have inverses, every diagram
  slides past a crossing, bundles cross strand by strand, a zigzag straightens, a curl may change
  sides, crossings of strands through one disk pass the disk, and a disk slides around nested
  maxima.
* Pushing through: a maximum or minimum passes through a disk, and two opposite piercings disappear.
* Cancelling pair: a closed component together with a dotted unknot pierced by it alone, once, is
  erased.
* Slide: a strand is replaced by its band sum with a parallel copy of another, closed, component.

The last two are stated for closures of monotone strands, and hold for all closed components, also
knotted and linked ones:
`FurtherNotions.KirbyComponent.deformation_iff_twoDeformation`.

See more: bbrp-algebraic-presentation-4 p.32
See more: bbrp-algebraic-presentation-4 p.33
See more: bbrp-algebraic-presentation-4 p.34 -/
inductive TwoDeformation : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b → Prop
  | refl {a b : ℕ} (f : KirbyDiagram a b) : TwoDeformation f f
  | symm {a b : ℕ} {f g : KirbyDiagram a b} : TwoDeformation f g → TwoDeformation g f
  | trans {a b : ℕ} {f g h : KirbyDiagram a b} :
      TwoDeformation f g → TwoDeformation g h → TwoDeformation f h
  | comp_congr {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c} :
      TwoDeformation f f' → TwoDeformation g g' → TwoDeformation (f.comp g) (f'.comp g')
  | tensor_congr {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d} :
      TwoDeformation f f' → TwoDeformation g g' → TwoDeformation (f.tensor g) (f'.tensor g')
  | id_comp {a b : ℕ} (f : KirbyDiagram a b) : TwoDeformation ((KirbyDiagram.id a).comp f) f
  | comp_id {a b : ℕ} (f : KirbyDiagram a b) : TwoDeformation (f.comp (KirbyDiagram.id b)) f
  | assoc {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c) (h : KirbyDiagram c d) :
      TwoDeformation ((f.comp g).comp h) (f.comp (g.comp h))
  | tensor_id (a b : ℕ) :
      TwoDeformation ((KirbyDiagram.id a).tensor (KirbyDiagram.id b)) (KirbyDiagram.id (a + b))
  | tensor_comp {a b c a' b' c' : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c)
      (f' : KirbyDiagram a' b') (g' : KirbyDiagram b' c') :
      TwoDeformation ((f.comp g).tensor (f'.comp g')) ((f.tensor f').comp (g.tensor g'))
  | tensor_assoc {a b c a' b' c' : ℕ} (f : KirbyDiagram a a') (g : KirbyDiagram b b')
      (h : KirbyDiagram c c') :
      TwoDeformation (((f.tensor g).tensor h).comp (strands (Nat.add_assoc a' b' c')))
        ((strands (Nat.add_assoc a b c)).comp (f.tensor (g.tensor h)))
  | zero_tensor {a b : ℕ} (f : KirbyDiagram a b) :
      TwoDeformation (((KirbyDiagram.id 0).tensor f).comp (strands (Nat.zero_add b)))
        ((strands (Nat.zero_add a)).comp f)
  | tensor_zero {a b : ℕ} (f : KirbyDiagram a b) :
      TwoDeformation (f.tensor (KirbyDiagram.id 0)) f
  | crossing_inv (a b : ℕ) :
      TwoDeformation ((crossing a b).comp (crossingInv a b)) (KirbyDiagram.id (a + b))
  | inv_crossing (a b : ℕ) :
      TwoDeformation ((crossingInv a b).comp (crossing a b)) (KirbyDiagram.id (b + a))
  | crossing_natural {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
      TwoDeformation ((f.tensor g).comp (crossing b d)) ((crossing a c).comp (g.tensor f))
  | crossing_add_right (a b c : ℕ) :
      TwoDeformation (crossing a (b + c))
        ((strands (Nat.add_assoc a b c).symm).comp
          (((crossing a b).tensor (KirbyDiagram.id c)).comp
            ((strands (Nat.add_assoc b a c)).comp
              (((KirbyDiagram.id b).tensor (crossing a c)).comp
                (strands (Nat.add_assoc b c a).symm)))))
  | crossing_add_left (a b c : ℕ) :
      TwoDeformation (crossing (a + b) c)
        ((strands (Nat.add_assoc a b c)).comp
          (((KirbyDiagram.id a).tensor (crossing b c)).comp
            ((strands (Nat.add_assoc a c b).symm).comp
              (((crossing a c).tensor (KirbyDiagram.id b)).comp
                (strands (Nat.add_assoc c a b))))))
  | zigzag_left :
      TwoDeformation ((cup.tensor (KirbyDiagram.id 1)).comp ((KirbyDiagram.id 1).tensor cap))
        (KirbyDiagram.id 1)
  | zigzag_right :
      TwoDeformation (((KirbyDiagram.id 1).tensor cup).comp (cap.tensor (KirbyDiagram.id 1)))
        (KirbyDiagram.id 1)
  | kink_side : TwoDeformation (bundleKink true 1) kinkLeft
  | ring_crossing (a b : ℕ) :
      TwoDeformation
        ((ring (a + 2 + b)).comp
          (((KirbyDiagram.id a).tensor (crossing 1 1)).tensor (KirbyDiagram.id b)))
        ((((KirbyDiagram.id a).tensor (crossing 1 1)).tensor (KirbyDiagram.id b)).comp
          (ring (a + 2 + b)))
  | ring_turn (n : ℕ) :
      TwoDeformation (((ring n).tensor (KirbyDiagram.id n)).comp (nestedCap n))
        (((KirbyDiagram.id n).tensor (ring n)).comp (nestedCap n))
  | ring_push_cap (a b : ℕ) :
      TwoDeformation
        ((ring (a + 2 + b)).comp (((KirbyDiagram.id a).tensor cap).tensor (KirbyDiagram.id b)))
        ((((KirbyDiagram.id a).tensor cap).tensor (KirbyDiagram.id b)).comp (ring (a + b)))
  | ring_push_cup (a b : ℕ) :
      TwoDeformation
        ((((KirbyDiagram.id a).tensor cup).tensor (KirbyDiagram.id b)).comp (ring (a + 2 + b)))
        ((ring (a + b)).comp (((KirbyDiagram.id a).tensor cup).tensor (KirbyDiagram.id b)))
  | cancel_pair {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
      TwoDeformation T.ringedClosure (T.realize 0)
  | slide {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
      TwoDeformation (T.closure.tensor (KirbyDiagram.id 1)) T.slid

/-- The 2-deformations of diagrams with given numbers of ends, as an equivalence relation. -/
def deformationSetoid (a b : ℕ) : Setoid (KirbyDiagram a b) where
  r := TwoDeformation
  iseqv := ⟨TwoDeformation.refl, TwoDeformation.symm, TwoDeformation.trans⟩

/-- Diagrams related by a 2-deformation have the same class. -/
theorem classOf_sound {a b : ℕ} {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    Quotient.mk (deformationSetoid a b) f = Quotient.mk (deformationSetoid a b) g :=
  Quotient.sound h

/-- The class of a stacked diagram depends on the classes of the parts alone. -/
theorem classOf_comp {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c}
    (h : (deformationSetoid a b).r f f') (h' : (deformationSetoid b c).r g g') :
    Quotient.mk (deformationSetoid a c) (f.comp g) =
      Quotient.mk (deformationSetoid a c) (f'.comp g') :=
  Quotient.sound (TwoDeformation.comp_congr h h')

/-- The class of a juxtaposed diagram depends on the classes of the parts alone. -/
theorem classOf_tensor {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d}
    (h : (deformationSetoid a b).r f f') (h' : (deformationSetoid c d).r g g') :
    Quotient.mk (deformationSetoid (a + c) (b + d)) (f.tensor g) =
      Quotient.mk (deformationSetoid (a + c) (b + d)) (f'.tensor g') :=
  Quotient.sound (TwoDeformation.tensor_congr h h')

end KirbyDiagram

namespace KirbyTangleCat

/-- A row of ends, given by its number. -/
abbrev Row : Type 1 :=
  ULift.{1} ℕ

/-- The number of ends of a row. -/
abbrev Row.ends (X : Row) : ℕ :=
  X.down

/-- The 2-deformation classes of diagrams between two rows of ends. -/
def Hom (X Y : Row) : Type :=
  Quotient (KirbyDiagram.deformationSetoid X.ends Y.ends)

/-- The class of a diagram. -/
def Hom.mk {X Y : Row} (f : KirbyDiagram X.ends Y.ends) : Hom X Y :=
  Quotient.mk _ f

open KirbyDiagram in
/-- Classes of diagrams compose by stacking, the second on the first; parallel strands are the
identities. -/
@[reducible] def rowCategory : Category Row where
  Hom := Hom
  id X := Hom.mk (KirbyDiagram.id X.ends)
  comp f g := Quotient.liftOn₂ f g (fun f g => Hom.mk (f.comp g))
    fun _ _ _ _ h h' => classOf_comp h h'
  id_comp f := Quotient.inductionOn f fun f => classOf_sound (TwoDeformation.id_comp f)
  comp_id f := Quotient.inductionOn f fun f => classOf_sound (TwoDeformation.comp_id f)
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h =>
    classOf_sound (TwoDeformation.assoc f g h)

section Rows

open MonoidalCategory

attribute [local instance] rowCategory

/-- Juxtaposition of classes of diagrams between rows. -/
def tensorRows {X₁ Y₁ X₂ Y₂ : Row} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.ends + X₂.ends⟩ : Row) ⟶ ⟨Y₁.ends + Y₂.ends⟩ :=
  Quotient.liftOn₂ f g (fun f g => Hom.mk (f.tensor g))
    fun _ _ _ _ h h' => KirbyDiagram.classOf_tensor h h'

/-- Juxtaposition, with strands only for the associators and unitors. -/
@[reducible] def rowMonoidalStruct : MonoidalCategoryStruct Row where
  tensorObj X Y := ⟨X.ends + Y.ends⟩
  tensorHom f g := tensorRows f g
  whiskerLeft X _ _ f := tensorRows (𝟙 X) f
  whiskerRight f Y := tensorRows f (𝟙 Y)
  tensorUnit := ⟨0⟩
  associator _ _ _ := eqToIso (congrArg ULift.up (Nat.add_assoc _ _ _))
  leftUnitor X := eqToIso (congrArg ULift.up (Nat.zero_add X.ends))
  rightUnitor X := eqToIso (congrArg ULift.up (Nat.add_zero X.ends))

attribute [local instance] rowMonoidalStruct

theorem hom_mk_strands {a b : ℕ} (h : a = b) :
    (Hom.mk (KirbyDiagram.strands h) : (⟨a⟩ : Row) ⟶ ⟨b⟩) = eqToHom (congrArg ULift.up h) := by
  subst h
  rfl

theorem rowAssociator_eq (X Y Z : Row) :
    α_ X Y Z = eqToIso (congrArg ULift.up (Nat.add_assoc X.ends Y.ends Z.ends)) :=
  rfl

theorem rowLeftUnitor_eq (X : Row) :
    λ_ X = eqToIso (congrArg ULift.up (Nat.zero_add X.ends)) :=
  rfl

theorem rowRightUnitor_eq (X : Row) :
    ρ_ X = eqToIso (congrArg ULift.up (Nat.add_zero X.ends)) :=
  rfl

theorem tensorRows_id (X Y : Row) :
    tensorRows (𝟙 X) (𝟙 Y) = 𝟙 (⟨X.ends + Y.ends⟩ : Row) :=
  Quotient.sound (KirbyDiagram.TwoDeformation.tensor_id X.ends Y.ends)

theorem eqToHom_tensorRows_id {X Y : Row} (h : X = Y) (Z : Row) :
    (eqToHom h ⊗ₘ 𝟙 Z) = eqToHom (by rw [h]) := by
  subst h
  exact tensorRows_id _ _

theorem id_tensorRows_eqToHom {X Y : Row} (h : X = Y) (Z : Row) :
    (𝟙 Z ⊗ₘ eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  exact tensorRows_id _ _

open KirbyDiagram in
/-- Rows add, classes stand side by side from left to right, and the unit is the empty row. -/
@[reducible] def rowMonoidal : MonoidalCategory Row :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorRows_id)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      induction f₁ using Quotient.inductionOn
      induction f₂ using Quotient.inductionOn
      induction g₁ using Quotient.inductionOn
      induction g₂ using Quotient.inductionOn
      exact (classOf_sound (TwoDeformation.tensor_comp _ _ _ _)).symm)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      obtain ⟨T₁, rfl⟩ := Quotient.exists_rep f₁
      obtain ⟨T₂, rfl⟩ := Quotient.exists_rep f₂
      obtain ⟨T₃, rfl⟩ := Quotient.exists_rep f₃
      rw [rowAssociator_eq, rowAssociator_eq, eqToIso.hom, eqToIso.hom,
        ← hom_mk_strands (Nat.add_assoc Y₁.ends Y₂.ends Y₃.ends),
        ← hom_mk_strands (Nat.add_assoc X₁.ends X₂.ends X₃.ends)]
      exact classOf_sound (TwoDeformation.tensor_assoc T₁ T₂ T₃))
    (leftUnitor_naturality := fun {X Y} f => by
      obtain ⟨T, rfl⟩ := Quotient.exists_rep f
      rw [rowLeftUnitor_eq, rowLeftUnitor_eq, eqToIso.hom, eqToIso.hom,
        ← hom_mk_strands (Nat.zero_add Y.ends), ← hom_mk_strands (Nat.zero_add X.ends)]
      exact classOf_sound (TwoDeformation.zero_tensor T))
    (rightUnitor_naturality := fun {X Y} f => by
      obtain ⟨T, rfl⟩ := Quotient.exists_rep f
      change Hom.mk (T.tensor (KirbyDiagram.id 0)) ≫ 𝟙 Y = 𝟙 X ≫ Hom.mk T
      rw [Category.comp_id, Category.id_comp]
      exact classOf_sound (TwoDeformation.tensor_zero T))
    (pentagon := fun W X Y Z => by
      simp only [rowAssociator_eq, eqToIso.hom]
      rw [eqToHom_tensorRows_id, id_tensorRows_eqToHom]
      simp)
    (triangle := fun X Y => by
      simp only [rowAssociator_eq, rowLeftUnitor_eq, rowRightUnitor_eq, eqToIso.hom]
      rw [eqToHom_tensorRows_id, id_tensorRows_eqToHom]
      simp)

end Rows

/-- Rows of ends with the classes of diagrams between them and with juxtaposition, in one
package. -/
@[instance_reducible] def bundle : Σ' (C : Type 1) (_ : Category.{0} C), MonoidalCategory C :=
  ⟨Row, rowCategory, rowMonoidal⟩

end KirbyTangleCat

/-- The category of Kirby tangles, as the package `Kirby.KirbyTangleCat.bundle`: its objects are
rows of `k` ends for `k ≥ 0`, its morphisms the classes of diagrams up to 2-deformation, composed
by stacking, and its tensor product is juxtaposition.  Sending a diagram to the embedded Kirby
tangle that it draws (`Kirby.drawFunctor`, `Kirby.drawFunctor_map_homMk`) is an isomorphism of
monoidal categories to the category of Kirby tangles in the cube, whose morphisms from `k` to `l`
ends are the embedded Kirby tangles from `E_k` to `E_l` up to 2-equivalence, and whose composition
and tensor product are the two juxtapositions: `Kirby.bijective_drawFunctor`.  The type is that of
the objects, the two instances after it being the other components of the package.

See more: bbrp-algebraic-presentation-4 p.32 -/
abbrev KirbyTangleCat : Type 1 :=
  KirbyTangleCat.bundle.1

namespace KirbyTangleCat

/-- The object with a given number of ends. -/
abbrev mk (a : ℕ) : KirbyTangleCat :=
  (⟨a⟩ : Row)

/-- The number of ends of an object. -/
abbrev ends (X : KirbyTangleCat) : ℕ :=
  Row.ends X

/-- The category of Kirby tangles: a morphism from `a` ends to `b` ends is a class of diagrams
with `a` bottom and `b` top ends up to 2-deformation, composition stacks the second morphism on
the first, and the identity is the class of parallel strands.  Sending a diagram to what it draws is
an equivalence with the category of Kirby tangles in the cube (`Kirby.isEquivalence_drawFunctor`):
by `Kirby.EmbeddedTangle.exists_hom_eq_iff_twoEquivalent` these classes are the embedded Kirby
tangles in the cube up to 2-equivalence, which isotopies, pushes of strands through the disks of
dotted circles, handle slides and cancelling pairs generate, and composition is their vertical
juxtaposition.

See more: bbrp-algebraic-presentation-4 p.32
See more: bbrp-algebraic-presentation-4 p.33 -/
instance category : Category KirbyTangleCat :=
  bundle.2.1

/-- The monoidal structure of juxtaposition: numbers of ends add, morphisms stand side by side
from left to right, and the unit is the empty row of ends. By
`Kirby.EmbeddedTangle.exists_hom_eq_iff_twoEquivalent` the tensor product of the morphisms of two
embedded Kirby tangles in the cube is the morphism of each Kirby tangle in which these stand side by
side.

See more: bbrp-algebraic-presentation-4 p.32 -/
instance monoidalCategory : MonoidalCategory KirbyTangleCat :=
  bundle.2.2

/-- The morphism presented by a diagram. -/
def homMk {a b : ℕ} (f : KirbyDiagram a b) : (KirbyTangleCat.mk a) ⟶ ⟨b⟩ :=
  Hom.mk f

theorem homMk_comp {a b c : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c) :
    homMk (f.comp g) = homMk f ≫ homMk g :=
  rfl

theorem homMk_id (a : ℕ) : homMk (KirbyDiagram.id a) = 𝟙 (KirbyTangleCat.mk a) :=
  rfl

theorem homMk_surjective {a b : ℕ} :
    Function.Surjective (homMk : KirbyDiagram a b → ((KirbyTangleCat.mk a) ⟶ ⟨b⟩)) :=
  Quotient.mk_surjective

theorem homMk_sound {a b : ℕ} {f g : KirbyDiagram a b} (h : KirbyDiagram.TwoDeformation f g) :
    homMk f = homMk g :=
  Quotient.sound h

theorem homMk_strands {a b : ℕ} (h : a = b) :
    homMk (KirbyDiagram.strands h) = eqToHom (congrArg KirbyTangleCat.mk h) := by
  subst h
  rfl

/-- Juxtaposition of classes of diagrams. -/
def tensorClass {X₁ Y₁ X₂ Y₂ : KirbyTangleCat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (KirbyTangleCat.mk (X₁.ends + X₂.ends)) ⟶ ⟨Y₁.ends + Y₂.ends⟩ :=
  tensorRows f g

open MonoidalCategory

theorem id_tensorClass_id (X Y : KirbyTangleCat) :
    tensorClass (𝟙 X) (𝟙 Y) = 𝟙 (KirbyTangleCat.mk (X.ends + Y.ends)) :=
  tensorRows_id X Y

theorem eqToHom_tensorHom_id {X Y : KirbyTangleCat} (h : X = Y) (Z : KirbyTangleCat) :
    (eqToHom h ⊗ₘ 𝟙 Z) = eqToHom (by rw [h]) := by
  subst h
  exact id_tensorClass_id _ _

theorem id_tensorHom_eqToHom {X Y : KirbyTangleCat} (h : X = Y) (Z : KirbyTangleCat) :
    (𝟙 Z ⊗ₘ eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  exact id_tensorClass_id _ _

theorem associator_eq (X Y Z : KirbyTangleCat) :
    α_ X Y Z = eqToIso (congrArg KirbyTangleCat.mk (Nat.add_assoc X.ends Y.ends Z.ends)) :=
  rfl

theorem leftUnitor_eq (X : KirbyTangleCat) :
    λ_ X = eqToIso (congrArg KirbyTangleCat.mk (Nat.zero_add X.ends)) :=
  rfl

theorem rightUnitor_eq (X : KirbyTangleCat) :
    ρ_ X = eqToIso (congrArg KirbyTangleCat.mk (Nat.add_zero X.ends)) :=
  rfl

theorem tensorHom_homMk {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
    (homMk f ⊗ₘ homMk g) = homMk (f.tensor g) :=
  rfl

/-- The braiding by crossings of bundles, the left bundle over the right one. -/
def crossingIso (X Y : KirbyTangleCat) : X ⊗ Y ≅ Y ⊗ X where
  hom := homMk (KirbyDiagram.crossing X.ends Y.ends)
  inv := homMk (KirbyDiagram.crossingInv X.ends Y.ends)
  hom_inv_id := homMk_sound (KirbyDiagram.TwoDeformation.crossing_inv _ _)
  inv_hom_id := homMk_sound (KirbyDiagram.TwoDeformation.inv_crossing _ _)

/-- Kirby tangles are braided by the crossings of bundles, the left bundle over the right one. -/
instance braidedCategory : BraidedCategory KirbyTangleCat where
  braiding := crossingIso
  braiding_naturality_right X {Y Z} f := by
    obtain ⟨T, rfl⟩ := homMk_surjective f
    exact homMk_sound (KirbyDiagram.TwoDeformation.crossing_natural (KirbyDiagram.id _) T)
  braiding_naturality_left {X Y} f Z := by
    obtain ⟨T, rfl⟩ := homMk_surjective f
    exact homMk_sound (KirbyDiagram.TwoDeformation.crossing_natural T (KirbyDiagram.id _))
  hexagon_forward X Y Z := by
    have h := homMk_sound (KirbyDiagram.TwoDeformation.crossing_add_right X.ends Y.ends Z.ends)
    simp only [homMk_comp, homMk_strands] at h
    rw [associator_eq, associator_eq, associator_eq]
    simp only [eqToIso.hom]
    rw [show (crossingIso X (Y ⊗ Z)).hom =
      homMk (KirbyDiagram.crossing X.ends (Y.ends + Z.ends)) from rfl, h]
    simp
    rfl
  hexagon_reverse X Y Z := by
    have h := homMk_sound (KirbyDiagram.TwoDeformation.crossing_add_left X.ends Y.ends Z.ends)
    simp only [homMk_comp, homMk_strands] at h
    rw [associator_eq, associator_eq, associator_eq]
    simp only [eqToIso.inv]
    rw [show (crossingIso (X ⊗ Y) Z).hom =
      homMk (KirbyDiagram.crossing (X.ends + Y.ends) Z.ends) from rfl, h]
    simp
    rfl

end KirbyTangleCat

end Kirby
