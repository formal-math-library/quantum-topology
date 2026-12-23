/-
The framed HOMFLY-PT skein category of tangles, after Blanchet.
-/
import Canon.TensorCat.FreeLinear
import Canon.Tangle.FramedRibbon
import Canon.TensorCat.GeneratedIdeal
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal

/-!
# The framed HOMFLY-PT skein category

The framed oriented tangles between sign words form the ribbon category `TangleB.FT`.  Its linear
extension, divided by the tensor ideal of three local relations (the crossing relation, the value
of a positive kink and the value of a trivial circle), is the framed HOMFLY-PT skein category.

* `Homfly.SkeinCategory k x v z δ`: the category, with its braiding and its duals.
* `Homfly.SkeinCategory.obj`, `Homfly.SkeinCategory.mk`: a sign word as an object, and the class
  of a tangle.
* `Homfly.SkeinCategory.twist`: its twist.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly

variable (k : Type w) [Field k]

/-- The sign word `u` as an object of the linear category on framed tangles. -/
abbrev wordObj (u : List Bool) : FreeLinear k FT := ⟨FT.of u⟩

/-- The trivial circle: a cup of an upward strand followed by the cap on the other side. -/
def circle : FT.of [] ⟶ FT.of [] :=
  (FT.strandPairing false).coevaluation' ≫ (FT.strandPairing' false).evaluation'

variable {k}

/-- The local relations of the framed HOMFLY-PT skein, on upward strands: the crossing relation
`x⁻¹ L₊ - x L₋ - z L₀`, a positive kink minus `x v⁻¹` times the straight strand, and a trivial
circle minus `δ` times the empty tangle.

Convention: `z δ = v⁻¹ - v` holds beside every strand, forced by the first two relations (closing a crossing), so where `z` is invertible the circle has there the value `(v⁻¹ - v)/z`. A sound generalisation with `x`, `v` units and `z`, `δ` scalars: Aiston–Morton's relations are the case `δ = (v⁻¹ - v)/z`, Blanchet's that case with `x = a`, `z = s - s⁻¹`, and Andersen–Ueno's `δ = [N]`, which is also defined at `s = ±1`, where `z = 0` and the quotient is not. The negative kink is inverse to the positive one, so its value `x⁻¹ v` follows.

See more: blanchet-hecke-algebras-modular p.3
See more: aiston-morton-idempotents-hecke p.4
See more: andersen-ueno-rt-from-cft p.9 -/
inductive SkeinRelator (x v : kˣ) (z δ : k) : ∀ {X Y : FreeLinear k FT}, (X ⟶ Y) → Prop
  | crossing : SkeinRelator x v z δ (X := wordObj k [false, false]) (Y := wordObj k [false, false])
      ((↑x⁻¹ : k) • FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).hom -
        (x : k) • FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).inv - z • 𝟙 _)
  | kink : SkeinRelator x v z δ (X := wordObj k [false]) (Y := wordObj k [false])
      (FreeLinear.single (FT.twist.hom.app (FT.of [false])) - ((x : k) * (↑v⁻¹ : k)) • 𝟙 _)
  | circle : SkeinRelator x v z δ (X := wordObj k []) (Y := wordObj k [])
      (FreeLinear.single Homfly.circle - δ • 𝟙 _)

variable (k) in
/-- The tensor ideal of the framed HOMFLY-PT relations: the smallest one with the three local
relations as members. -/
def skeinTensorIdeal (x v : kˣ) (z δ : k) : TensorIdeal k (FreeLinear k FT) :=
  TensorIdeal.generate fun _ _ => {f | SkeinRelator x v z δ f}

variable (k) in
/-- The framed HOMFLY-PT skein category over the field `k` with parameters `x`, `v`, `z`, `δ`.
An object is a sign word, standing for a row of framed points with parallel framings in the
interior of the disk, each with a sign; a morphism `u ⟶ w` is a linear combination of isotopy
classes of framed oriented tangles from `u` to `w`, taken modulo the local relations

* `x⁻¹ L₊ - x L₋ = z L₀` for a positive crossing, a negative crossing and the oriented smoothing,
* a positive kink is `x v⁻¹` times the straight strand (so a negative one is `x⁻¹ v` times it),
* a split trivial circle is `δ` times the empty tangle.

Local means: the relations generate a tensor ideal, so they may be applied with any tangles
below, above and on either side.  Composition stacks tangles and the tensor product puts them side
by side.

Blanchet's category is the case `(x, v, z, δ) = (a, v, s - s⁻¹, (v⁻¹ - v) / (s - s⁻¹))`, and the
`sl_N` specialisation of Andersen and Ueno is `(v⁻¹, s^(-N), s - s⁻¹, [N])`, defined also at
`s = ±1`, where `z = 0`.  Closing a crossing gives `z δ = v⁻¹ - v` on a strand, so for other values
every non-empty word is a zero object.  As in Turaev's Hecke category the objects are words; the
category of all framed point sets, with the relations applied in embedded cubes, is equivalent.

Convention: sign words for framed point sets, `false` for `+`, up; `k` is a field, as in the complex case. Blanchet's category is the case `x = a`, `z = s - s⁻¹`, `δ = (v⁻¹ - v)/z`; wider: `z`, `δ` are free, and `z` may be 0. Outside the source's domain, `z δ ≠ v⁻¹ - v`, all non-empty words are zero.

See more: blanchet-hecke-algebras-modular p.4
See more: blanchet-hecke-algebras-modular p.3
See more: andersen-ueno-rt-from-cft p.10 -/
def SkeinCategory (x v : kˣ) (z δ : k) : LinearMonoidalCat.{w, w, 0} k :=
  (skeinTensorIdeal k x v z δ).Quotient

namespace SkeinCategory

variable (x v : kˣ) (z δ : k)

/-- The braiding of the skein category: the class of the braiding of framed tangles, in which the
strands of the first word cross those of the second word positively.

See more: blanchet-hecke-algebras-modular p.4 -/
instance braidedCategory : BraidedCategory (SkeinCategory k x v z δ) :=
  inferInstanceAs (BraidedCategory (skeinTensorIdeal k x v z δ).Quotient)

/-- The duals of the skein category: the dual of a sign word is the reversed word of opposite
signs, with the classes of the nested caps and cups.

See more: blanchet-hecke-algebras-modular p.4 -/
instance rightRigidCategory : RightRigidCategory (SkeinCategory k x v z δ) :=
  (skeinTensorIdeal k x v z δ).quotientRightRigid

/-- A sign word as an object of the skein category: the row of its letters as framed points, with
`false` the sign `+`.

Convention: framed point sets stand in standard position along the real axis, framed along it and the vertical; the source's `-l̄` of a word is then the reversed word of opposite signs.

See more: blanchet-hecke-algebras-modular p.4 -/
def obj (u : List Bool) : SkeinCategory k x v z δ :=
  (skeinTensorIdeal k x v z δ).quotientFunctor.obj (wordObj k u)

/-- The class of a framed tangle in the skein category.

See more: blanchet-hecke-algebras-modular p.4 -/
def mk {u w : List Bool} (T : FT.of u ⟶ FT.of w) : obj x v z δ u ⟶ obj x v z δ w :=
  (skeinTensorIdeal k x v z δ).quotientFunctor.map (FreeLinear.single T)

/-- The twist of the skein category: on a sign word, the class of the full positive turn of all
its strands together with their framings.

See more: blanchet-hecke-algebras-modular p.4
Convention: the turn is the right-handed one, whose value on one strand is the positive kink, as in `TangleB.FT.twist`. -/
def twist : 𝟭 (SkeinCategory k x v z δ) ≅ 𝟭 (SkeinCategory k x v z δ) :=
  TensorIdeal.Quotient.natIsoId (skeinTensorIdeal k x v z δ) (FreeLinear.twist FT.twist)

end SkeinCategory

end Homfly

end
