/-
The presentation of the oriented two-dimensional bordism bicategory by generators and relations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph

/-!
# Generators and relations of the oriented bordism bicategory

The oriented two-dimensional bordism bicategory is presented, as a symmetric monoidal
bicategory, by two objects, the positive point `pt₊` and the negative point `pt₋`; two
1-morphisms, the elbows `ev : pt₊ ⊗ pt₋ → 1` and `coev : 1 → pt₊ ⊗ pt₋`; eight 2-morphisms,
four Morse generators and four cusp generators; and sixteen relations between composites of
these 2-morphisms.  No symmetry generator occurs.

## Main definitions

* `Bordism.BordTwoOrientedGen₁`, `Bordism.BordTwoOrientedGen₂`: the generating 1-morphisms and
  2-morphisms.
* `Bordism.IsOrientedMorseRelation`: the four 2D Morse relations.
* `Bordism.IsOrientedSwallowtailRelation`: the four swallowtail relations, under a cap and after
  a cup for each of the two points.
* `Bordism.IsOrientedCuspFlipRelation`: the four cusp flip relations, at a cup and at a cap
  for each of the two points.
* `Bordism.IsOrientedCuspInversionRelation`: the four cusp inversion relations.
* `Bordism.bordTwoOrientedComputad`: the presentation.

## Implementation notes

The elbows with `pt₋ ⊗ pt₊` in place of `pt₊ ⊗ pt₋` are not generators: they are the composites
of `ev` and `coev` with the symmetry `β`.  The two generating objects are the truth values,
`true` for the positive point and `false` for the negative point.  Every family indexed by a
sign `s` is written once, with `pt s` the point of sign `s` and `dual s` the point of the
opposite sign `!s`; the member at the negative point is the permuted variant of the member at
the positive point.

Sources and targets are binary sentences, so every composite is bracketed and carries its
structure 1-cells.  Sentences compose as functions do, and `p.append q` is the paragraph `q`
followed by the paragraph `p`.  A relation whose two sides cannot be joined without a coherence
isomorphism is imposed once for every coherence paragraph of the required source and target.
-/

open CategoryTheory CategoryTheory.Bicategory

namespace Bordism

namespace BordTwoOriented

/-- The point of sign `s`, as a binary word: the positive point `pt₊` for `s = true` and the
negative point `pt₋` for `s = false`.  The generating objects are the two truth values. -/
abbrev pt (s : Bool) : FreeMonoidalCategory (ULift.{1} Bool) :=
  .of ⟨s⟩

/-- The point of the sign opposite to `s`, as a binary word. -/
abbrev dual (s : Bool) : FreeMonoidalCategory (ULift.{1} Bool) :=
  .of ⟨!s⟩

/-- The positive point `pt₊`, as a binary word. -/
abbrev pos : FreeMonoidalCategory (ULift.{1} Bool) :=
  pt true

/-- The negative point `pt₋`, as a binary word. -/
abbrev neg : FreeMonoidalCategory (ULift.{1} Bool) :=
  pt false

end BordTwoOriented

open BordTwoOriented

/-- The two generating 1-morphisms of the presentation of the oriented bordism bicategory: the
oriented elbows `ev : pt₊ ⊗ pt₋ → 1` and `coev : 1 → pt₊ ⊗ pt₋`, with the positive point the
first factor in each.  The two elbows with `pt₋ ⊗ pt₊` in place of `pt₊ ⊗ pt₋` are not
generators.

See more: schommer-pries-thesis-2d-extended-tqft p.247
See more: schommer-pries-thesis-2d-extended-tqft p.249
Convention: of the four oriented elbows the two with source or target `pt₊ ⊗ pt₋` are kept. -/
inductive BordTwoOrientedGen₁ :
    FreeMonoidalCategory (ULift.{1} Bool) → FreeMonoidalCategory (ULift.{1} Bool) → Type 1
  | ev : BordTwoOrientedGen₁ (pos.tensor neg) .unit
  | coev : BordTwoOrientedGen₁ .unit (pos.tensor neg)

namespace BordTwoOriented

/-- The elbow `ev : pt₊ ⊗ pt₋ → 1`, as a binary sentence. -/
abbrev ev : BinarySentence BordTwoOrientedGen₁ (pos.tensor neg) .unit :=
  .word (.gen .ev)

/-- The elbow `coev : 1 → pt₊ ⊗ pt₋`, as a binary sentence. -/
abbrev coev : BinarySentence BordTwoOrientedGen₁ .unit (pos.tensor neg) :=
  .word (.gen .coev)

/-- The symmetry `β : pt₊ ⊗ pt₋ → pt₋ ⊗ pt₊`, as a binary sentence. -/
abbrev swapPos :
    BinarySentence BordTwoOrientedGen₁ (pos.tensor neg) (neg.tensor pos) :=
  .word (.sym (.braid pos neg))

/-- The symmetry `β : pt₋ ⊗ pt₊ → pt₊ ⊗ pt₋`, as a binary sentence. -/
abbrev swapNeg :
    BinarySentence BordTwoOrientedGen₁ (neg.tensor pos) (pos.tensor neg) :=
  .word (.sym (.braid neg pos))

/-- The elbow `pt s ⊗ dual s → 1` whose first factor is the point of sign `s`: the generator
`ev` for the positive point, and `ev ∘ β` for the negative point. -/
def cap : (s : Bool) →
    BinarySentence BordTwoOrientedGen₁ ((pt s).tensor (dual s)) .unit
  | true => ev
  | false => ev.comp swapNeg

/-- The elbow `1 → dual s ⊗ pt s` whose second factor is the point of sign `s`: `β ∘ coev` for
the positive point, and the generator `coev` for the negative point. -/
def cup : (s : Bool) →
    BinarySentence BordTwoOrientedGen₁ .unit ((dual s).tensor (pt s))
  | true => swapPos.comp coev
  | false => coev

/-- The elbow `1 → pt s ⊗ dual s` whose first factor is the point of sign `s`: the generator
`coev` for the positive point, and `β ∘ coev` for the negative point. -/
def cupRev : (s : Bool) →
    BinarySentence BordTwoOrientedGen₁ .unit ((pt s).tensor (dual s))
  | true => coev
  | false => swapPos.comp coev

/-- The elbow `dual s ⊗ pt s → 1` whose second factor is the point of sign `s`: `ev ∘ β` for the
positive point, and the generator `ev` for the negative point. -/
def capRev : (s : Bool) →
    BinarySentence BordTwoOrientedGen₁ ((dual s).tensor (pt s)) .unit
  | true => ev.comp swapNeg
  | false => ev

/-- The cup `id ⊗ cup s` on the last two of three points,
`pt s → pt s ⊗ 1 → pt s ⊗ (dual s ⊗ pt s) → (pt s ⊗ dual s) ⊗ pt s`. -/
abbrev lowerCup (s : Bool) :
    BinarySentence BordTwoOrientedGen₁ (pt s) (((pt s).tensor (dual s)).tensor (pt s)) :=
  (BinarySentence.word (.symInv (.assoc (pt s) (dual s) (pt s)))).comp <|
    ((BinarySentence.id (pt s)).tensor (cup s)).comp <| .word (.sym (.rightUnitor (pt s)))

/-- The zig-zag `(cap s ⊗ id) ∘ (id ⊗ cup s)` at the point of sign `s`, bracketed as
`pt s → pt s ⊗ 1 → pt s ⊗ (dual s ⊗ pt s) → (pt s ⊗ dual s) ⊗ pt s → 1 ⊗ pt s → pt s`: the cup
on the last two of three points followed by the cap on the first two. -/
abbrev zigzag (s : Bool) : BinarySentence BordTwoOrientedGen₁ (pt s) (pt s) :=
  (BinarySentence.word (.sym (.leftUnitor (pt s)))).comp <|
    ((cap s).tensor (.id (pt s))).comp (lowerCup s)

/-- The loop `β ∘ (coev ∘ ev) ∘ β` at `pt₋ ⊗ pt₊`: the loop `coev ∘ ev` at `pt₊ ⊗ pt₋` between
the two symmetries. -/
abbrev twistedLoop :
    BinarySentence BordTwoOrientedGen₁ (neg.tensor pos) (neg.tensor pos) :=
  swapPos.comp ((coev.comp ev).comp swapNeg)

/-- The loop at `pt s ⊗ dual s`, a cap followed by a cup: `coev ∘ ev` for the positive point and
`β ∘ (coev ∘ ev) ∘ β` for the negative point. -/
def loop : (s : Bool) →
    BinarySentence BordTwoOrientedGen₁ ((pt s).tensor (dual s)) ((pt s).tensor (dual s))
  | true => coev.comp ev
  | false => twistedLoop

/-- The loop at `dual s ⊗ pt s`, a cap followed by a cup: `β ∘ (coev ∘ ev) ∘ β` for the positive
point and `coev ∘ ev` for the negative point. -/
def loopRev : (s : Bool) →
    BinarySentence BordTwoOrientedGen₁ ((dual s).tensor (pt s)) ((dual s).tensor (pt s))
  | true => twistedLoop
  | false => coev.comp ev

/-- The cup `cupRev s ⊗ id` on the first two of three points, rebracketed:
`pt s → 1 ⊗ pt s → (pt s ⊗ dual s) ⊗ pt s → pt s ⊗ (dual s ⊗ pt s)`. -/
abbrev upperCup (s : Bool) :
    BinarySentence BordTwoOrientedGen₁ (pt s) ((pt s).tensor ((dual s).tensor (pt s))) :=
  (BinarySentence.word (.sym (.assoc (pt s) (dual s) (pt s)))).comp <|
    ((cupRev s).tensor (.id (pt s))).comp (.word (.symInv (.leftUnitor (pt s))))

/-- The cap `cap s ⊗ id` on the first two of three points,
`(pt s ⊗ dual s) ⊗ pt s → 1 ⊗ pt s → pt s`. -/
abbrev lowerCap (s : Bool) :
    BinarySentence BordTwoOrientedGen₁ (((pt s).tensor (dual s)).tensor (pt s)) (pt s) :=
  (BinarySentence.word (.sym (.leftUnitor (pt s)))).comp ((cap s).tensor (.id (pt s)))

/-- The cap `id ⊗ capRev s` on the last two of three points,
`(pt s ⊗ dual s) ⊗ pt s → pt s ⊗ (dual s ⊗ pt s) → pt s ⊗ 1 → pt s`. -/
abbrev upperCap (s : Bool) :
    BinarySentence BordTwoOrientedGen₁ (((pt s).tensor (dual s)).tensor (pt s)) (pt s) :=
  (BinarySentence.word (.symInv (.rightUnitor (pt s)))).comp <|
    ((BinarySentence.id (pt s)).tensor (capRev s)).comp <|
    .word (.sym (.assoc (pt s) (dual s) (pt s)))

/-- The 1-morphism `h` on the last two of three points, followed by the rebracketing:
`pt s ⊗ (dual s ⊗ pt s) → pt s ⊗ (dual s ⊗ pt s) → (pt s ⊗ dual s) ⊗ pt s`. -/
abbrev lastSlot (s : Bool)
    (h : BinarySentence BordTwoOrientedGen₁ ((dual s).tensor (pt s)) ((dual s).tensor (pt s))) :
    BinarySentence BordTwoOrientedGen₁ ((pt s).tensor ((dual s).tensor (pt s)))
      (((pt s).tensor (dual s)).tensor (pt s)) :=
  (BinarySentence.word (.symInv (.assoc (pt s) (dual s) (pt s)))).comp
    ((BinarySentence.id (pt s)).tensor h)

/-- The 1-morphism `h` on the last two of three points, between the two rebracketings:
`(pt s ⊗ dual s) ⊗ pt s → pt s ⊗ (dual s ⊗ pt s) → (pt s ⊗ dual s) ⊗ pt s`. -/
abbrev onLast (s : Bool)
    (h : BinarySentence BordTwoOrientedGen₁ ((dual s).tensor (pt s)) ((dual s).tensor (pt s))) :
    BinarySentence BordTwoOrientedGen₁ (((pt s).tensor (dual s)).tensor (pt s))
      (((pt s).tensor (dual s)).tensor (pt s)) :=
  (lastSlot s h).comp (.word (.sym (.assoc (pt s) (dual s) (pt s))))

end BordTwoOriented

/-- The eight generating 2-morphisms of the presentation of the oriented bordism bicategory,
between binary sentences in the two elbows `ev : pt₊ ⊗ pt₋ → 1` and `coev : 1 → pt₊ ⊗ pt₋`.
For a sign `s` write `zigzag s : pt s → pt s` for the zig-zag `(cap s ⊗ id) ∘ (id ⊗ cup s)` at
the point of sign `s`, where `cap s : pt s ⊗ dual s → 1` and `cup s : 1 → dual s ⊗ pt s` are
the elbows `ev`, `coev`, composed with the symmetry `β` where the signs require it.  The
generators are

* four Morse generators: `birth : id₁ ⇒ ev ∘ coev`, `death : ev ∘ coev ⇒ id₁`,
  `saddle : coev ∘ ev ⇒ id` and `cosaddle : id ⇒ coev ∘ ev`, the last two at `pt₊ ⊗ pt₋`;
* four cusp generators: `cusp s : zigzag s ⇒ id` and `cuspInv s : id ⇒ zigzag s` at the point
  of sign `s`, for the two signs; the pair at the negative point is the permuted variant of the
  pair at the positive point.

There is no symmetry generator.

See more: schommer-pries-thesis-2d-extended-tqft p.249
See more: schommer-pries-thesis-2d-extended-tqft p.266
See more: schommer-pries-thesis-2d-extended-tqft p.248
Convention: the generators are the ones that the text names: the four Morse generators between the elbows `ev` and `coev`, and four cusp generators, two at each point, the pair at the negative point being the permuted variant; the zig-zag is bracketed `ℓ ∘ (cap s ⊗ id) ∘ a⁻¹ ∘ (id ⊗ cup s) ∘ r`, with `cap pos = ev`, `cap neg = ev ∘ β`, `cup pos = β ∘ coev`, `cup neg = coev`. -/
inductive BordTwoOrientedGen₂ : {a b : FreeMonoidalCategory (ULift.{1} Bool)} →
    BinarySentence BordTwoOrientedGen₁ a b → BinarySentence BordTwoOrientedGen₁ a b → Type 1
  | birth : BordTwoOrientedGen₂ (.id .unit) (ev.comp coev)
  | death : BordTwoOrientedGen₂ (ev.comp coev) (.id .unit)
  | saddle : BordTwoOrientedGen₂ (coev.comp ev) (.id (pos.tensor neg))
  | cosaddle : BordTwoOrientedGen₂ (.id (pos.tensor neg)) (coev.comp ev)
  | cusp (s : Bool) : BordTwoOrientedGen₂ (zigzag s) (.id (pt s))
  | cuspInv (s : Bool) : BordTwoOrientedGen₂ (.id (pt s)) (zigzag s)

namespace BordTwoOriented

/-- The paragraph whose only atom is the generating 2-morphism `e` of the oriented
presentation. -/
abbrev gen {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} (e : BordTwoOrientedGen₂ f g) :
    Paragraph @BordTwoOrientedGen₂ f g :=
  .ofGen e

/-- The saddle at `pt₋ ⊗ pt₊`, from `β ∘ (coev ∘ ev) ∘ β` to the identity: the saddle generator
between the two symmetries, followed by the inverse of the syllepsis `id ⇒ β ∘ β`. -/
abbrev twistedSaddle :
    Paragraph @BordTwoOrientedGen₂ twistedLoop (.id (neg.tensor pos)) :=
  (Paragraph.ofSymInv (.syllepsis neg pos)).append <|
    (Paragraph.whiskerLeft swapPos (.ofSym (.leftUnitComp swapNeg))).append <|
    .whiskerLeft swapPos ((gen .saddle).whiskerRight swapNeg)

/-- The cosaddle at `pt₋ ⊗ pt₊`, from the identity to `β ∘ (coev ∘ ev) ∘ β`: the syllepsis
`id ⇒ β ∘ β` followed by the cosaddle generator between the two symmetries. -/
abbrev twistedCosaddle :
    Paragraph @BordTwoOrientedGen₂ (.id (neg.tensor pos)) twistedLoop :=
  (Paragraph.whiskerLeft swapPos ((gen .cosaddle).whiskerRight swapNeg)).append <|
    (Paragraph.whiskerLeft swapPos (.ofSymInv (.leftUnitComp swapNeg))).append <|
    .ofSym (.syllepsis neg pos)

/-- The cosaddle `id ⇒ loop s` at `pt s ⊗ dual s`: the generator for the positive point, the
cosaddle between two symmetries for the negative point. -/
def cosaddleAt : (s : Bool) →
    Paragraph @BordTwoOrientedGen₂ (.id ((pt s).tensor (dual s))) (loop s)
  | true => gen .cosaddle
  | false => twistedCosaddle

/-- The saddle `loopRev s ⇒ id` at `dual s ⊗ pt s`: the saddle between two symmetries for the
positive point, the generator for the negative point. -/
def saddleRevAt : (s : Bool) →
    Paragraph @BordTwoOrientedGen₂ (loopRev s) (.id ((dual s).tensor (pt s)))
  | true => twistedSaddle
  | false => gen .saddle

end BordTwoOriented

/-- The 2D Morse relations of the presentation of the oriented bordism bicategory, between
paragraphs in its generating 2-morphisms.  They make the Morse generators the units and counits
of two adjunctions between the elbows `ev : pt₊ ⊗ pt₋ → 1` and `coev : 1 → pt₊ ⊗ pt₋`:

* a birth followed by a saddle is the identity of `coev` (`birthSaddle`) and of `ev`
  (`saddleBirth`): the triangle identities for the unit `birth : id₁ ⇒ ev ∘ coev` and the counit
  `saddle : coev ∘ ev ⇒ id`;
* a cosaddle followed by a death is the identity of `ev` (`cosaddleDeath`) and of `coev`
  (`deathCosaddle`): the triangle identities for the unit `cosaddle : id ⇒ coev ∘ ev` and the
  counit `death : ev ∘ coev ⇒ id₁`.

Each composite is written with the unitors and the associator of the composition of 1-morphisms
which it requires.

See more: schommer-pries-thesis-2d-extended-tqft p.266
See more: schommer-pries-thesis-2d-extended-tqft p.249
Convention: the 2D Morse relations, the first of the four families named in the text; the other three are `Bordism.IsOrientedSwallowtailRelation`, `Bordism.IsOrientedCuspFlipRelation` and `Bordism.IsOrientedCuspInversionRelation`.  The relation drawn and its permuted variants are the four triangle identities of the Morse generators of `Bordism.BordTwoOrientedGen₂`.  `Bordism.bordTwoOrientedComputad` imposes all four families. -/
inductive IsOrientedMorseRelation : {a b : FreeMonoidalCategory (ULift.{1} Bool)} →
    {f g : BinarySentence BordTwoOrientedGen₁ a b} →
    Paragraph @BordTwoOrientedGen₂ f g → Paragraph @BordTwoOrientedGen₂ f g → Prop
  | birthSaddle : IsOrientedMorseRelation
      ((Paragraph.ofSym (.leftUnitComp coev)).append <|
        ((gen .saddle).whiskerRight coev).append <|
        (Paragraph.ofSymInv (.assocComp coev ev coev)).append <|
        (Paragraph.whiskerLeft coev (gen .birth)).append <|
        .ofSymInv (.rightUnitComp coev))
      (.idCell coev)
  | saddleBirth : IsOrientedMorseRelation
      ((Paragraph.ofSym (.rightUnitComp ev)).append <|
        (Paragraph.whiskerLeft ev (gen .saddle)).append <|
        (Paragraph.ofSym (.assocComp ev coev ev)).append <|
        ((gen .birth).whiskerRight ev).append <|
        .ofSymInv (.leftUnitComp ev))
      (.idCell ev)
  | cosaddleDeath : IsOrientedMorseRelation
      ((Paragraph.ofSym (.leftUnitComp ev)).append <|
        ((gen .death).whiskerRight ev).append <|
        (Paragraph.ofSymInv (.assocComp ev coev ev)).append <|
        (Paragraph.whiskerLeft ev (gen .cosaddle)).append <|
        .ofSymInv (.rightUnitComp ev))
      (.idCell ev)
  | deathCosaddle : IsOrientedMorseRelation
      ((Paragraph.ofSym (.rightUnitComp coev)).append <|
        (Paragraph.whiskerLeft coev (gen .death)).append <|
        (Paragraph.ofSym (.assocComp coev ev coev)).append <|
        ((gen .cosaddle).whiskerRight coev).append <|
        .ofSymInv (.leftUnitComp coev))
      (.idCell coev)

/-- The swallowtail relations of the presentation of the oriented bordism bicategory, between
paragraphs in its generating 2-morphisms: one for each sign `s` and each of the two elbows at
the point of sign `s`, the cap `cap s : pt s ⊗ dual s → 1` and the cup
`cup s : 1 → dual s ⊗ pt s`.  With `zigzag s` the zig-zag of these two elbows, the source of the
generator `cusp s` and the target of the generator `cuspInv s`:

* `cap s`: under the cap, the inverse cusp `cuspInv (!s)` on the second point followed by the
  cusp `cusp s` on the first point is the identity of `cap s ∘ (id ⊗ id)`;
* `cup s`: after the cup, the inverse cusp `cuspInv (!s)` on the first point followed by the
  cusp `cusp s` on the second point is the identity of `(id ⊗ id) ∘ cup s`.

The two cusps are joined by a coherence paragraph `φ`, in which no generator occurs: it
exchanges the zig-zag at the opposite point on one factor for the zig-zag at the point of sign
`s` on the other.  The relation is imposed for every coherence paragraph of the source and target
shown.

See more: schommer-pries-thesis-2d-extended-tqft p.266
See more: schommer-pries-thesis-2d-extended-tqft p.249
Convention: the swallowtail relations, the second of the four families named in the text (the others: `Bordism.IsOrientedMorseRelation`, `Bordism.IsOrientedCuspFlipRelation`, `Bordism.IsOrientedCuspInversionRelation`).  Implicit coherence cells are resolved by imposing a relation for every coherence paragraph.  The relations are written for the cusp generators of `Bordism.BordTwoOrientedGen₂`; the relations at the negative point are the permuted variants of those at the positive point.  `Bordism.bordTwoOrientedComputad` imposes all four families. -/
inductive IsOrientedSwallowtailRelation : {a b : FreeMonoidalCategory (ULift.{1} Bool)} →
    {f g : BinarySentence BordTwoOrientedGen₁ a b} →
    Paragraph @BordTwoOrientedGen₂ f g → Paragraph @BordTwoOrientedGen₂ f g → Prop
  | cap (s : Bool)
      (φ : Paragraph @BordTwoOrientedGen₂
        ((cap s).comp ((BinarySentence.id (pt s)).tensor (zigzag (!s))))
        ((cap s).comp ((zigzag s).tensor (.id (dual s))))) (hφ : φ.IsCoherence) :
      IsOrientedSwallowtailRelation
        ((Paragraph.whiskerLeft (cap s) ((gen (.cusp s)).tensor (.idCell (.id (dual s))))).append <|
          φ.append <|
          .whiskerLeft (cap s) (.tensor (.idCell (.id (pt s))) (gen (.cuspInv (!s)))))
        (.idCell ((cap s).comp ((BinarySentence.id (pt s)).tensor (.id (dual s)))))
  | cup (s : Bool)
      (φ : Paragraph @BordTwoOrientedGen₂
        (((zigzag (!s)).tensor (.id (pt s))).comp (cup s))
        (((BinarySentence.id (dual s)).tensor (zigzag s)).comp (cup s))) (hφ : φ.IsCoherence) :
      IsOrientedSwallowtailRelation
        ((Paragraph.whiskerRight (.tensor (.idCell (.id (dual s))) (gen (.cusp s)))
            (cup s)).append <|
          φ.append <|
          .whiskerRight ((gen (.cuspInv (!s))).tensor (.idCell (.id (pt s)))) (cup s))
        (.idCell (((BinarySentence.id (dual s)).tensor (.id (pt s))).comp (cup s)))

/-- The cusp flip relations of the presentation of the oriented bordism bicategory, between
paragraphs in its generating 2-morphisms: one for each sign `s` and each of the two kinds of
fold, a cup and a cap.

* `cup s` relates 2-morphisms between the 1-morphisms `pt s → (pt s ⊗ dual s) ⊗ pt s` given by a
  cup on the last two of three points and by a cup on the first two;
* `cap s` relates 2-morphisms between the 1-morphisms `(pt s ⊗ dual s) ⊗ pt s → pt s` given by a
  cap on the last two of three points and by a cap on the first two.

Each of them says that a cosaddle at `pt s ⊗ dual s` followed by the cusp `cusp s` is the
inverse cusp `cuspInv s` followed by a saddle at `dual s ⊗ pt s`.

The saddles and cosaddles at `pt₋ ⊗ pt₊` are the composites of the saddle and cosaddle
generators with the symmetry `β` and the syllepsis.  The two sides of each relation are joined by
coherence paragraphs `φ`, `ψ`, in which no generator occurs; the relation is imposed for every
coherence paragraph of the source and target shown.

In the normal form `y₁ = x₁³ ± x₁ x₀ ± x₁² x₂` of a cusp flip in the source (Proposition 1.24),
the first sign tells a cup from a cap, and the second sign is the direction of the path, which
reversing the time `y₁` exchanges.  So there are two kinds of cusp flip, at a cup and at a cap,
and each kind gives one relation at each of the two points.

See more: schommer-pries-thesis-2d-extended-tqft p.266
See more: schommer-pries-thesis-2d-extended-tqft p.249
Convention: the cusp flip relations, the third of the four families named in the text: one for each kind of cusp flip (Proposition 1.24), at a cup and at a cap, at each of the two points.  Implicit coherence cells are resolved by imposing a relation for every coherence paragraph.  The two kinds are told apart by the first sign of the normal form `y₁ = x₁³ ± x₁ x₀ ± x₁² x₂`, and the second sign is the direction of time; the relations at the two points are the permuted variants.  The other families are `Bordism.IsOrientedMorseRelation`, `Bordism.IsOrientedSwallowtailRelation` and `Bordism.IsOrientedCuspInversionRelation`, and `Bordism.bordTwoOrientedComputad` imposes all four. -/
inductive IsOrientedCuspFlipRelation : {a b : FreeMonoidalCategory (ULift.{1} Bool)} →
    {f g : BinarySentence BordTwoOrientedGen₁ a b} →
    Paragraph @BordTwoOrientedGen₂ f g → Paragraph @BordTwoOrientedGen₂ f g → Prop
  | cup (s : Bool)
      (φ : Paragraph @BordTwoOrientedGen₂
        ((((loop s).tensor (.id (pt s))).comp (lowerCup s)).comp (.id (pt s)))
        (((lastSlot s (.id ((dual s).tensor (pt s)))).comp (upperCup s)).comp (zigzag s)))
      (ψ : Paragraph @BordTwoOrientedGen₂
        ((((BinarySentence.id ((pt s).tensor (dual s))).tensor (.id (pt s))).comp
          (lowerCup s)).comp (zigzag s))
        (((lastSlot s (loopRev s)).comp (upperCup s)).comp (.id (pt s))))
      (hφ : φ.IsCoherence) (hψ : ψ.IsCoherence) :
      IsOrientedCuspFlipRelation
        ((Paragraph.whiskerLeft _ (gen (.cusp s))).append <| φ.append <|
          .whiskerRight
            (.whiskerRight ((cosaddleAt s).tensor (.idCell (.id (pt s)))) (lowerCup s)) _)
        ((Paragraph.whiskerRight (.whiskerRight
            (.whiskerLeft _ (.tensor (.idCell (.id (pt s))) (saddleRevAt s))) (upperCup s))
            _).append <|
          ψ.append <| .whiskerLeft _ (gen (.cuspInv s)))
  | cap (s : Bool)
      (φ : Paragraph @BordTwoOrientedGen₂
        ((BinarySentence.id (pt s)).comp
          ((upperCap s).comp ((loop s).tensor (.id (pt s)))))
        ((zigzag s).comp ((lowerCap s).comp (onLast s (.id ((dual s).tensor (pt s)))))))
      (ψ : Paragraph @BordTwoOrientedGen₂
        ((zigzag s).comp ((upperCap s).comp
          ((BinarySentence.id ((pt s).tensor (dual s))).tensor (.id (pt s)))))
        ((BinarySentence.id (pt s)).comp ((lowerCap s).comp (onLast s (loopRev s)))))
      (hφ : φ.IsCoherence) (hψ : ψ.IsCoherence) :
      IsOrientedCuspFlipRelation
        ((Paragraph.whiskerRight (gen (.cusp s)) _).append <| φ.append <|
          .whiskerLeft _
            (.whiskerLeft (upperCap s) ((cosaddleAt s).tensor (.idCell (.id (pt s))))))
        ((Paragraph.whiskerLeft _ (.whiskerLeft (lowerCap s) (.whiskerRight
            (.whiskerLeft _ (.tensor (.idCell (.id (pt s))) (saddleRevAt s))) _))).append <|
          ψ.append <| .whiskerRight (gen (.cuspInv s)) _)

/-- The cusp inversion relations of the presentation of the oriented bordism bicategory, between
paragraphs in its generating 2-morphisms: at the point of each sign `s`, the cusp generator
`cusp s : zigzag s ⇒ id` and the generator `cuspInv s : id ⇒ zigzag s` in the opposite direction
are inverse to each other.

* `cuspInv s`: the inverse cusp followed by the cusp is the identity of the identity 1-morphism
  of `pt s`;
* `invCusp s`: the cusp followed by the inverse cusp is the identity of the zig-zag `zigzag s`.

See more: schommer-pries-thesis-2d-extended-tqft p.266
See more: schommer-pries-thesis-2d-extended-tqft p.249
Convention: the cusp inversion relations, the last of the four families named in the text; the other three are `Bordism.IsOrientedMorseRelation`, `Bordism.IsOrientedSwallowtailRelation` and `Bordism.IsOrientedCuspFlipRelation`.  The two relations drawn are imposed at each of the two points, so that each of the two pairs of cusp generators of `Bordism.BordTwoOrientedGen₂` is a pair of inverses.  `Bordism.bordTwoOrientedComputad` imposes all four families. -/
inductive IsOrientedCuspInversionRelation : {a b : FreeMonoidalCategory (ULift.{1} Bool)} →
    {f g : BinarySentence BordTwoOrientedGen₁ a b} →
    Paragraph @BordTwoOrientedGen₂ f g → Paragraph @BordTwoOrientedGen₂ f g → Prop
  | cuspInv (s : Bool) : IsOrientedCuspInversionRelation
      ((gen (.cusp s)).append (gen (.cuspInv s))) (.idCell (.id (pt s)))
  | invCusp (s : Bool) : IsOrientedCuspInversionRelation
      ((gen (.cuspInv s)).append (gen (.cusp s))) (.idCell (zigzag s))

/-- The sixteen relations of the presentation of the oriented bordism bicategory: the four 2D
Morse relations, the four swallowtail relations, the four cusp flip relations and the four cusp
inversion relations. -/
def BordTwoOrientedRel {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} (p q : Paragraph @BordTwoOrientedGen₂ f g) :
    Prop :=
  IsOrientedMorseRelation p q ∨ IsOrientedSwallowtailRelation p q ∨
    IsOrientedCuspFlipRelation p q ∨ IsOrientedCuspInversionRelation p q

/-- The oriented 2D bordism computad: the generators and relations of Figure 3.13, for the
oriented bordism bicategory as a symmetric monoidal bicategory.  It has two generating objects,
the positive point and the negative point; two generating 1-morphisms, the elbows
`ev : pt₊ ⊗ pt₋ → 1` and `coev : 1 → pt₊ ⊗ pt₋`; the eight generating 2-morphisms
`BordTwoOrientedGen₂`, namely four Morse generators and four cusp generators, with no symmetry
generator; and sixteen relations between paragraphs in them, namely the four 2D Morse relations
`IsOrientedMorseRelation`, the four swallowtail relations `IsOrientedSwallowtailRelation`, the
four cusp flip relations `IsOrientedCuspFlipRelation` and the four cusp inversion relations
`IsOrientedCuspInversionRelation`.  A relation whose two sides are joined by coherence cells is
counted once, and is imposed for every coherence paragraph which joins them.

See more: schommer-pries-thesis-2d-extended-tqft p.249
See more: schommer-pries-thesis-2d-extended-tqft p.248
See more: schommer-pries-thesis-2d-extended-tqft p.266
Convention: a computad with its relations is a `SymmetricMonoidalPresentation`; the two generating objects are the truth values, `true` for the positive point `pt₊` and `false` for the negative point `pt₋`. -/
def bordTwoOrientedComputad : SymmetricMonoidalPresentation.{1} where
  gen₀ := ULift.{1} Bool
  gen₁ := BordTwoOrientedGen₁
  gen₂ := @BordTwoOrientedGen₂
  rel := @BordTwoOrientedRel

end Bordism
