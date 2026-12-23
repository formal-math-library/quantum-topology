/-
The presentation of the unoriented two-dimensional bordism bicategory by generators and relations.
-/
import Canon.Geometry.Manifold.Bordism.Structured
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph

/-!
# Generators and relations of the unoriented bordism bicategory `Bord₂`

The unoriented two-dimensional bordism bicategory is presented, as a symmetric monoidal
bicategory, by one object, the point `pt`; two 1-morphisms, the right elbow `R : 1 → pt ⊗ pt` and
the left elbow `L : pt ⊗ pt → 1`; ten 2-morphisms; and seventeen relations between composites of
these 2-morphisms.

## Main definitions

* `Bordism.BordTwoUnorientedGen₂`: the ten generating 2-morphisms: four Morse generators, four
  cusp generators and two symmetry generators.
* `Bordism.IsMorseCuspRelation`, `Bordism.IsSymmetryGeneratorRelation`: the seventeen relations,
  twelve without and five with symmetry generators.
* `Bordism.bordTwoUnorientedComputad`: the presentation.

## Implementation notes

The generating object and the two elbows are those of `Bordism.BordTwoGen₁`, where the
constructor `BordTwoGen₁.left` is the elbow `1 → pt ⊗ pt` and `BordTwoGen₁.right` is the elbow
`pt ⊗ pt → 1`.

Sources and targets are binary sentences, so every composite is bracketed and carries its
structure 1-cells.  Sentences compose as functions do, and `p.append q` is the paragraph `q`
followed by the paragraph `p`.  A relation whose two sides cannot be joined without a coherence
isomorphism is imposed once for every coherence paragraph of the required source and target.
-/

open CategoryTheory CategoryTheory.Bicategory

namespace Bordism

namespace BordTwo

variable {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{2}},
  BinarySentence BordTwoGen₁ a b → BinarySentence BordTwoGen₁ a b → Type 1}

/-- The point, the generating object of `Bord₂`, as a binary word. -/
abbrev pt : FreeMonoidalCategory PUnit.{2} := .of PUnit.unit

/-- The right elbow `R : 1 → pt ⊗ pt`, as a binary sentence. -/
abbrev rightElbow : BinarySentence BordTwoGen₁ .unit (pt.tensor pt) := .word (.gen .left)

/-- The left elbow `L : pt ⊗ pt → 1`, as a binary sentence. -/
abbrev leftElbow : BinarySentence BordTwoGen₁ (pt.tensor pt) .unit := .word (.gen .right)

/-- The symmetry `β` of `pt ⊗ pt`, as a binary sentence. -/
abbrev swap : BinarySentence BordTwoGen₁ (pt.tensor pt) (pt.tensor pt) :=
  .word (.sym (.braid pt pt))

/-- The zig-zag `z₁ = (L ⊗ id) ∘ (id ⊗ R)` of the two elbows, bracketed as
`pt → pt ⊗ 1 → pt ⊗ (pt ⊗ pt) → (pt ⊗ pt) ⊗ pt → 1 ⊗ pt → pt`. -/
abbrev zigzagOne : BinarySentence BordTwoGen₁ pt pt :=
  (BinarySentence.word (.sym (.leftUnitor pt))).comp <| (leftElbow.tensor (.id pt)).comp <|
    (BinarySentence.word (.symInv (.assoc pt pt pt))).comp <|
    ((BinarySentence.id pt).tensor rightElbow).comp <| .word (.sym (.rightUnitor pt))

/-- The zig-zag `z₂ = (id ⊗ L) ∘ (R ⊗ id)` of the two elbows, bracketed as
`pt → 1 ⊗ pt → (pt ⊗ pt) ⊗ pt → pt ⊗ (pt ⊗ pt) → pt ⊗ 1 → pt`. -/
abbrev zigzagTwo : BinarySentence BordTwoGen₁ pt pt :=
  (BinarySentence.word (.symInv (.rightUnitor pt))).comp <|
    ((BinarySentence.id pt).tensor leftElbow).comp <|
    (BinarySentence.word (.sym (.assoc pt pt pt))).comp <|
    (rightElbow.tensor (.id pt)).comp <| .word (.symInv (.leftUnitor pt))

/-- The cup `id ⊗ R` on the last two of three points,
`pt → pt ⊗ 1 → pt ⊗ (pt ⊗ pt) → (pt ⊗ pt) ⊗ pt`. -/
abbrev lowerCup : BinarySentence BordTwoGen₁ pt ((pt.tensor pt).tensor pt) :=
  (BinarySentence.word (.symInv (.assoc pt pt pt))).comp <|
    ((BinarySentence.id pt).tensor rightElbow).comp <| .word (.sym (.rightUnitor pt))

/-- The cup `R ⊗ id` on the first two of three points, rebracketed:
`pt → 1 ⊗ pt → (pt ⊗ pt) ⊗ pt → pt ⊗ (pt ⊗ pt)`. -/
abbrev upperCup : BinarySentence BordTwoGen₁ pt (pt.tensor (pt.tensor pt)) :=
  (BinarySentence.word (.sym (.assoc pt pt pt))).comp <|
    (rightElbow.tensor (.id pt)).comp (.word (.symInv (.leftUnitor pt)))

/-- The cap `L ⊗ id` on the first two of three points, `(pt ⊗ pt) ⊗ pt → 1 ⊗ pt → pt`. -/
abbrev lowerCap : BinarySentence BordTwoGen₁ ((pt.tensor pt).tensor pt) pt :=
  (BinarySentence.word (.sym (.leftUnitor pt))).comp (leftElbow.tensor (.id pt))

/-- The cap `id ⊗ L` on the last two of three points,
`(pt ⊗ pt) ⊗ pt → pt ⊗ (pt ⊗ pt) → pt ⊗ 1 → pt`. -/
abbrev upperCap : BinarySentence BordTwoGen₁ ((pt.tensor pt).tensor pt) pt :=
  (BinarySentence.word (.symInv (.rightUnitor pt))).comp <|
    ((BinarySentence.id pt).tensor leftElbow).comp <| .word (.sym (.assoc pt pt pt))

/-- The 1-morphism `h` on the last two of three points, followed by the rebracketing:
`pt ⊗ (pt ⊗ pt) → pt ⊗ (pt ⊗ pt) → (pt ⊗ pt) ⊗ pt`. -/
abbrev lastSlot (h : BinarySentence BordTwoGen₁ (pt.tensor pt) (pt.tensor pt)) :
    BinarySentence BordTwoGen₁ (pt.tensor (pt.tensor pt)) ((pt.tensor pt).tensor pt) :=
  (BinarySentence.word (.symInv (.assoc pt pt pt))).comp ((BinarySentence.id pt).tensor h)

/-- The 1-morphism `h` on the last two of three points, between the two rebracketings:
`(pt ⊗ pt) ⊗ pt → pt ⊗ (pt ⊗ pt) → (pt ⊗ pt) ⊗ pt`. -/
abbrev onLast (h : BinarySentence BordTwoGen₁ (pt.tensor pt) (pt.tensor pt)) :
    BinarySentence BordTwoGen₁ ((pt.tensor pt).tensor pt) ((pt.tensor pt).tensor pt) :=
  (lastSlot h).comp (.word (.sym (.assoc pt pt pt)))

/-- The zig-zag `z₁` with both elbows twisted by the symmetry, `(L ∘ β ⊗ id) ∘ (id ⊗ β ∘ R)`,
bracketed as `z₁`. -/
abbrev zigzagOneTwisted : BinarySentence BordTwoGen₁ pt pt :=
  (BinarySentence.word (.sym (.leftUnitor pt))).comp <|
    ((leftElbow.comp swap).tensor (.id pt)).comp <|
    (BinarySentence.word (.symInv (.assoc pt pt pt))).comp <|
    ((BinarySentence.id pt).tensor (swap.comp rightElbow)).comp <| .word (.sym (.rightUnitor pt))

/-- The paragraph `(q ⊗ id) ∘ (id ⊗ p)` from the twisted zig-zag to `z₁`, for paragraphs `q` from
`L ∘ β` to `L` and `p` from `β ∘ R` to `R`. -/
abbrev zigzagOneUntwist (q : Paragraph G₂ (leftElbow.comp swap) leftElbow)
    (p : Paragraph G₂ (swap.comp rightElbow) rightElbow) :
    Paragraph G₂ zigzagOneTwisted zigzagOne :=
  .whiskerLeft _ (.hcomp (q.tensor (.idCell (.id pt)))
    (.whiskerLeft _ (.whiskerRight (.tensor (.idCell (.id pt)) p) _)))

end BordTwo

open BordTwo

/-- The ten generating 2-morphisms of the presentation of the unoriented bordism bicategory
`Bord₂`, between binary sentences in the two elbows.  Write `R : 1 → pt ⊗ pt` for the right
elbow, `L : pt ⊗ pt → 1` for the left elbow, `β` for the symmetry of `pt ⊗ pt`, and
`z₁ = (L ⊗ id) ∘ (id ⊗ R)`, `z₂ = (id ⊗ L) ∘ (R ⊗ id)` for the two zig-zags `pt → pt`.  The
generators are

* four Morse generators: `birth : id₁ ⇒ L ∘ R`, `death : L ∘ R ⇒ id₁`,
  `saddle : R ∘ L ⇒ id` and `cosaddle : id ⇒ R ∘ L`, the last two at `pt ⊗ pt`;
* four cusp generators: `cusp₁ : z₁ ⇒ id`, `cusp₁Inv : id ⇒ z₁`, `cusp₂ : z₂ ⇒ id` and
  `cusp₂Inv : id ⇒ z₂`, at `pt`;
* two symmetry generators: `symmetryR : β ∘ R ⇒ R` and `symmetryL : L ∘ β ⇒ L`.

See more: schommer-pries-thesis-2d-extended-tqft p.232
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.234
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.234
Convention: the left symmetry generator points `L ∘ β ⇒ L`; the two cusp generators at a zig-zag are made inverse to each other by the cusp inversion relations of `Bordism.IsMorseCuspRelation`; the right elbow `R` is the constructor `BordTwoGen₁.left` and the left elbow `L` is `BordTwoGen₁.right`; the zig-zags are bracketed `ℓ ∘ (L ⊗ id) ∘ a⁻¹ ∘ (id ⊗ R) ∘ r` and `r⁻¹ ∘ (id ⊗ L) ∘ a ∘ (R ⊗ id) ∘ ℓ⁻¹`. -/
inductive BordTwoUnorientedGen₂ : {a b : FreeMonoidalCategory PUnit.{2}} →
    BinarySentence BordTwoGen₁ a b → BinarySentence BordTwoGen₁ a b → Type 1
  | birth : BordTwoUnorientedGen₂ (.id .unit) (leftElbow.comp rightElbow)
  | death : BordTwoUnorientedGen₂ (leftElbow.comp rightElbow) (.id .unit)
  | saddle : BordTwoUnorientedGen₂ (rightElbow.comp leftElbow) (.id (pt.tensor pt))
  | cosaddle : BordTwoUnorientedGen₂ (.id (pt.tensor pt)) (rightElbow.comp leftElbow)
  | cusp₁ : BordTwoUnorientedGen₂ zigzagOne (.id pt)
  | cusp₁Inv : BordTwoUnorientedGen₂ (.id pt) zigzagOne
  | cusp₂ : BordTwoUnorientedGen₂ zigzagTwo (.id pt)
  | cusp₂Inv : BordTwoUnorientedGen₂ (.id pt) zigzagTwo
  | symmetryR : BordTwoUnorientedGen₂ (swap.comp rightElbow) rightElbow
  | symmetryL : BordTwoUnorientedGen₂ (leftElbow.comp swap) leftElbow

/-- The paragraph whose only atom is the generating 2-morphism `e` of `Bord₂`. -/
abbrev BordTwo.gen {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (e : BordTwoUnorientedGen₂ f g) : Paragraph @BordTwoUnorientedGen₂ f g :=
  .ofGen e

/-- The twelve relations of the presentation of the unoriented bordism bicategory `Bord₂` in
which no symmetry generator occurs, between paragraphs in its generating 2-morphisms.  With `R`,
`L` the two elbows and `z₁`, `z₂` the two zig-zags, they are

* four Morse relations: a birth followed by a saddle is the identity of `R` (`birthSaddle`) and
  of `L` (`saddleBirth`), and a cosaddle followed by a death is the identity of `L`
  (`cosaddleDeath`) and of `R` (`deathCosaddle`); these are the triangle identities of the two
  adjunctions between `R` and `L`;
* four cusp inversion relations: `cusp₁` and `cusp₁Inv` are inverse to each other (`cuspInv₁`,
  `invCusp₁`), and so are `cusp₂` and `cusp₂Inv` (`cuspInv₂`, `invCusp₂`);
* two swallowtail relations: `cusp₂Inv` on one point followed by `cusp₁` on the other is the
  identity of `L ∘ (id ⊗ id)` (`swallowtailL`) and of `(id ⊗ id) ∘ R` (`swallowtailR`);
* two cusp flip relations, one for each of the two kinds of fold, a cup and a cap: between
  2-morphisms from a cup on the last two of three points to a cup on the first two, a cosaddle
  followed by `cusp₁` is `cusp₂Inv` followed by a saddle (`cuspFlipCup`); between 2-morphisms
  from a cap on the last two of three points to a cap on the first two, a cosaddle followed by
  `cusp₂` is `cusp₁Inv` followed by a saddle (`cuspFlipCap`).

In the swallowtail and cusp flip relations the two sides are joined by coherence paragraphs `φ`,
`ψ`, in which no generator occurs; the relation is imposed for every coherence paragraph of the
source and target shown.

See more: schommer-pries-thesis-2d-extended-tqft p.266
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.232
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.234
Convention: twelve of the seventeen relations: the 2D Morse, cusp inversion, swallowtail and cusp flip relations; the other five are `Bordism.IsSymmetryGeneratorRelation`.  Coherence cells which the source leaves implicit are resolved by imposing a relation for every coherence paragraph joining its two sides.  The two kinds of cusp flip of the source (Proposition 1.24), at a cup and at a cap, are told apart by the first sign of the normal form `y₁ = x₁³ ± x₁ x₀ ± x₁² x₂`, the second sign being the direction of time; each kind gives one relation.  `Bordism.bordTwoUnorientedComputad` imposes all seventeen. -/
inductive IsMorseCuspRelation : {a b : FreeMonoidalCategory PUnit.{2}} →
    {f g : BinarySentence BordTwoGen₁ a b} →
    Paragraph @BordTwoUnorientedGen₂ f g → Paragraph @BordTwoUnorientedGen₂ f g → Prop
  | birthSaddle : IsMorseCuspRelation
      ((Paragraph.ofSym (.leftUnitComp rightElbow)).append <|
        ((gen .saddle).whiskerRight rightElbow).append <|
        (Paragraph.ofSymInv (.assocComp rightElbow leftElbow rightElbow)).append <|
        (Paragraph.whiskerLeft rightElbow (gen .birth)).append <|
        .ofSymInv (.rightUnitComp rightElbow))
      (.idCell rightElbow)
  | saddleBirth : IsMorseCuspRelation
      ((Paragraph.ofSym (.rightUnitComp leftElbow)).append <|
        (Paragraph.whiskerLeft leftElbow (gen .saddle)).append <|
        (Paragraph.ofSym (.assocComp leftElbow rightElbow leftElbow)).append <|
        ((gen .birth).whiskerRight leftElbow).append <|
        .ofSymInv (.leftUnitComp leftElbow))
      (.idCell leftElbow)
  | cosaddleDeath : IsMorseCuspRelation
      ((Paragraph.ofSym (.leftUnitComp leftElbow)).append <|
        ((gen .death).whiskerRight leftElbow).append <|
        (Paragraph.ofSymInv (.assocComp leftElbow rightElbow leftElbow)).append <|
        (Paragraph.whiskerLeft leftElbow (gen .cosaddle)).append <|
        .ofSymInv (.rightUnitComp leftElbow))
      (.idCell leftElbow)
  | deathCosaddle : IsMorseCuspRelation
      ((Paragraph.ofSym (.rightUnitComp rightElbow)).append <|
        (Paragraph.whiskerLeft rightElbow (gen .death)).append <|
        (Paragraph.ofSym (.assocComp rightElbow leftElbow rightElbow)).append <|
        ((gen .cosaddle).whiskerRight rightElbow).append <|
        .ofSymInv (.leftUnitComp rightElbow))
      (.idCell rightElbow)
  | cuspInv₁ : IsMorseCuspRelation ((gen .cusp₁).append (gen .cusp₁Inv)) (.idCell (.id pt))
  | invCusp₁ : IsMorseCuspRelation ((gen .cusp₁Inv).append (gen .cusp₁)) (.idCell zigzagOne)
  | cuspInv₂ : IsMorseCuspRelation ((gen .cusp₂).append (gen .cusp₂Inv)) (.idCell (.id pt))
  | invCusp₂ : IsMorseCuspRelation ((gen .cusp₂Inv).append (gen .cusp₂)) (.idCell zigzagTwo)
  | swallowtailL
      (φ : Paragraph @BordTwoUnorientedGen₂
        (leftElbow.comp ((BinarySentence.id pt).tensor zigzagTwo))
        (leftElbow.comp (zigzagOne.tensor (.id pt)))) (hφ : φ.IsCoherence) :
      IsMorseCuspRelation
        ((Paragraph.whiskerLeft leftElbow ((gen .cusp₁).tensor (.idCell (.id pt)))).append <|
          φ.append <| .whiskerLeft leftElbow (.tensor (.idCell (.id pt)) (gen .cusp₂Inv)))
        (.idCell (leftElbow.comp ((BinarySentence.id pt).tensor (.id pt))))
  | swallowtailR
      (φ : Paragraph @BordTwoUnorientedGen₂ ((zigzagTwo.tensor (.id pt)).comp rightElbow)
        (((BinarySentence.id pt).tensor zigzagOne).comp rightElbow)) (hφ : φ.IsCoherence) :
      IsMorseCuspRelation
        ((Paragraph.whiskerRight (.tensor (.idCell (.id pt)) (gen .cusp₁)) rightElbow).append <|
          φ.append <| .whiskerRight ((gen .cusp₂Inv).tensor (.idCell (.id pt))) rightElbow)
        (.idCell (((BinarySentence.id pt).tensor (.id pt)).comp rightElbow))
  | cuspFlipCup
      (φ : Paragraph @BordTwoUnorientedGen₂
        ((((rightElbow.comp leftElbow).tensor (.id pt)).comp lowerCup).comp (.id pt))
        (((lastSlot (.id (pt.tensor pt))).comp upperCup).comp zigzagOne))
      (ψ : Paragraph @BordTwoUnorientedGen₂
        ((((BinarySentence.id (pt.tensor pt)).tensor (.id pt)).comp lowerCup).comp zigzagTwo)
        (((lastSlot (rightElbow.comp leftElbow)).comp upperCup).comp (.id pt)))
      (hφ : φ.IsCoherence) (hψ : ψ.IsCoherence) :
      IsMorseCuspRelation
        ((Paragraph.whiskerLeft _ (gen .cusp₁)).append <| φ.append <|
          .whiskerRight (.whiskerRight ((gen .cosaddle).tensor (.idCell (.id pt))) lowerCup) _)
        ((Paragraph.whiskerRight (.whiskerRight
            (.whiskerLeft _ (.tensor (.idCell (.id pt)) (gen .saddle))) upperCup) _).append <|
          ψ.append <| .whiskerLeft _ (gen .cusp₂Inv))
  | cuspFlipCap
      (φ : Paragraph @BordTwoUnorientedGen₂
        ((BinarySentence.id pt).comp (upperCap.comp ((rightElbow.comp leftElbow).tensor (.id pt))))
        (zigzagTwo.comp (lowerCap.comp (onLast (.id (pt.tensor pt))))))
      (ψ : Paragraph @BordTwoUnorientedGen₂
        (zigzagOne.comp (upperCap.comp ((BinarySentence.id (pt.tensor pt)).tensor (.id pt))))
        ((BinarySentence.id pt).comp (lowerCap.comp (onLast (rightElbow.comp leftElbow)))))
      (hφ : φ.IsCoherence) (hψ : ψ.IsCoherence) :
      IsMorseCuspRelation
        ((Paragraph.whiskerRight (gen .cusp₂) _).append <| φ.append <|
          .whiskerLeft _ (.whiskerLeft upperCap ((gen .cosaddle).tensor (.idCell (.id pt)))))
        ((Paragraph.whiskerLeft _ (.whiskerLeft lowerCap (.whiskerRight
            (.whiskerLeft _ (.tensor (.idCell (.id pt)) (gen .saddle))) _))).append <|
          ψ.append <| .whiskerRight (gen .cusp₁Inv) _)

/-- The five relations of the presentation of the unoriented bordism bicategory `Bord₂` in which
a symmetry generator occurs, between paragraphs in its generating 2-morphisms.  With `R`, `L`
the two elbows and `β` the symmetry of `pt ⊗ pt`, they are

* two relations saying that a symmetry generator applied twice is one application of the
  inverse of the syllepsis `id ⇒ β ∘ β` (`squareR`, `squareL`);
* two relations moving a symmetry generator from one elbow to the other, under a death
  (`deathSymmetry`) and after a cosaddle (`symmetryCosaddle`);
* one relation expressing `cusp₂` through `cusp₁` and the two symmetry generators
  (`cuspSymmetry`); its two sides are joined by a coherence paragraph `φ`, in which no generator
  occurs, and the relation is imposed for every such paragraph from the zig-zag `z₂` to the
  zig-zag `z₁` twisted by `β` on both elbows.

See more: schommer-pries-thesis-2d-extended-tqft p.234
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.232
Convention: the five of the seventeen with a symmetry generator, the rest are `Bordism.IsMorseCuspRelation`; the syllepsis points `id ⇒ β ∘ β`, so the squares use its inverse; the implicit coherence cell of `cuspSymmetry` is any coherence paragraph `z₂ ⇒` twisted `z₁`, imposed for each. -/
inductive IsSymmetryGeneratorRelation : {a b : FreeMonoidalCategory PUnit.{2}} →
    {f g : BinarySentence BordTwoGen₁ a b} →
    Paragraph @BordTwoUnorientedGen₂ f g → Paragraph @BordTwoUnorientedGen₂ f g → Prop
  | squareR : IsSymmetryGeneratorRelation
      ((gen .symmetryR).append (.whiskerLeft swap (gen .symmetryR)))
      ((Paragraph.ofSym (.leftUnitComp rightElbow)).append <|
        ((Paragraph.ofSymInv (.syllepsis pt pt)).whiskerRight rightElbow).append <|
        .ofSymInv (.assocComp swap swap rightElbow))
  | squareL : IsSymmetryGeneratorRelation
      ((gen .symmetryL).append ((gen .symmetryL).whiskerRight swap))
      ((Paragraph.ofSym (.rightUnitComp leftElbow)).append <|
        (Paragraph.whiskerLeft leftElbow (.ofSymInv (.syllepsis pt pt))).append <|
        .ofSym (.assocComp leftElbow swap swap))
  | deathSymmetry : IsSymmetryGeneratorRelation
      ((gen .death).append ((gen .symmetryL).whiskerRight rightElbow))
      ((gen .death).append <| (Paragraph.whiskerLeft leftElbow (gen .symmetryR)).append <|
        .ofSym (.assocComp leftElbow swap rightElbow))
  | symmetryCosaddle : IsSymmetryGeneratorRelation
      (((gen .symmetryR).whiskerRight leftElbow).append <|
        (Paragraph.ofSymInv (.assocComp swap rightElbow leftElbow)).append <|
        (Paragraph.whiskerLeft swap (gen .cosaddle)).append <| .ofSymInv (.rightUnitComp swap))
      ((Paragraph.whiskerLeft rightElbow (gen .symmetryL)).append <|
        (Paragraph.ofSym (.assocComp rightElbow leftElbow swap)).append <|
        ((gen .cosaddle).whiskerRight swap).append <| .ofSymInv (.leftUnitComp swap))
  | cuspSymmetry
      (φ : Paragraph @BordTwoUnorientedGen₂ zigzagTwo zigzagOneTwisted) (hφ : φ.IsCoherence) :
      IsSymmetryGeneratorRelation (gen .cusp₂)
        ((gen .cusp₁).append <| (zigzagOneUntwist (gen .symmetryL) (gen .symmetryR)).append φ)

/-- The seventeen relations of the presentation of the unoriented bordism bicategory `Bord₂`: the
twelve Morse, cusp inversion, swallowtail and cusp flip relations, and the five relations for
the symmetry generators. -/
def BordTwoUnorientedRel {a b : FreeMonoidalCategory PUnit.{2}}
    {f g : BinarySentence BordTwoGen₁ a b} (p q : Paragraph @BordTwoUnorientedGen₂ f g) : Prop :=
  IsMorseCuspRelation p q ∨ IsSymmetryGeneratorRelation p q

/-- The generating symmetric monoidal computad `P = (R, G₂, G₁, G₀)` of the unoriented bordism
bicategory `Bord₂`: one generating object, the point `pt`; two generating 1-morphisms, the right
elbow `1 → pt ⊗ pt` and the left elbow `pt ⊗ pt → 1`; the ten generating 2-morphisms
`BordTwoUnorientedGen₂`, namely four Morse generators, four cusp generators and two symmetry
generators; and seventeen relations between paragraphs in them, namely the twelve relations
`IsMorseCuspRelation` and the five relations `IsSymmetryGeneratorRelation`.  A relation whose
two sides are joined by coherence cells is counted once, and is imposed for every coherence
paragraph which joins them.

See more: schommer-pries-thesis-2d-extended-tqft p.232
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.234
See more: schommer-pries-thesis-2d-extended-tqft p.232
See more: schommer-pries-thesis-2d-extended-tqft p.233
Convention: a computad with its relations is a `SymmetricMonoidalPresentation`; the elbows are the constructors of `BordTwoGen₁`, with `BordTwoGen₁.left : 1 → pt ⊗ pt` the right elbow and `BordTwoGen₁.right : pt ⊗ pt → 1` the left elbow. -/
def bordTwoUnorientedComputad : SymmetricMonoidalPresentation.{1} where
  gen₀ := PUnit.{2}
  gen₁ := BordTwoGen₁
  gen₂ := @BordTwoUnorientedGen₂
  rel := @BordTwoUnorientedRel

end Bordism
