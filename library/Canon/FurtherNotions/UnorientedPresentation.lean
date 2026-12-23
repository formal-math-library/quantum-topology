import Canon.Geometry.Manifold.Bordism.SymmetryPresentation

/-!
# The presentation of `Bord₂` with two cusps and four symmetry generators

The unoriented two-dimensional bordism bicategory is presented, as a symmetric monoidal
bicategory, by the point, the two elbows, ten 2-morphisms and seventeen relations. Among the ten
2-morphisms there are two cusps, inverse to each other, and for each elbow two symmetry generators,
inverse to each other, which turn the elbow by the symmetry of two points.

## Main definitions

* `FurtherNotions.UnorientedBordism.Generator`: the ten generating 2-morphisms.
* `FurtherNotions.UnorientedBordism.MorseCuspRelation`: the ten relations of the Morse generators and
  the cusps.
* `FurtherNotions.UnorientedBordism.SymmetryRelation`: the seven relations of the symmetry generators.
* `FurtherNotions.UnorientedBordism.presentation`: the presentation.

## Implementation notes

The point, the elbows, the symmetry and their composites are those of `Bordism.BordTwo`. Sentences
compose as functions do, and `p.append q` is the paragraph `q` followed by the paragraph `p`.
-/

open CategoryTheory CategoryTheory.Bicategory Bordism Bordism.BordTwo

namespace FurtherNotions.UnorientedBordism

/-- The ten generating 2-morphisms of the presentation of the unoriented bordism bicategory `Bord₂`,
between binary sentences in the two elbows. In the bordism bicategory they are ten surfaces of which
all others are pastings, and two pastings are the same surface exactly when the relations of the
presentation force it (`Bordism.exists_model_surjective_paragraph`). Write `R : 1 → pt ⊗ pt` for the
right elbow, `L : pt ⊗ pt → 1` for the left elbow, `β` for the symmetry of `pt ⊗ pt`, and
`z = (L ⊗ id) ∘ (id ⊗ R)` for the zig-zag `pt → pt`.

See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.71
See more: schommer-pries-thesis-2d-extended-tqft p.271
Convention: sources differ on the split of the ten generators: 4 + 2 + 4 here, as in the thesis, which has two cusps (p. 71) and names four symmetry maps, from `M` to its conjugate and back and the same for `N` (p. 271); a restatement that lacks its figure infers 4 + 4 + 2 from the oriented case; four Morse and two cusp generators by the second page, four symmetry generators by the third; the cusps are at `z`, bracketed `ℓ ∘ (L ⊗ id) ∘ a⁻¹ ∘ (id ⊗ R) ∘ r`; the other zig-zag is `z` with both elbows turned by `β`; `R` is the constructor `BordTwoGen₁.left` and `L` is `BordTwoGen₁.right`.

The generators are

* four Morse generators: `birth : id ⇒ L ∘ R` and `death : L ∘ R ⇒ id`, at the unit object, and
  `saddle : R ∘ L ⇒ id` and `cosaddle : id ⇒ R ∘ L`, at `pt ⊗ pt`;
* two cusp generators: `cusp : z ⇒ id` and `cuspInv : id ⇒ z`;
* four symmetry generators, two for each elbow: `symmetryR : β ∘ R ⇒ R`,
  `symmetryRInv : R ⇒ β ∘ R`, `symmetryL : L ∘ β ⇒ L` and `symmetryLInv : L ⇒ L ∘ β`. -/
inductive Generator : {a b : FreeMonoidalCategory PUnit.{2}} →
    BinarySentence BordTwoGen₁ a b → BinarySentence BordTwoGen₁ a b → Type 1
  | birth : Generator (.id .unit) (leftElbow.comp rightElbow)
  | death : Generator (leftElbow.comp rightElbow) (.id .unit)
  | saddle : Generator (rightElbow.comp leftElbow) (.id (pt.tensor pt))
  | cosaddle : Generator (.id (pt.tensor pt)) (rightElbow.comp leftElbow)
  | cusp : Generator zigzagOne (.id pt)
  | cuspInv : Generator (.id pt) zigzagOne
  | symmetryR : Generator (swap.comp rightElbow) rightElbow
  | symmetryRInv : Generator rightElbow (swap.comp rightElbow)
  | symmetryL : Generator (leftElbow.comp swap) leftElbow
  | symmetryLInv : Generator leftElbow (leftElbow.comp swap)

/-- The paragraph whose only atom is the generating 2-morphism `e` of `Bord₂`. -/
abbrev gen {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (e : Generator f g) : Paragraph @Generator f g :=
  .ofGen e

/-- The turned cusp: the cusp at the zig-zag whose two elbows are turned by the symmetry `β`. First
the symmetry generators turn the elbows back, then comes the cusp. -/
abbrev turnedCusp : Paragraph @Generator zigzagOneTwisted (.id pt) :=
  (gen .cusp).append (zigzagOneUntwist (gen .symmetryL) (gen .symmetryR))

/-- The inverse of the turned cusp: the inverse cusp, after which the symmetry generators turn both
elbows of the zig-zag by `β`. -/
abbrev turnedCuspInv : Paragraph @Generator (.id pt) zigzagOneTwisted :=
  (Paragraph.whiskerLeft _ (.hcomp ((gen .symmetryLInv).tensor (.idCell (.id pt)))
    (.whiskerLeft _ (.whiskerRight (.tensor (.idCell (.id pt)) (gen .symmetryRInv)) _)))).append
    (gen .cuspInv)

/-- The ten relations of the Morse generators and the cusps in the presentation of the unoriented
bordism bicategory `Bord₂`, between paragraphs in its generating 2-morphisms:

* Morse: a birth, then a saddle (`birthSaddle`, `saddleBirth`), and a cosaddle, then a death
  (`cosaddleDeath`, `deathCosaddle`), are identities of elbows;
* inversion: `cusp` and `cuspInv` are inverse to each other;
* swallowtail: the inverse turned cusp on one point, then the cusp on the other, is an identity;
* flip: a cosaddle, then the cusp, is the inverse turned cusp, then a saddle (`cuspFlipCup`), and
  likewise with the cusp and the turned cusp exchanged (`cuspFlipCap`).

In the last four, coherence paragraphs (without generators) join the two sides; the relation holds
for every choice of them and counts once. With the seven relations of the symmetry generators they
present `Bord₂`: `Bordism.exists_equivalence_free_bordTwoUnorientedComputad_proved`.

See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.70
See more: schommer-pries-thesis-2d-extended-tqft p.266
Convention: sources differ on the split of the ten generators: 4 + 2 + 4 here, as in the thesis, with two cusps (p. 71) and four symmetry maps (p. 271); a restatement that lacks its figure infers 4 + 4 + 2 from the oriented case; ten of the seventeen relations, the other seven are `FurtherNotions.UnorientedBordism.SymmetryRelation`; the table of the second page counts each relation for both directions of time, so it has twice as many; the cusp at the second zig-zag is the turned cusp. -/
inductive MorseCuspRelation : {a b : FreeMonoidalCategory PUnit.{2}} →
    {f g : BinarySentence BordTwoGen₁ a b} →
    Paragraph @Generator f g → Paragraph @Generator f g → Prop
  | birthSaddle : MorseCuspRelation
      ((Paragraph.ofSym (.leftUnitComp rightElbow)).append <|
        ((gen .saddle).whiskerRight rightElbow).append <|
        (Paragraph.ofSymInv (.assocComp rightElbow leftElbow rightElbow)).append <|
        (Paragraph.whiskerLeft rightElbow (gen .birth)).append <|
        .ofSymInv (.rightUnitComp rightElbow))
      (.idCell rightElbow)
  | saddleBirth : MorseCuspRelation
      ((Paragraph.ofSym (.rightUnitComp leftElbow)).append <|
        (Paragraph.whiskerLeft leftElbow (gen .saddle)).append <|
        (Paragraph.ofSym (.assocComp leftElbow rightElbow leftElbow)).append <|
        ((gen .birth).whiskerRight leftElbow).append <|
        .ofSymInv (.leftUnitComp leftElbow))
      (.idCell leftElbow)
  | cosaddleDeath : MorseCuspRelation
      ((Paragraph.ofSym (.leftUnitComp leftElbow)).append <|
        ((gen .death).whiskerRight leftElbow).append <|
        (Paragraph.ofSymInv (.assocComp leftElbow rightElbow leftElbow)).append <|
        (Paragraph.whiskerLeft leftElbow (gen .cosaddle)).append <|
        .ofSymInv (.rightUnitComp leftElbow))
      (.idCell leftElbow)
  | deathCosaddle : MorseCuspRelation
      ((Paragraph.ofSym (.rightUnitComp rightElbow)).append <|
        (Paragraph.whiskerLeft rightElbow (gen .death)).append <|
        (Paragraph.ofSym (.assocComp rightElbow leftElbow rightElbow)).append <|
        ((gen .cosaddle).whiskerRight rightElbow).append <|
        .ofSymInv (.leftUnitComp rightElbow))
      (.idCell rightElbow)
  | cuspCuspInv : MorseCuspRelation ((gen .cusp).append (gen .cuspInv)) (.idCell (.id pt))
  | cuspInvCusp : MorseCuspRelation ((gen .cuspInv).append (gen .cusp)) (.idCell zigzagOne)
  | swallowtailL
      (φ : Paragraph @Generator (leftElbow.comp ((BinarySentence.id pt).tensor zigzagOneTwisted))
        (leftElbow.comp (zigzagOne.tensor (.id pt)))) (hφ : φ.IsCoherence) :
      MorseCuspRelation
        ((Paragraph.whiskerLeft leftElbow ((gen .cusp).tensor (.idCell (.id pt)))).append <|
          φ.append <| .whiskerLeft leftElbow (.tensor (.idCell (.id pt)) turnedCuspInv))
        (.idCell (leftElbow.comp ((BinarySentence.id pt).tensor (.id pt))))
  | swallowtailR
      (φ : Paragraph @Generator ((zigzagOneTwisted.tensor (.id pt)).comp rightElbow)
        (((BinarySentence.id pt).tensor zigzagOne).comp rightElbow)) (hφ : φ.IsCoherence) :
      MorseCuspRelation
        ((Paragraph.whiskerRight (.tensor (.idCell (.id pt)) (gen .cusp)) rightElbow).append <|
          φ.append <| .whiskerRight (turnedCuspInv.tensor (.idCell (.id pt))) rightElbow)
        (.idCell (((BinarySentence.id pt).tensor (.id pt)).comp rightElbow))
  | cuspFlipCup
      (φ : Paragraph @Generator
        ((((rightElbow.comp leftElbow).tensor (.id pt)).comp lowerCup).comp (.id pt))
        (((lastSlot (.id (pt.tensor pt))).comp upperCup).comp zigzagOne))
      (ψ : Paragraph @Generator
        ((((BinarySentence.id (pt.tensor pt)).tensor (.id pt)).comp lowerCup).comp zigzagOneTwisted)
        (((lastSlot (rightElbow.comp leftElbow)).comp upperCup).comp (.id pt)))
      (hφ : φ.IsCoherence) (hψ : ψ.IsCoherence) :
      MorseCuspRelation
        ((Paragraph.whiskerLeft _ (gen .cusp)).append <| φ.append <|
          .whiskerRight (.whiskerRight ((gen .cosaddle).tensor (.idCell (.id pt))) lowerCup) _)
        ((Paragraph.whiskerRight (.whiskerRight
            (.whiskerLeft _ (.tensor (.idCell (.id pt)) (gen .saddle))) upperCup) _).append <|
          ψ.append <| .whiskerLeft _ turnedCuspInv)
  | cuspFlipCap
      (φ : Paragraph @Generator
        ((BinarySentence.id pt).comp (upperCap.comp ((rightElbow.comp leftElbow).tensor (.id pt))))
        (zigzagOneTwisted.comp (lowerCap.comp (onLast (.id (pt.tensor pt))))))
      (ψ : Paragraph @Generator
        (zigzagOne.comp (upperCap.comp ((BinarySentence.id (pt.tensor pt)).tensor (.id pt))))
        ((BinarySentence.id pt).comp (lowerCap.comp (onLast (rightElbow.comp leftElbow)))))
      (hφ : φ.IsCoherence) (hψ : ψ.IsCoherence) :
      MorseCuspRelation
        ((Paragraph.whiskerRight turnedCusp _).append <| φ.append <|
          .whiskerLeft _ (.whiskerLeft upperCap ((gen .cosaddle).tensor (.idCell (.id pt)))))
        ((Paragraph.whiskerLeft _ (.whiskerLeft lowerCap (.whiskerRight
            (.whiskerLeft _ (.tensor (.idCell (.id pt)) (gen .saddle))) _))).append <|
          ψ.append <| .whiskerRight (gen .cuspInv) _)

/-- The seven relations of the symmetry generators in the presentation of the unoriented bordism
bicategory `Bord₂`, between paragraphs in its generating 2-morphisms.

Convention: sources differ on the split of the ten generators: 4 + 2 + 4 here, as in the thesis, with two cusps (p. 71) and four symmetry maps (p. 271); a restatement that lacks its figure infers 4 + 4 + 2 from the oriented case; seven of the seventeen relations, the other ten are `FurtherNotions.UnorientedBordism.MorseCuspRelation`; the compatibility of the second page is the equality of the two maps that it names, the same equality at a cosaddle follows.

With `R`, `L` the two elbows and `β` the symmetry of `pt ⊗ pt`, they are

* four relations saying that the two symmetry generators of each elbow are inverse to each other;
* two relations saying that a symmetry generator applied twice is one application of the inverse of
  the syllepsis `id ⇒ β ∘ β` (`squareR`, `squareL`);
* one relation saying that the symmetry generators of the two elbows agree under a death
  (`deathSymmetry`).

Values of the generators in a symmetric monoidal bicategory satisfy them exactly when each elbow is
isomorphic to the elbow turned by `β`, this isomorphism applied twice is the syllepsis, and the
isomorphisms of the two elbows agree before a death
(`FurtherNotions.UnorientedBordism.forall_symmetryRelation_iff`).  They hold in the presentation of
`Bord₂` by elbows, cusps and twists (`Canon.Bridge.UnorientedDictionary.class₂_symmetry`).

See more: schommer-pries-thesis-2d-extended-tqft p.271
See more: schommer-pries-thesis-2d-extended-tqft p.273
See more: schommer-pries-thesis-2d-extended-tqft p.234 -/
inductive SymmetryRelation : {a b : FreeMonoidalCategory PUnit.{2}} →
    {f g : BinarySentence BordTwoGen₁ a b} →
    Paragraph @Generator f g → Paragraph @Generator f g → Prop
  | symmetryRSymmetryRInv :
      SymmetryRelation ((gen .symmetryR).append (gen .symmetryRInv)) (.idCell rightElbow)
  | symmetryRInvSymmetryR : SymmetryRelation
      ((gen .symmetryRInv).append (gen .symmetryR)) (.idCell (swap.comp rightElbow))
  | symmetryLSymmetryLInv :
      SymmetryRelation ((gen .symmetryL).append (gen .symmetryLInv)) (.idCell leftElbow)
  | symmetryLInvSymmetryL :
      SymmetryRelation ((gen .symmetryLInv).append (gen .symmetryL)) (.idCell (leftElbow.comp swap))
  | squareR : SymmetryRelation
      ((gen .symmetryR).append (.whiskerLeft swap (gen .symmetryR)))
      ((Paragraph.ofSym (.leftUnitComp rightElbow)).append <|
        ((Paragraph.ofSymInv (.syllepsis pt pt)).whiskerRight rightElbow).append <|
        .ofSymInv (.assocComp swap swap rightElbow))
  | squareL : SymmetryRelation
      ((gen .symmetryL).append ((gen .symmetryL).whiskerRight swap))
      ((Paragraph.ofSym (.rightUnitComp leftElbow)).append <|
        (Paragraph.whiskerLeft leftElbow (.ofSymInv (.syllepsis pt pt))).append <|
        .ofSym (.assocComp leftElbow swap swap))
  | deathSymmetry : SymmetryRelation
      ((gen .death).append ((gen .symmetryL).whiskerRight rightElbow))
      ((gen .death).append <| (Paragraph.whiskerLeft leftElbow (gen .symmetryR)).append <|
        .ofSym (.assocComp leftElbow swap rightElbow))

/-- The presentation of the unoriented bordism bicategory `Bord₂` as a symmetric monoidal
bicategory: one generating object, the point `pt`; two generating 1-morphisms, the right elbow
`1 → pt ⊗ pt` and the left elbow `pt ⊗ pt → 1`; the ten generating 2-morphisms `Generator`, namely
four Morse generators, two cusp generators and four symmetry generators; and seventeen relations,
the ten relations `MorseCuspRelation` and the seven relations `SymmetryRelation`. A bicategory that
is free on it is the bordism bicategory
(`Bordism.exists_equivalence_free_bordTwoUnorientedComputad_proved`).

See more: schommer-pries-thesis-2d-extended-tqft p.232
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.234
Convention: sources differ on the split of the ten generators: 4 + 2 + 4 here, as in the thesis, with two cusps (p. 71) and four symmetry maps (p. 271); a restatement that lacks its figure infers 4 + 4 + 2 from the oriented case; bracketings and coherence cells, which the source leaves open, are fixed as the generators and relations say; the elbows are the constructors of `BordTwoGen₁`, with `BordTwoGen₁.left : 1 → pt ⊗ pt` the right elbow and `BordTwoGen₁.right : pt ⊗ pt → 1` the left elbow. -/
def presentation : SymmetricMonoidalPresentation.{1} where
  gen₀ := PUnit.{2}
  gen₁ := BordTwoGen₁
  gen₂ := @Generator
  rel p q := MorseCuspRelation p q ∨ SymmetryRelation p q

end FurtherNotions.UnorientedBordism
