import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.UnitorNaturality

noncomputable section

namespace UnitorNaturalitySanity

open CategoryTheory CategoryTheory.FinGroupoid

/-- The cyclic group of order three, written multiplicatively.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev G : Type := Multiplicative (ZMod 3)

/-- The classifying groupoid `BG`, one object with automorphism group `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev BG : Type := SingleObj G

/-- `BG` is a finite groupoid.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
instance isFinite_BG : Groupoid.IsFinite BG :=
  ⟨inferInstanceAs (Finite Unit), fun _ _ => inferInstanceAs (Finite G)⟩

/-- `BG` as an object of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev BGf : FinGroupoid.{0} := ⟨BG⟩

/-- An arrow of `BG` read as the group element that it is.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def toG {a b : BG} (f : a ⟶ b) : G := f

/-- The generator `g` of `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def g : G := Multiplicative.ofAdd 1

/-- The only object of `BG`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev star : BG := SingleObj.star G

/-- The interval 1-morphism `BG ← BG → BG` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev I : BGf.Hom BGf := Hom.id BGf

/-- The interval correspondence `BG ← BG → BG` as a correspondence of groupoids.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev Ic : Groupoid.Correspondence.{0} BG BG := Groupoid.Correspondence.id BG

/-- The compatibility over `BG × BG` that multiplies by `(a, b)`, for `a, b ∈ G`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def twist (a b : G) : Ic.toProd ≅ 𝟭 BG ⋙ Ic.toProd :=
  NatIso.ofComponents
    (fun _ =>
      { hom := show _ ⟶ _ from ((a, b) : G × G)
        inv := show _ ⟶ _ from ((a⁻¹, b⁻¹) : G × G)
        hom_inv_id := Prod.ext (@inv_mul_cancel G _ a) (@inv_mul_cancel G _ b)
        inv_hom_id := Prod.ext (@mul_inv_cancel G _ a) (@mul_inv_cancel G _ b) })
    (fun f => Prod.ext (@mul_comm G _ a f) (@mul_comm G _ b f))

/-- The twisted graph `Ic ← BG → Ic` of `𝟭`, compatible over `BG × BG` by `(a, b)`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev tw (a b : G) : Ic.Hom2 Ic :=
  Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic) (𝟭 BG) (twist a b)

/-- The twisted graph `tw a b` as a finite 2-morphism `I ⇒ I` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def twF (a b : G) : FinGroupoid.Hom2 I I where
  toHom2 := tw a b
  isFinite := isFinite_BG

/-- The twisted graph `tw g 1` followed by the graph of `𝟭` twisted by `(1, g)`, as one
2-morphism (`Hom2.postcomp`).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev pc : Ic.Hom2 Ic :=
  Groupoid.Correspondence.Hom2.postcomp (X'' := Ic) (tw g 1) (𝟭 BG) (twist 1 g)

/-- A 2-morphism followed by a graph carries the graph's compatibility: `tw g 1` followed by the
graph of `𝟭` with compatibility `(1, g)` has compatibility `(g, 1) ≫ (1, g) = (g, g)` at `∗` (a
reading that kept `C.iso` alone gives `(g, 1)`).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem postcomp_BG :
    toG ((pc).iso.hom.app star).1 = g ∧
      toG ((pc).iso.hom.app star).2 = g := by
  decide

/-- The comparison `Y ×^h C ≌ (Y ×^h X) ×^h C` on `BG` (`C = id`): back, the object
`((∗, ∗, g), ∗, g)` goes to `(∗, ∗, g ≫ g) = (∗, ∗, g²)` (a reading that dropped the comma arrow
`m` gives `g`); forth, `(∗, ∗, g)` goes to an object whose inner comma arrow is `g`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem leftUnitorCompEquivalence_BG :
    toG ((Groupoid.Correspondence.leftUnitorCompEquivalence
        (Groupoid.Correspondence.Hom2.id Ic)).inverse.obj
          ⟨⟨star, star, g⟩, star, g⟩).hom = Multiplicative.ofAdd 2 ∧
      toG ((Groupoid.Correspondence.leftUnitorCompEquivalence
        (Groupoid.Correspondence.Hom2.id Ic)).functor.obj ⟨star, star, g⟩).left.hom = g := by
  decide

/-- The naturality of the left unitor, applied on `BG` to the twisted graph `tw g 1`:
`(id ◁ tw g 1) ∘ λ ~ λ ∘ tw g 1`; the composite of `tw g 1` with the graph of `𝟭` twisted by
`(1, g)` is equivalent to the post-composite; and on classes of finite 2-morphisms in
`Cor_2(BG, BG)`, `(id ◁ [tw g 1]) ≫ λ_I = λ_I ≫ [tw g 1]`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem leftUnitor_naturality_BG :
    ((Groupoid.Correspondence.Hom2.whiskerLeft (Groupoid.Correspondence.id BG) (tw g 1)).vcomp
        (Groupoid.Correspondence.leftUnitor Ic)).EquivOver
      ((Groupoid.Correspondence.leftUnitor Ic).vcomp (tw g 1)) ∧
    ((tw g 1).vcomp (Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic) (𝟭 BG)
        (twist 1 g))).EquivOver (pc) ∧
    @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Hom2Class.whiskerLeft (Hom.id BGf) (Quot.mk _ (twF g 1)))
        (Quot.mk _ (Hom2.leftUnitor I) : Hom2Class ((Hom.id BGf).comp I) I) =
      @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.leftUnitor I) : Hom2Class ((Hom.id BGf).comp I) I)
        (Quot.mk _ (twF g 1)) :=
  ⟨Groupoid.Correspondence.Hom2.whiskerLeft_id_vcomp_leftUnitor_equivOver _,
    Groupoid.Correspondence.Hom2.vcomp_ofFunctor_equivOver _ _ _,
    Hom2Class.id_whiskerLeft _⟩

end UnitorNaturalitySanity
