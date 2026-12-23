import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.Structural

open CategoryTheory CategoryTheory.Groupoid CategoryTheory.Groupoid.Correspondence

noncomputable section

namespace ExtendedStructuralSanity

/-- The cyclic group of order three, written multiplicatively.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev G : Type := Multiplicative (ZMod 3)

/-- The classifying groupoid `BG`, one object with automorphism group `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev BG : Type := SingleObj G

/-- An arrow of `BG` read as the group element that it is.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def toG (f : SingleObj.star G ⟶ SingleObj.star G) : G := f

/-- The generator `g` of `G`, an arrow of `BG`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def g : SingleObj.star G ⟶ SingleObj.star G := Multiplicative.ofAdd (1 : ZMod 3)

/-- The arrow `g² = g⁻¹` of `BG`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def g2 : SingleObj.star G ⟶ SingleObj.star G := Multiplicative.ofAdd (2 : ZMod 3)

/-- The interval correspondence `BG ← BG → BG`.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev I : Correspondence.{0} BG BG := Correspondence.id BG

/-- The object `(∗, ∗, g)` of the apex of `id ∘ I`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def cL : ((Correspondence.id BG).comp I).apex := ⟨SingleObj.star G, SingleObj.star G, g⟩

/-- The object `(∗, ∗, g)` of the apex of `I ∘ id`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def cR : (I.comp (Correspondence.id BG)).apex := ⟨SingleObj.star G, SingleObj.star G, g⟩

/-- The object `((∗, ∗, g), ∗, g²)` of the apex of `(I ∘ I) ∘ I`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def cA : ((I.comp I).comp I).apex :=
  ⟨⟨SingleObj.star G, SingleObj.star G, g⟩, SingleObj.star G, g2⟩

/-- The left unitor's compatibility over `BG × BG` has the comma arrow `g` as its first component
at `(∗, ∗, g)`, and the identity as its second: it is not the identity (the strict reading would
give the identity).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem leftUnitor_iso_app :
    toG ((leftUnitor I).iso.hom.app cL).1 = Multiplicative.ofAdd 1 ∧
      toG ((leftUnitor I).iso.hom.app cL).2 = 1 := by
  decide

/-- The right unitor's compatibility over `BG × BG` has the inverse `g⁻¹ = g²` of the comma arrow
as its second component at `(∗, ∗, g)`, not `g` itself, and the identity as its first.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem rightUnitor_iso_app :
    toG ((rightUnitor I).iso.hom.app cR).2 = Multiplicative.ofAdd 2 ∧
      toG ((rightUnitor I).iso.hom.app cR).1 = 1 := by
  decide

/-- The associator keeps the first comma arrow `g` outermost and puts the second `g²` inside: at
`((∗, ∗, g), ∗, g²)` the image is `(∗, (∗, ∗, g²), g)`; the two arrows are not swapped.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem associator_snd_obj :
    toG ((associator I I I).snd.obj cA).hom = Multiplicative.ofAdd 1 ∧
      toG ((associator I I I).snd.obj cA).right.hom = Multiplicative.ofAdd 2 := by
  decide

/-- The associator's compatibility over `BG × BG` is the identity at `((∗, ∗, g), ∗, g²)`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem associator_iso_app :
    toG ((associator I I I).iso.hom.app cA).1 = 1 ∧
      toG ((associator I I I).iso.hom.app cA).2 = 1 := by
  decide

/-- The inverse comparison functor of the associative law sends `(∗, (∗, ∗, g²), g)` back to
`((∗, ∗, g), ∗, g²)`, and the unit of the associator's equivalence is the identity at that object.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem associatorInv_obj :
    toG ((associatorInvFunctor I I I).obj ((associator I I I).snd.obj cA)).left.hom =
        Multiplicative.ofAdd 1 ∧
      toG ((associatorInvFunctor I I I).obj ((associator I I I).snd.obj cA)).hom =
        Multiplicative.ofAdd 2 ∧
      toG ((associatorEquivalence I I I).unitIso.hom.app cA).right = 1 := by
  decide

/-- The left unit law holds only up to equivalence: the apex of `id ∘ I` has the object
`(∗, ∗, g)` that is not the image of any object of `BG` under the inverse comparison functor
(whose images carry the comma arrow `𝟙`), and the unit of the equivalence leaves it for
`(∗, ∗, 𝟙)` by the arrow `g` on the left.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem leftUnitorEquivalence_not_strict :
    (∀ y : BG, (leftUnitorEquivalence I).inverse.obj y ≠ cL) ∧
      toG ((leftUnitorEquivalence I).unitIso.hom.app cL).left = Multiplicative.ofAdd 1 := by
  refine ⟨fun y h => ?_, by decide⟩
  have h' := congrArg (fun c : ((Correspondence.id BG).comp I).apex => toG c.hom) h
  change (1 : G) = Multiplicative.ofAdd 1 at h'
  exact absurd h' (by decide)

/-- The right unit law holds only up to equivalence: the unit of the equivalence goes from
`(∗, ∗, g)` to `(∗, ∗, 𝟙)` by the arrow `g⁻¹ = g²` on the right.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem rightUnitorEquivalence_unit :
    toG ((rightUnitorEquivalence I).unitIso.hom.app cR).right = Multiplicative.ofAdd 2 := by
  decide

/-- The comparison functors of the unit and associative laws are equivalences at the interval
correspondence.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem comparison_isEquivalence :
    (leftUnitor I).snd.IsEquivalence ∧ (rightUnitor I).snd.IsEquivalence ∧
      (associator I I I).snd.IsEquivalence :=
  ⟨(leftUnitorEquivalence I).isEquivalence_functor,
    (rightUnitorEquivalence I).isEquivalence_functor,
    (associatorEquivalence I I I).isEquivalence_functor⟩

/-- The graph 2-morphism of the identity functor of `BG` with the compatibility `(g, g)` (natural
as `G` is abelian) keeps that compatibility: its first component at `∗` is `g`, not the identity.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem ofFunctor_iso_app :
    toG ((Hom2.ofFunctor (X := I) (X' := I) (𝟭 _)
        (NatIso.ofComponents (fun _ => Iso.prod (Groupoid.isoEquivHom _ _ |>.symm g)
          (Groupoid.isoEquivHom _ _ |>.symm g)) (fun f => by
            ext
            · exact mul_comm (toG g) (toG f)
            · exact mul_comm (toG g) (toG f)))).iso.hom.app
        (SingleObj.star G)).1 = Multiplicative.ofAdd 1 := by
  decide

end ExtendedStructuralSanity
