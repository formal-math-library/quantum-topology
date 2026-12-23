/-
The presentations of the free categories on a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Canon.CategoryTheory.Monoidal.Quotient

/-!
# The presentations of the free categories on a BP Hopf algebra

The category presented by the structure morphisms of a BP Hopf algebra and its axioms, and its
quotient by the axioms `(f)` and `(n)`, a strict braided monoidal category with a braided monoidal
quotient functor.  That the generator is a BP Hopf algebra is shown in
`Canon.CategoryTheory.Monoidal.BPHopf.Free`.

## Main definitions

* `CategoryTheory.FreeBPHopfCat`: the free category, with generating object `gen`.
* `CategoryTheory.FreeFactorizableBPHopfCat`: the quotient by `(f)` and `(n)`, with its braided
  monoidal structure and the braided quotient functor
  `CategoryTheory.FreeFactorizableBPHopfCat.quotientFunctor`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace FreeBPHopfCat

/-- The structure morphisms of a BP Hopf algebra, as operations with inputs and outputs.

See more: bbrp-algebraic-presentation-4 p.20 -/
inductive Op : ℕ → ℕ → Type
  | mul : Op 2 1
  | unit : Op 0 1
  | comul : Op 1 2
  | counit : Op 1 0
  | antipode : Op 1 1
  | antipodeInv : Op 1 1
  | integral : Op 1 0
  | cointegral : Op 0 1
  | ribbon : Op 1 1
  | ribbonInv : Op 1 1
  | copairing : Op 0 2

open PROB

/-- The product, as a word. -/
abbrev μw : Word Op 2 1 := .op .mul

/-- The unit, as a word. -/
abbrev ηw : Word Op 0 1 := .op .unit

/-- The coproduct, as a word. -/
abbrev Δw : Word Op 1 2 := .op .comul

/-- The counit, as a word. -/
abbrev εw : Word Op 1 0 := .op .counit

/-- The antipode, as a word. -/
abbrev Sw : Word Op 1 1 := .op .antipode

/-- The inverse antipode, as a word. -/
abbrev S'w : Word Op 1 1 := .op .antipodeInv

/-- The integral form, as a word. -/
abbrev lamw : Word Op 1 0 := .op .integral

/-- The integral element, as a word. -/
abbrev Lamw : Word Op 0 1 := .op .cointegral

/-- The ribbon morphism, as a word. -/
abbrev vw : Word Op 1 1 := .op .ribbon

/-- The inverse ribbon morphism, as a word. -/
abbrev v'w : Word Op 1 1 := .op .ribbonInv

/-- The copairing, as a word. -/
abbrev ww : Word Op 0 2 := .op .copairing

/-- The identity of the generator, as a word. -/
abbrev iw : Word Op 1 1 := .id 1

/-- The monodromy of the copairing, as a word. -/
abbrev monodromyWord : Word Op 2 2 :=
  ((iw.tensor ww).tensor iw).comp (μw.tensor μw)

/-- The relations of a BP Hopf algebra: those of a Hopf algebra with invertible antipode, the
inverse laws of the ribbon morphism and the axioms `(i1)`–`(i5)` and `(r3)`–`(r9)`.

See more: bbrp-algebraic-presentation-4 p.19 -/
inductive Relation : ∀ a b : ℕ, Word Op a b → Word Op a b → Prop
  | mul_assoc : Relation 3 1 ((μw.tensor iw).comp μw) ((iw.tensor μw).comp μw)
  | one_mul : Relation 1 1 ((ηw.tensor iw).comp μw) iw
  | mul_one : Relation 1 1 ((iw.tensor ηw).comp μw) iw
  | comul_assoc : Relation 1 3 (Δw.comp (iw.tensor Δw)) (Δw.comp (Δw.tensor iw))
  | counit_comul : Relation 1 1 (Δw.comp (εw.tensor iw)) iw
  | comul_counit : Relation 1 1 (Δw.comp (iw.tensor εw)) iw
  | mul_comul : Relation 2 2 (μw.comp Δw)
      ((Δw.tensor Δw).comp (((iw.tensor (.braid 1 1)).tensor iw).comp (μw.tensor μw)))
  | one_comul : Relation 0 2 (ηw.comp Δw) (ηw.tensor ηw)
  | mul_counit : Relation 2 0 (μw.comp εw) (εw.tensor εw)
  | one_counit : Relation 0 0 (ηw.comp εw) (.id 0)
  | antipode_left : Relation 1 1 (Δw.comp ((Sw.tensor iw).comp μw)) (εw.comp ηw)
  | antipode_right : Relation 1 1 (Δw.comp ((iw.tensor Sw).comp μw)) (εw.comp ηw)
  | antipode_antipodeInv : Relation 1 1 (Sw.comp S'w) iw
  | antipodeInv_antipode : Relation 1 1 (S'w.comp Sw) iw
  | ribbon_ribbonInv : Relation 1 1 (vw.comp v'w) iw
  | ribbonInv_ribbon : Relation 1 1 (v'w.comp vw) iw
  | comul_integral : Relation 1 1 (Δw.comp (iw.tensor lamw)) (lamw.comp ηw)
  | cointegral_mul : Relation 1 1 ((Lamw.tensor iw).comp μw) (εw.comp Lamw)
  | cointegral_integral : Relation 0 0 (Lamw.comp lamw) (.id 0)
  | cointegral_antipode : Relation 0 1 (Lamw.comp Sw) Lamw
  | antipode_integral : Relation 1 0 (Sw.comp lamw) lamw
  | ribbon_antipode : Relation 1 1 (vw.comp Sw) (Sw.comp vw)
  | ribbon_counit : Relation 1 0 (vw.comp εw) εw
  | ribbon_mul : Relation 2 1 ((vw.tensor iw).comp μw) (μw.comp vw)
  | copairing_eq : Relation 0 2 ww (ηw.comp (v'w.comp (Δw.comp (vw.tensor vw))))
  | copairing_comul : Relation 0 3 (ww.comp (iw.tensor Δw))
      (ww.comp (((iw.tensor ww).tensor iw).comp (μw.tensor (.id 2))))
  | ribbonInv_comul : Relation 1 2 (v'w.comp Δw)
      (Δw.comp ((Word.braidInv 1 1).comp (monodromyWord.comp (v'w.tensor v'w))))
  | braiding_eq : Relation 2 2
      ((((ww.tensor iw).comp (iw.tensor μw)).tensor ((iw.tensor ww).comp (μw.tensor iw))).comp
        (((Sw.tensor (monodromyWord.comp ((Word.braidInv 1 1).comp monodromyWord))).tensor Sw).comp
          (μw.tensor μw)))
      (.braid 1 1)

/-- Tensor powers of the generator with words modulo the axioms of a BP Hopf algebra, stacking,
juxtaposition and the crossings of blocks, in one package. -/
abbrev bundle :
    Σ' (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C), BraidedCategory C :=
  ⟨Presented Relation, Presented.category, Presented.monoidalCategory, Presented.braidedCategory⟩

end FreeBPHopfCat

/-- The strict braided monoidal category freely generated by a BP Hopf algebra: an object is a
tensor power of the generator, a morphism a word in the structure morphisms, the crossings and
their inverses, up to the axioms of a BP Hopf algebra and of a braided monoidal category.  Its
category, strict monoidal and braided structures are those of the presented category.

See more: bbrp-algebraic-presentation-4 p.20
Convention: `PROB.Presented` for the relations of a BP Hopf algebra, so its strict braided monoidal structure is `PROB.Presented.braidedCategory`: tensor adds ranks, the braiding is the crossing of blocks. -/
abbrev FreeBPHopfCat : Type :=
  FreeBPHopfCat.bundle.1

namespace FreeBPHopfCat

open PROB PROB.Presented

/-- The generating object, whose tensor powers are all objects.

See more: bbrp-algebraic-presentation-4 p.20 -/
abbrev gen : FreeBPHopfCat :=
  ⟨1⟩

/-- The two relations that present the free category on a factorizable anomaly-free BP Hopf algebra
as a quotient of the free category: the axioms `(f)` and `(n)`, written for the generator.  For
an arbitrary BP Hopf algebra the properties are `BPHopfObj.IsFactorizable` and
`BPHopfObj.IsAnomalyFree`.

See more: bbrp-algebraic-presentation-4 p.25
Convention: the axioms (f) and (n) at the generator of the free category, as the relations that are imposed to form its quotient; they are no predicate on BP Hopf algebras, which are `BPHopfObj.IsFactorizable` and `BPHopfObj.IsAnomalyFree`. -/
inductive FactorizableRelation : HomRel FreeBPHopfCat
  | factorizable : FactorizableRelation (X := ⟨0⟩) (Y := ⟨1⟩)
      (homMk (ww.comp (lamw.tensor iw))) (homMk Lamw)
  | anomalyFree : FactorizableRelation (X := ⟨0⟩) (Y := ⟨0⟩)
      (homMk (ηw.comp (vw.comp lamw))) (homMk (.id 0))

end FreeBPHopfCat

/-- The strict braided monoidal category freely generated by a factorizable, anomaly-free BP Hopf
algebra: the quotient of `FreeBPHopfCat` by the monoidal congruence generated by `(f)` and `(n)`.
The tensor product, the braiding and the coherence isomorphisms are those of representatives, so
associators and unitors are identities between equal objects as in `FreeBPHopfCat`.

See more: bbrp-algebraic-presentation-4 p.8
See more: bbrp-algebraic-presentation-4 p.25
Convention: a category is a type of objects with instances; the type here has the instances `category`, `monoidalCategory` and `braidedCategory` declared with it, which make it the strict braided monoidal category. -/
def FreeFactorizableBPHopfCat : Type :=
  CategoryTheory.Quotient (HomRel.WhiskerClosure FreeBPHopfCat.FactorizableRelation)

namespace FreeFactorizableBPHopfCat

instance category : Category FreeFactorizableBPHopfCat :=
  CategoryTheory.Quotient.category _

/-- Juxtaposition in the quotient. -/
instance monoidalCategory : MonoidalCategory FreeFactorizableBPHopfCat :=
  CategoryTheory.Quotient.monoidalCategory _

/-- The braiding of the quotient, that of the free category on a BP Hopf algebra.

See more: bbrp-algebraic-presentation-4 p.8 -/
instance braidedCategory : BraidedCategory FreeFactorizableBPHopfCat :=
  CategoryTheory.Quotient.braidedCategory _

/-- The quotient functor from the free category on a BP Hopf algebra.  It is strong monoidal by
`quotientFunctor_monoidal` and braided by `quotientFunctor_braided`.

See more: bbrp-algebraic-presentation-4 p.7
See more: bbrp-algebraic-presentation-4 p.8 -/
def quotientFunctor : FreeBPHopfCat ⥤ FreeFactorizableBPHopfCat :=
  CategoryTheory.Quotient.functor _

instance quotientFunctor_monoidal : quotientFunctor.Monoidal :=
  CategoryTheory.Quotient.functorMonoidal _

/-- The quotient functor is braided.

See more: bbrp-algebraic-presentation-4 p.8 -/
instance quotientFunctor_braided : quotientFunctor.Braided :=
  CategoryTheory.Quotient.functorBraided _

instance quotientFunctor_full : quotientFunctor.Full :=
  CategoryTheory.Quotient.full_functor _

/-- The generating object, the image of that of the free category on a BP Hopf algebra.

See more: bbrp-algebraic-presentation-4 p.8 -/
abbrev gen : FreeFactorizableBPHopfCat :=
  quotientFunctor.obj FreeBPHopfCat.gen

end FreeFactorizableBPHopfCat

end CategoryTheory
