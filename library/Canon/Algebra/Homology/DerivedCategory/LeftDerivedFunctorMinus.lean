import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

open CategoryTheory

namespace CochainComplex.Minus

variable (C : Type*) [Category* C] [Abelian C]

/-- The setup for left derived functors on bounded-above complexes, in the
opposite encoding: the localizer morphism (relative to quasi-isomorphisms) given by the
inclusion of bounded-above complexes of projective objects of `C` into bounded-above
complexes of `C`, realised as the opposite of Mathlib's injective localizer morphism
`CochainComplex.Plus.localizerMorphism Cᵒᵖ`, whose source is
`(CochainComplex.Plus (InjectiveObject Cᵒᵖ))ᵒᵖ` and whose target is
`(CochainComplex.Plus Cᵒᵖ)ᵒᵖ`. When `C` has enough projectives it is a
`LocalizerMorphism.IsLeftDerivabilityStructure` (Mathlib instance for `Φ.op`).

Catalogue: rt-ops-con-left-derived-functor-minus. -/
abbrev localizerMorphismOp := (Plus.localizerMorphism Cᵒᵖ).op

end CochainComplex.Minus
