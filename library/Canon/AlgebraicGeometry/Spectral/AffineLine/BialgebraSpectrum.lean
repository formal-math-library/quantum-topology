import Canon.AlgebraicGeometry.Spectral.AffineLine.TensorPowers
import Canon.AlgebraicGeometry.Spectral.CartierDuality.Functor

/-!
# The spectrum of a bialgebra

A commutative and cocommutative bialgebra `H` of a symmetric monoidal ∞-category `C` has a
spectrum, the functor `B ↦ Map(H, B)` on commutative algebras of `C` with values in commutative
monoids of spaces. The product of `f, g : H → B` is the comultiplication `H → H ⊗ H` followed by
the map `H ⊗ H → B` with restrictions `f` and `g`.

The tensor product of commutative algebras is their coproduct. So the powers `⟨n⟩ ↦ H^{⊗n}`, with
the comultiplication and the counit of `H`, form one functor `N(Fin∗)ᵒᵖ ⟶ CAlg(C)`, and the
spectrum is `(B, ⟨n⟩) ↦ Map(H^{⊗n}, B)`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace ComplementaryLemmas

/-- The spectrum of a commutative coalgebra `A` of a symmetric monoidal ∞-category `D` whose tensor
product is the coproduct: the functor `B ↦ Map(A, B)` on `D` with values in commutative monoids of
spaces, whose product comes from the comultiplication of `A`. As a functor of `(B, ⟨n⟩)` it is
`Map(A^{⊗n}, B)`.
See more: Lurie, Elliptic Cohomology I, Variant 3.4.2 (The Spectrum of a Bialgebra).
Catalogue: ht-def-spectrum-of-a-bialgebra-object-as-a-cmon-valued-functor. -/
structure CoalgebraSpectrum {X : SSet.{u}} {q : X ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ}
    (A : CommCoalgebraObject q) where
  /-- The tensor product of `D`, which makes `⟨n⟩ ↦ A^{⊗n}` a functor. -/
  tensor : TensorOfTuples q
  /-- The total space over `D × N(Fin∗)`. -/
  total : SSet.{u}
  /-- The functor `D × N(Fin∗) → S`, as a left fibration. -/
  proj : total ⟶ fiber q (finPointedOpVertex 1) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)
  /-- The values are commutative monoids. -/
  isCMonValued : IsCMonValued proj
  /-- The comparison with `(B, ⟨n⟩) ↦ Map(A^{⊗n}, B)`. -/
  comparison : total ⟶ mapsFromTotal (A.sec ≫ tensor.toMap)
  /-- The comparison is an equivalence over `D × N(Fin∗)`. -/
  isEquiv : IsFiberHomotopyEquiv proj (mapsFrom (A.sec ≫ tensor.toMap)) comparison

end ComplementaryLemmas

namespace SSet

variable {E : SSet.{u}}
  (r : E ⟶ nerve (AsSmall.{u} FinBasedSet.Skel) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)

/-- The spectrum `Spec_C(H) : CAlg(C) → CMon` of a bialgebra `H` of `C`: the functor
`B ↦ Map_{CAlg(C)}(H, B)` with the product that comes from the comultiplication of `H`. A
bialgebra is a commutative coalgebra of `CAlg(C)`, and the tensor product of `CAlg(C)` is the
coproduct.
See more: Lurie, Elliptic Cohomology I, Variant 3.4.2 (The Spectrum of a Bialgebra).
Catalogue: ht-def-spectrum-of-a-bialgebra-object-as-a-cmon-valued-functor. -/
abbrev BialgebraObject.SpecLift (H : BialgebraObject r) : Type (u + 1) :=
  ComplementaryLemmas.CoalgebraSpectrum H

/-- The bialgebra `Sym*_C 1`, the free commutative algebra on the unit with the comultiplication
that sends the generator `t` to `t ⊗ t`: a bialgebra `H` with an equivalence `A¹ ≃ Spec_C(H)` of
functors from `CAlg(C)` to commutative monoids. On underlying spaces the equivalence says
`Map_C(1, B) ≃ Map_{CAlg(C)}(H, B)`, so `H` is free on `1`. On products it fixes the
comultiplication, since `A¹(B)` multiplies maps `1 → B` by the product of `B`.
See more: Lurie, Elliptic Cohomology I, Remark 3.3.6, final sentence.
See more: Lurie, Elliptic Cohomology I, Example 3.5.4.
Catalogue: ht-con-the-unit-bialgebra-sym-c-1. -/
structure FreeOnUnitBialgebra (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a}) where
  /-- The bialgebra `H`. -/
  bialg : BialgebraObject r
  /-- Its spectrum. -/
  spectrum : bialg.SpecLift
  /-- The comparison `A¹ ≃ Spec_C(H)`. -/
  comparison : affineLineTotal r u ⟶ spectrum.total
  /-- The comparison is an equivalence over `CAlg(C) × N(Fin∗)`. -/
  isFree : IsFiberHomotopyEquiv (affineLine r u) spectrum.proj comparison

end SSet

end
