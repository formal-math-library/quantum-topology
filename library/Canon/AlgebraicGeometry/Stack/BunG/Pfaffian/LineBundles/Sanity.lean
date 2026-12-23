import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian.LineBundles
import Canon.Lemmas.ComplementaryLemmas.Pfaffian.Unique
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant

/-!
# Tests for Pfaffian line bundles
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

open ClassicalLanglands StackModule ComplementaryLemmas

/-- The hyperbolic plane as a representation of the multiplicative group, which is `SO_2`.
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
def hyperbolicRepresentation (k : Type u) [Field k] :
    SpecialOrthogonalRep k (AddMonoidAlgebra k ℤ) where
  rep := FurtherNotions.TwistedBundle.hyperbolicPlane k
  form := FurtherNotions.TwistedBundle.hyperbolicForm k
  symm := FurtherNotions.TwistedBundle.hyperbolicForm_symm (k := k)
  bijective := FurtherNotions.TwistedBundle.bijective_hyperbolicForm k
  invariant := FurtherNotions.TwistedBundle.pairTensor_hyperbolicForm (k := k)
  det_eq_one := ⟨2, _, FurtherNotions.TwistedBundle.det_coeff_hyperbolicPlane⟩

namespace Bun.PfaffianLineBundles

variable {k : Type u} [Field k] [Invertible (2 : k)] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {R : ResidueCover C.hom} {W : SpecialOrthogonalRep k H}

/-- The fixed line `Pf(W ⊗ L)` is trivial, so that the line bundle `Pf_L` is isomorphic to
`P ↦ Pf(W_P ⊗ L)`.
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
theorem nonempty_normalised_iso (D : PfaffianLineBundles R W)
    (L : SatakeTheory.CanonicalSquareRoot C.hom) : Nonempty (D.normalised L ≅ D.pf L) := by
  have hM : Scheme.Modules.IsLocallyFreeOfRank 1 (D.trivialValue L) :=
    (D.isLineBundle_pf L).isLocallyFree _
  refine (IsLineBundle.class_eq_iff _ (D.isLineBundle_pf L)).1
    ((class_tensor_const_dual (D.isLineBundle_pf L) hM).trans ?_)
  rw [Bun.constClass_eq_one, inv_one, mul_one]

/-- The line bundle `Pf_L` is determined up to isomorphism.
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
theorem nonempty_normalised_iso_normalised (D D' : PfaffianLineBundles R W)
    (L : SatakeTheory.CanonicalSquareRoot C.hom) : Nonempty (D.normalised L ≅ D'.normalised L) := by
  obtain ⟨a⟩ := D.nonempty_normalised_iso L
  obtain ⟨b⟩ := nonempty_pf_iso D D' L
  obtain ⟨c⟩ := D'.nonempty_normalised_iso L
  exact ⟨a ≪≫ b ≪≫ c.symm⟩

/-- The line bundle `Pf_L` is a square root of `ν`.
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
theorem nonempty_normalised_square [IsAlgClosed k] (D : PfaffianLineBundles R W)
    (L : SatakeTheory.CanonicalSquareRoot C.hom) :
    Nonempty ((D.normalised L).tensor (D.normalised L) ≅ pfaffianNu W) := by
  have hL := StatementNotions.isLocallyFreeOfRank_one L.lineBundle.property
  obtain ⟨n, b, hb⟩ := W.det_eq_one
  obtain ⟨c⟩ := D.nonempty_normalised_iso L
  obtain ⟨s⟩ := D.nonempty_square L
  obtain ⟨a⟩ := FurtherNotions.NormalisedDet.nonempty_iso_detCohomologyModule hL.isVectorBundle W.rep
  obtain ⟨t⟩ := FurtherNotions.NormalisedDet.nonempty_twist_iso hL W.rep b hb
  exact ⟨tensorIsoOfIso c c ≪≫ s ≪≫ a.symm ≪≫ t⟩

end Bun.PfaffianLineBundles

end AlgebraicGeometry

end
