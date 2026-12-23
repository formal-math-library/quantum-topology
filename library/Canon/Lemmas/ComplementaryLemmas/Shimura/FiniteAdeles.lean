/-
The topology of the finite adeles of `ℚ`.
-/
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# The topology of the finite adeles of the rational numbers

The ring of finite adeles of `ℚ` is Hausdorff, locally compact and totally disconnected, because
each completion is isomorphic to a field of `p`-adic numbers.
-/

open IsDedekindDomain Rat.HeightOneSpectrum
open scoped IsDedekindDomain.FiniteAdeleRing RestrictedProduct

namespace ComplementaryLemmas.FiniteAdeles

/-- The finite adeles embed into the product of all completions. -/
theorem continuous_apply : Continuous fun (x : 𝔸ᶠ[ℤ, ℚ]) v => x v :=
  RestrictedProduct.continuous_coe (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) (𝓕 := Filter.cofinite)

/-- The finite adeles are a Hausdorff space. -/
instance t2Space : T2Space 𝔸ᶠ[ℤ, ℚ] :=
  .of_injective_continuous DFunLike.coe_injective continuous_apply

/-- The finite adeles are totally disconnected. -/
instance totallyDisconnectedSpace : TotallyDisconnectedSpace 𝔸ᶠ[ℤ, ℚ] := by
  have (v : HeightOneSpectrum ℤ) : TotallyDisconnectedSpace (v.adicCompletion ℚ) :=
    have : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
    (adicCompletion.padicEquiv v).toHomeomorph.symm.totallyDisconnectedSpace
  exact ⟨isTotallyDisconnected_of_image continuous_apply.continuousOn DFunLike.coe_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- The finite adeles are locally compact. -/
instance locallyCompactSpace : LocallyCompactSpace 𝔸ᶠ[ℤ, ℚ] := by
  have hp (v : HeightOneSpectrum ℤ) : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  have (v : HeightOneSpectrum ℤ) : LocallyCompactSpace (v.adicCompletion ℚ) :=
    (adicCompletion.padicEquiv v).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have (v : HeightOneSpectrum ℤ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
    have h := (adicCompletion.padicEquiv v).toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall 0 1)
    refine isCompact_iff_compactSpace.1 (h.of_isClosed_subset
      (Valued.isClosed_valuationSubring _) fun x hx => ?_)
    simpa using (adicCompletion.padicEquiv_bijOn v).mapsTo hx
  have : Fact (∀ v : HeightOneSpectrum ℤ,
      IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  exact inferInstanceAs (LocallyCompactSpace
    (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))

end ComplementaryLemmas.FiniteAdeles
