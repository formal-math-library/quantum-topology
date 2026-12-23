/-
Links with even winding about every hole span the state spaces at odd roots of unity: proof.
-/
import Canon.Bridge.Proofs.Export.TQFT.StandardEvenSpan
import Canon.Export.TQFT.SpanVectorEven.Statements
import Canon.Lemmas.Export.TQFT.LongitudeOperator

/-!
# Spanning by links of even class: proof

* `Export.span_vector_even_eq_top_proved`: the theorem.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

-- The further imports offer second instances for the smooth line; keep those of the statement.
attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- Links of even class span the state spaces at odd roots of unity.

Route: adding a longitude round a hole is an operator, for it is squeezing the slabs downwards
and putting a fixed longitude in the space above (`Export.exists_longitude_operator`).
The colour `N - 2` of a longitude is the identity at a root of odd order `N` and an odd
number of longitudes changes the parity of winding round their hole and no other
(`Canon.BHMVPlanar.span_vector_even_eq_top`).  The two parts of the library have one standard handlebody,
isomorphic state spaces and the same parities of winding
(`Export.exists_linearEquiv_standardStateSpace`, `Export.neg_one_pow_sum_holeWinding`), and a
vertical band above a link is a longitude above it (`Export.adds_longitude`). -/
theorem span_vector_even_eq_top_proved (genera : List ℕ) (K : Type*) [Field K] (A : Kˣ) (N : ℕ)
    (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N) :
    Submodule.span K {v : StandardStateSpace genera K A |
        ∃ L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
          (∀ k j, holeSign L k j = 1) ∧ StandardStateSpace.ofLink K A L = v} = ⊤ ∧
      Submodule.span K {v : StandardStateSpace genera K A |
        ∃ L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
          (∀ (n : ℕ) (c : Fin n → C(Circle, standardHandlebodies genera)), L.HasCores c →
            ∀ k j, Even (∑ i, holeWinding k j (c i))) ∧
          StandardStateSpace.ofLink K A L = v} = ⊤ :=
  span_even_standardStateSpace genera K A N hN hN3 hA fun k j => by
    obtain ⟨T, hT⟩ := exists_longitude_operator genera K A k j
    exact ⟨T, fun L C W h w hw hlo hhi hC habove hW =>
      hT L W ⟨C, h, w, ⟨hw, hlo, hhi, hC⟩, habove, hW⟩⟩

end Export

end
