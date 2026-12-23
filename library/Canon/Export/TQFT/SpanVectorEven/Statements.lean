/-
Links with even winding about every hole span the state spaces at odd roots of unity.
-/
import Canon.Export.TQFT.StandardStateSpace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Spanning by links of even class
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **Links of even class span at odd roots of unity.**  Let `K` be a field, `A` a primitive
`N`-th root of unity with `N ≥ 3` odd and take standard handlebodies of the genera `genera` in
`ℝ³`.  Then the vectors of the links of sign `+1` at every hole span the state space; equivalently
those of the links with an even winding number about every hole do.

Catalogue: qt-thm-w-export-span-vector-even-eq-top
Convention: the hypothesis that for every hole some endomorphism adds a longitude is omitted, since it always holds (`Export.exists_longitude_operator`), so the statement is the stronger one. -/
theorem span_vector_even_eq_top (genera : List ℕ) (K : Type*) [Field K] (A : Kˣ) (N : ℕ)
    (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N) :
    Submodule.span K {v : StandardStateSpace genera K A |
        ∃ L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
          (∀ k j, holeSign L k j = 1) ∧ StandardStateSpace.ofLink K A L = v} = ⊤ ∧
      Submodule.span K {v : StandardStateSpace genera K A |
        ∃ L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
          (∀ (n : ℕ) (c : Fin n → C(Circle, standardHandlebodies genera)), L.HasCores c →
            ∀ k j, Even (∑ i, holeWinding k j (c i))) ∧
          StandardStateSpace.ofLink K A L = v} = ⊤ := sorry

end Export

end
