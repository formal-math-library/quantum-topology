/-
The dimension of the intersection Floer homology of decorated curves.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass
import Canon.Lemmas.FurtherNotions.CurveFloer.DimensionFormula

/-!
# The dimension of the intersection Floer homology of decorated curves

Hanselman, Rasmussen and Watson define the intersection Floer homology of two decorated curves that
are not periodic as the vector space over `F₂` of the dimension

`k k' #(γ ∩ γ') + 2 n (k k' - rk (A ⊗ A' + I))`,

with the geometric intersection number `#(γ ∩ γ')` and with `n = 1` for parallel curves and `n = 0`
otherwise, and that of two collections as the direct sum over the pairs of their curves.  The
homology of the complex of bigons is the vector space of this dimension.

## Main results

* `BorderedFloer.exists_finrank_floerHomology`: two curves.
* `BorderedFloer.finrank_floerHomology_eq_sum`: two collections.
-/

open Module
open scoped Kronecker

noncomputable section

namespace BorderedFloer

variable {K K' : ℝ × ℝ → ℝ × ℝ}

/-- **The intersection Floer homology of two curves that are not periodic has the dimension
`k k' N + 2 n (k k' - rk (A ⊗ A' + I))`.**  Here `N` is the geometric intersection number, the least
number of crossings of transverse immersed curves in the two free homotopy classes.  If the curves
are parallel, `n` is `1`, and the automorphism of a curve that runs in the opposite direction is
inverted; otherwise `n` is `0`. -/
theorem exists_finrank_floerHomology {c c' : DecoratedCurve} {C C' : Fin 1 → DecoratedCurve}
    (hp : ¬ c.IsPeriodic) (hp' : ¬ c'.IsPeriodic) (h : IsAdmissiblePair (fun _ => c) fun _ => c')
    (hC : ∀ i, (C i).IsImage K c) (hC' : ∀ i, (C' i).IsImage K' c') :
    ∃ N, IsLeast {n | ∃ δ δ', IsImmersedCurve δ ∧ IsImmersedCurve δ' ∧
        IsFreelyHomotopic c.curve δ ∧ IsFreelyHomotopic c'.curve δ' ∧ IsTransverse δ δ' ∧
          (intersectionParameters δ δ').ncard = n} N ∧
      (∀ ε : ℤˣ, IsFreelyHomotopic c.curve (fun t => c'.curve (ε * t)) →
        finrank (ZMod 2) (floerHomology _ _ h hC hC') = c.rank * c'.rank * N +
          2 * (c.rank * c'.rank - (c.monodromy.1 ⊗ₖ (c'.monodromy ^ (ε : ℤ)).1 + 1).rank)) ∧
      ((∀ ε : ℤˣ, ¬ IsFreelyHomotopic c.curve fun t => c'.curve (ε * t)) →
        finrank (ZMod 2) (floerHomology _ _ h hC hC') = c.rank * c'.rank * N) := by
  obtain ⟨N, hN, h₁, h₂, h₃⟩ := FurtherNotions.CurveFloer.exists_finrank_bigonHomology (hC 0).1
    (hC' 0).1 (fun hc => hp (CurvePosition.isPeriodic_of_isPulledTight (hC 0).1 hc))
    (fun hc => hp' (CurvePosition.isPeriodic_of_isPulledTight (hC' 0).1 hc)) h
  refine ⟨N, hN, fun ε hε => ?_, fun hε => h₃ (by simpa using hε 1) (by simpa using hε (-1))⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact (h₁ (by simpa using hε)).trans (by simp)
  · exact (h₂ (by simpa using hε)).trans (by simp)

/-- **The intersection Floer homology of two collections is the direct sum over the pairs of their
curves.** -/
theorem finrank_floerHomology_eq_sum {r r' : ℕ} {C D : Fin r → DecoratedCurve}
    {C' D' : Fin r' → DecoratedCurve} (h : IsAdmissiblePair D D') (hC : ∀ i, (C i).IsImage K (D i))
    (hC' : ∀ j, (C' j).IsImage K' (D' j)) :
    finrank (ZMod 2) (floerHomology D D' h hC hC') = ∑ i, ∑ j, finrank (ZMod 2)
      (floerHomology (fun _ : Fin 1 => D i) (fun _ : Fin 1 => D' j) (fun _ _ => h i j)
        (fun _ => hC i) fun _ => hC' j) :=
  FurtherNotions.CurveFloer.finrank_bigonHomology_eq_sum D D' h

end BorderedFloer
