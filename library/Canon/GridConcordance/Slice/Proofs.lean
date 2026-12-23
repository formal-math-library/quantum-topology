/-
The invariant τ of slice knots: proof.
-/
import Canon.GridConcordance.Slice.Statements
import Canon.KnotFloer.Tau.Proofs.ConcordanceInvariance
import Canon.KnotFloer.Tau.Proofs.SliceBound
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.GridConcordance.Invariance.TauSum
import Canon.Lemmas.GridConcordance.Slice.ConcordanceSum
import Canon.Lemmas.Knot.SphereConnectedSum

/-!
# Proof that slice knots have `τ = 0`

A slice surface of genus `g` is cut into a movie of births, saddles and deaths, along which the
levels with a class move by at most `g`; a concordance gives such a movie of Euler characteristic
zero.  That the difference of concordant knots bounds a disc is
`GridConcordance.isSlice_of_concordant`.

## Main results

* `GridConcordance.isGridTau_zero_of_isSlice_and_eq_of_concordant_proved`
-/

open scoped Manifold
open Metric

namespace GridConcordance

/-- **Slice knots have `τ = 0`**: `τ` is additive and odd under `K ↦ -K`, `|τ|` is at most the
four-ball genus, and concordant knots have equal `τ` and a slice difference.

Route: Ozsváth and Szabó deduce the bound from their genus inequality for the four-ball
(cobordism maps of surgeries) and a reflection, and concordance invariance from additivity.
Additivity and the change of sign are read, as there, from the complexes of connected sums and
mirror images (`GridConcordance.isGridTau_connectedSum`, `isGridTau_sphereMirror_reverse`), here
on grid diagrams.  The departures: both inequalities of `GridConcordance.abs_le_fourBallGenus_of_isGridTau` come from the
movie of a slice surface on grid diagrams and from its reverse, so neither the genus inequality
nor the sign change of `τ` under mirroring is used; equality for concordant knots is
`Grid.eq_of_isHatTau_of_concordant`, read from the movie of the annulus, in place of additivity;
the difference is slice by `GridConcordance.isSlice_of_concordant`. -/
theorem isGridTau_zero_of_isSlice_and_eq_of_concordant_proved :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃! m : ℤ, KnotFloer.IsGridTau K m) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
          ∀ K (a b : ℤ), Knot.IsSphereConnectedSum K₁ K₂ K → KnotFloer.IsGridTau K₁ a →
            KnotFloer.IsGridTau K₂ b → KnotFloer.IsGridTau K (a + b)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        KnotFloer.IsGridTau K m → KnotFloer.IsGridTau K.sphereMirror.reverse (-m)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        KnotFloer.IsGridTau K m → |m| ≤ (Knot.fourBallGenus K : ℤ)) ∧
      (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, Knot.IsSlice K →
        KnotFloer.IsGridTau K 0 ∧ ∀ m : ℤ, KnotFloer.IsGridTau K m → m = 0) ∧
      ∀ K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Knot.Concordant K₀ K₁ →
          (∃ K, Knot.IsSphereConnectedSum K₀ K₁.sphereMirror.reverse K) ∧
            (∀ K, Knot.IsSphereConnectedSum K₀ K₁.sphereMirror.reverse K → Knot.IsSlice K) ∧
            (∃ m : ℤ, KnotFloer.IsGridTau K₀ m ∧ KnotFloer.IsGridTau K₁ m) ∧
            ∀ m₀ m₁ : ℤ, KnotFloer.IsGridTau K₀ m₀ → KnotFloer.IsGridTau K₁ m₁ → m₀ = m₁ := by
  have eq_tau : ∀ {K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      {m₀ m₁ : ℤ}, Knot.Concordant K₀ K₁ → KnotFloer.IsGridTau K₀ m₀ →
        KnotFloer.IsGridTau K₁ m₁ → m₀ = m₁ := by
    intro K₀ K₁ m₀ m₁ h h₀ h₁
    obtain ⟨n, G, hG⟩ := h₀.1
    obtain ⟨n', G', hG'⟩ := h₁.1
    exact Grid.eq_of_isHatTau_of_concordant h hG hG' (h₀.2 n G hG) (h₁.2 n' G' hG')
  obtain ⟨τ, hτ⟩ := Grid.exists_tauFunction
  have ht : ∀ K, KnotFloer.IsGridTau K (τ K) := fun K => ⟨(hτ K).2, (hτ K).1⟩
  refine ⟨fun K => ⟨τ K, ht K, fun m hm => ?_⟩,
    fun K₁ K₂ => ⟨Knot.exists_isSphereConnectedSum K₁ K₂,
      fun K a b hK h₁ h₂ => isGridTau_connectedSum hK h₁ h₂⟩,
    fun K m hm => isGridTau_sphereMirror_reverse hm,
    fun K m hm => abs_le_fourBallGenus_of_isGridTau hm, fun K hs => ?_, fun K₀ K₁ h => ?_⟩
  · obtain ⟨n, G, hG⟩ := hm.1
    exact ((hm.2 n G hG).2).unique (((ht K).2 n G hG).2)
  · refine ⟨isGridTau_zero_of_isSlice hs, fun m hm => ?_⟩
    obtain ⟨n, G, hG⟩ := hm.1
    exact eq_zero_of_isHatTau_of_isSlice hs hG (hm.2 n G hG)
  · exact ⟨Knot.exists_isSphereConnectedSum _ _, fun K hK => isSlice_of_concordant h hK,
      ⟨τ K₀, ht K₀, eq_tau h (ht K₀) (ht K₁) ▸ ht K₁⟩, fun _ _ => eq_tau h⟩

end GridConcordance
