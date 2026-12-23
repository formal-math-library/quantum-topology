/-
Rasmussen's invariant differs from twice τ: proof.
-/
import Canon.Knot.WhiteheadDouble.Proofs
import Canon.Knot.WhiteheadDouble.Proofs.GridTau
import Canon.KnotFloer.Tau.Proofs.ConcordanceInvariance
import Canon.KnotFloer.Tau.Proofs.TauTorus

/-!
# `s` and `2τ` differ

* `Knot.exists_whiteheadDouble_rasmussenInvariant_ne_two_mul_tau_proved`.
-/

open scoped Manifold

namespace Knot

/-- **Rasmussen's `s` differs from `2τ`.**

Route: as in Hedden and Ording, the witness is the 2-twisted positive double of the trefoil.  They
read `s = 2` off its Khovanov homology, which a program computed, and the bound by the genus; here
it is `Knot.rasmussenInvariant_whiteheadDouble_trefoil_proved`, which needs neither.  For `τ = 0`
they start from a double that is a `(1, 1)` knot, by the method of Goda, Matsuda and Morifuji, and
pass to the untwisted one, whose groups are due to Eftekhary, by skein exact sequences with the
Hopf link and the bounds for `τ` under changes of crossings.  None of these is used: the hat complex
of a grid of size eleven has a class of level `0` and none of a lower one
(`Knot.TrefoilDouble.hasHatCycle_codeGrid`), which gives
`MixedLemmas.Knot.isGridTau_zero_of_isWhiteheadDouble_trefoil`.

Departure: `τ` is that of grid diagrams.  It is a function on knots by Cromwell's theorem
(`Grid.exists_tauFunction`), it is unchanged under concordance because cluster families of the hat
complex are carried along a movie of plane diagrams (`Grid.eq_of_isHatTau_of_concordant`), and its
values on torus knots come from explicit grids and the change of level by a letter of a braid word
(`Grid.rasmussenInvariant_torusKnot_eq_two_mul`, with Rasmussen's values of `s`), in place of the
surgery formulas of Ozsváth and Szabó. -/
theorem exists_whiteheadDouble_rasmussenInvariant_ne_two_mul_tau_proved :
    ∃ τ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ,
      (∀ K, KnotFloer.IsGridTau K (τ K)) ∧
      (∀ K K', Concordant K K' → τ K = τ K' ∧ rasmussenInvariant K = rasmussenInvariant K') ∧
      (∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Even (rasmussenInvariant K)) ∧
      (∀ (p q : ℤ) (h : Int.gcd p q = 1),
        rasmussenInvariant (torusKnot p q h) = 2 * τ (torusKnot p q h)) ∧
      ∃ (J K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool),
        IsWhiteheadDouble (Manifold.sphereOrientation 3) J t b K ∧
          rasmussenInvariant K ≠ 2 * τ K := by
  obtain ⟨τ, hτ⟩ := Grid.exists_tauFunction
  refine ⟨τ, fun K => ⟨(hτ K).2, (hτ K).1⟩, fun K K' h => ⟨?_, h.rasmussenInvariant_eq⟩,
    rasmussenInvariant_even,
    Grid.rasmussenInvariant_torusKnot_eq_two_mul fun K => (hτ K).1, ?_⟩
  · obtain ⟨hG, n, G, hP⟩ := hτ K
    obtain ⟨hG', n', G', hP'⟩ := hτ K'
    exact Grid.eq_of_isHatTau_of_concordant h hP hP' (hG n G hP) (hG' n' G' hP')
  · have h : Int.gcd 2 3 = 1 := by norm_num
    obtain ⟨⟨D, hD⟩, hs⟩ := rasmussenInvariant_whiteheadDouble_trefoil_proved h
    obtain ⟨hG, n, G, hP⟩ := hτ D
    obtain ⟨_, h₁⟩ := hG n G hP
    obtain ⟨_, h₂⟩ :=
      (MixedLemmas.Knot.isGridTau_zero_of_isWhiteheadDouble_trefoil h (Or.inl hD)).2 n G hP
    exact ⟨_, D, 2, true, hD, by rw [hs D hD, h₁.unique h₂]; norm_num⟩

end Knot
