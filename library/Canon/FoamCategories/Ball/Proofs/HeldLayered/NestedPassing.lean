/-
Rigidity over a smaller disc from that over a larger one, by twins redrawn over both.
-/
import Canon.FoamCategories.Ball.Proofs.OuterPassing
import Canon.FoamCategories.Ball.Proofs.RigidPassing

/-!
# Rigidity from nested twins

Twins over a disc and twins with the same insides that are twins over a larger disc too differ
only outside the smaller disc, both in the same way.  So the comparisons pass the tangle maps of
the smaller disc, and these are tangle maps of the larger: rigidity there gives it here.

## Main results

* `FloerLinks.LocalMaps.isRigidAt_of_nestedTwins`: **rigidity comes down to the smaller disc.**
-/

noncomputable section

open CategoryTheory FoamCat Set

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- **Rigidity comes down to a smaller disc along twins redrawn over both.** -/
theorem isRigidAt_of_nestedTwins (hC : HasComparisons N) (hT : HasTangleAlgebra N) (hN : 0 < N)
    {L L' : Canon.Link} (hL : L.IsGeneric) (hL' : L'.IsGeneric) {c : ℝ × ℝ} {r r₁ : ℝ}
    {E E₁ : Drawn L} {B B₁ : Drawn L'} {o o₁ : ℝ × ℝ} {ρ ρ₁ : ℝ} {m m₁ n₁ : ℕ} {d : ℤ}
    (htw : IsTwin c r E B o ρ m) (htw₁ : IsTwin c r E₁ B₁ o ρ m₁)
    (hinE : SameInside E.diagram E₁.diagram (Canon.roundDisc o ρ) m m₁)
    (hinB : SameInside B.diagram B₁.diagram (Canon.roundDisc o ρ) m m₁)
    (hchE : EqOn E.chart E₁.chart (Canon.roundDisc o ρ))
    (hchB : EqOn B.chart B₁.chart (Canon.roundDisc o ρ))
    (htw' : IsTwin c r₁ E₁ B₁ o₁ ρ₁ n₁)
    (hsub : Canon.roundDisc o ρ ⊆ Canon.roundDisc o₁ ρ₁) (hle : n₁ ≤ m₁)
    (h : TangleMaps.IsRigidAt N E₁.diagram B₁.diagram (Canon.roundDisc o₁ ρ₁) n₁ d) :
    TangleMaps.IsRigidAt N E.diagram B.diagram (Canon.roundDisc o ρ) m d := by
  have hint : (interior (Canon.roundDisc o ρ))ᶜ ⊆ (Canon.openRoundDisc o ρ)ᶜ :=
    compl_subset_compl.2 (interior_roundDisc_eq htw.radius_pos.ne').ge
  refine isRigidAt_of_passesDisc hN htw₁.agree hinE hinB
    (ε := (comparisonIso hC hL E E₁).hom) (χ := (comparisonIso hC hL' B B₁).hom)
    (fun d' f tf hf ht => ?_) fun p f g hf hg hfp hgp =>
      h p f g (hT.enlarge hsub hle htw'.agree hf) (hT.enlarge hsub hle htw'.agree hg) hfp hgp
  obtain ⟨g, hg⟩ := ht _ _ m₁ htw₁.agree hinE hinB
  exact ⟨g, hg, hasOuterPassing N hL hL' htw.agree htw₁.agree hinE hinB hchE hchB
    (htw.eqOn.mono hint) (htw₁.eqOn.mono hint) ht hf hg
    (isComparison_comparisonIso hC hL E E₁) (isComparison_comparisonIso hC hL' B B₁)⟩

end FloerLinks.LocalMaps

end
