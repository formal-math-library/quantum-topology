import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Assembly
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwistedCircleValue
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# Uniqueness of the values of the LMO invariant

For a group-like associator a bottom-top q-tangle in a homology cube has at most one value of the
Kontsevich–LMO invariant, and a cobordism with words at its ends at most one unnormalised one.

## Main results

* `FiniteTypeFoundations.IsKontsevichLMOValue.unique`
* `FiniteTypeFoundations.IsUnnormalizedLMOValue.unique`
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord

variable {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- Tangles that present equivalent cobordisms have the same values. -/
theorem IsKontsevichLMOValue.eq_of_presents (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {M M' : Cobordism g f} (hM : M.Equivalent M') {T T' : BottomTopTangle g f} (hT : T.Presents M)
    (hT' : T'.Presents M') {wt wb : NonAssocWord Bool} {z z' : JacobiSeries ℚ (ArcIndex g f)}
    (h : IsKontsevichLMOValue Φ T wt wb z) (h' : IsKontsevichLMOValue Φ T' wt wb z') : z = z' := by
  obtain ⟨-, k, S, Lk, D, hS, -, hD, ht, hb, hv⟩ := h
  obtain ⟨-, k', S', Lk', D', hS', -, hD', ht', hb', hv'⟩ := h'
  obtain ⟨S₀, S₀', h₀, h₀', hmv⟩ := exists_rescaled_eqvGen (Quot.sound hM) hT hT' hS.2 hS'.2
  exact eq_of_eqvGen_presentations hΦ hG (fun _ hε => integratesTwistedCircle hΦ hG hε) hS.2 hS'.2
    h₀ h₀' hmv hD hD' ht hb ht' hb' hv hv'

/-- The **Kontsevich–LMO invariant** of a bottom-top q-tangle depends neither on the surgery
presentation of the tangle nor on the diagram that draws it. -/
theorem IsKontsevichLMOValue.unique (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {T : BottomTopTangle g f} {wt wb : NonAssocWord Bool} {z z' : JacobiSeries ℚ (ArcIndex g f)}
    (h : IsKontsevichLMOValue Φ T wt wb z) (h' : IsKontsevichLMOValue Φ T wt wb z') : z = z' := by
  obtain ⟨M, hM⟩ := T.exists_presents
  exact h.eq_of_presents hΦ hG (Cobordism.Equivalent.refl M) hM hM h'

/-- The **unnormalised LMO invariant** of a cobordism with words at its ends does not depend on the
tangle that presents the cobordism. -/
theorem IsUnnormalizedLMOValue.unique (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {M : Cobordism g f} {w v : NonAssocWord Unit} {z z' : JacobiSeries ℚ (ArcIndex g f)}
    (h : IsUnnormalizedLMOValue Φ w v M z) (h' : IsUnnormalizedLMOValue Φ w v M z') : z = z' := by
  obtain ⟨T, hT, h⟩ := h
  obtain ⟨T', hT', h'⟩ := h'
  exact h.eq_of_presents hΦ hG (Cobordism.Equivalent.refl M) hT hT' h'

end FiniteTypeFoundations

end
