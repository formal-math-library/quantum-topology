import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreRetraction

/-!
# Retractions onto framed submanifolds

A framed submanifold of a vector space has a smooth retraction on a neighbourhood of each of its
compact parts.

## Main results

* `Canon.FramedSubmanifold.exists_retraction`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.FramedSubmanifold

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a compact part a framed submanifold has a smooth retraction. -/
theorem exists_retraction (M : FramedSubmanifold n E) {K : Set E} (hK : IsCompact K)
    (hKM : K ⊆ M.carrier) :
    ∃ (U : Set E) (r : E → E), IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ ∞ r U ∧
      (∀ x ∈ U, r x ∈ M.carrier) ∧ ∀ x ∈ U, x ∈ M.carrier → r x = x := by
  classical
  set S : Set (E × PUnit.{1}) := M.carrier ×ˢ univ
  have hS : Bordism.IsFibrewiseSubmanifold n S := M.isSubmanifold
  have hloc : ∀ p : K, ∃ N : Set (E × PUnit.{1}), IsOpen N ∧ (p.1, PUnit.unit) ∈ N ∧
      ∀ U r, Bordism.IsRetractionPreserving S (0 : E →L[ℝ] ℝ) U r →
        ∃ U' r', Bordism.IsRetractionPreserving S (0 : E →L[ℝ] ℝ) U' r' ∧
          U ∩ S ⊆ U' ∧ N ∩ S ⊆ U' := by
    intro p
    obtain ⟨T, π, O, W, σ, -, -, -, hO, hW, hpW, hσ, hval, huniq⟩ :=
      hS.exists_graph_preserving_map (p := (p.1, PUnit.unit)) ⟨hKM p.2, mem_univ _⟩
        (0 : E →L[ℝ] (Fin 0 → ℝ)) fun w ↦ ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
    obtain ⟨φ, N, hφ, hN, hpN, hφW, hφN⟩ := Bordism.exists_cutoff (hW.mem_nhds hpW)
    exact ⟨N, hN, hpN, fun U r hr ↦ by
      obtain ⟨U', r', hr', hsub, hNU, -, -⟩ :=
        hr.exists_extend (T := T) (π := π) (fun _ ↦ rfl) hO hW hσ hval huniq hφ hN hφW hφN
      exact ⟨U', r', hr', hsub, hNU⟩⟩
  choose N hN hpN hstep using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p ↦ {x | (x, PUnit.unit) ∈ N p})
    (fun p ↦ (hN p).preimage (by fun_prop)) fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hpN _⟩
  suffices ∀ t : Finset K, ∃ U r, Bordism.IsRetractionPreserving S (0 : E →L[ℝ] ℝ) U r ∧
      ∀ p ∈ t, N p ∩ S ⊆ U by
    obtain ⟨U, r, ⟨hU, hr, hmem, hfix⟩, hNU⟩ := this t
    refine ⟨{x | (x, PUnit.unit) ∈ U}, fun x ↦ r (x, PUnit.unit), hU.preimage (by fun_prop),
      fun x hx ↦ ?_, fun x hx ↦ (hr.1 (x, PUnit.unit) hx).contDiffWithinAt,
      fun x hx ↦ (hmem _ hx).1.1, fun x hx hxM ↦ hfix _ hx ⟨hxM, mem_univ _⟩⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    exact hNU p hp ⟨hxp, hKM hx, mem_univ _⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨∅, fun x ↦ x.1, ⟨isOpen_empty,
      Bordism.IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id, fun _ h ↦ h.elim,
      fun _ h ↦ h.elim⟩, by simp⟩
  | insert p t hp ih =>
    obtain ⟨U, r, hr, hU⟩ := ih
    obtain ⟨U', r', hr', hsub, hNp⟩ := hstep p U r hr
    refine ⟨U', r', hr', fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hNp
    · exact fun x hx ↦ hsub ⟨hU q hq hx, hx.2⟩

end Canon.FramedSubmanifold
