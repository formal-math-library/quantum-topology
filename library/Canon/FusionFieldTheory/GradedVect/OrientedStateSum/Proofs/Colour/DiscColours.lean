/-
Colours of a disc with given values on the circle.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.HomotopyGroup.Basic

/-!
# Colours of a disc

A base of a bundle of a discrete group with weakly contractible total space has trivial second
homotopy groups. So two colours of a disc that agree on the circle are homotopic relative to the
circle: a disc with constant colour on the circle is, up to homotopy, a disc with constant colour,
also after a collar coloured by a loop.

## Main results

* `FusionFieldTheory.exists_homotopy_rel_frontier`: **colours of a disc relative to the circle.**
-/

open FiniteGauge Set Topology unitInterval

noncomputable section

namespace FusionFieldTheory

/-- **Colours of a disc relative to the circle.** Two maps of a convex body of dimension two into
the base of a bundle with weakly contractible total space that agree on the frontier are
homotopic by maps that agree with them there. -/
theorem exists_homotopy_rel_frontier {G : Type} [Group G] {B : Type} [TopologicalSpace B]
    (W : PrincipalBundleB G B)
    (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {K : Set E} (hc : Convex ℝ K) (hcpt : IsCompact K)
    (hne : (interior K).Nonempty) (c c' : C(K, B))
    (h : ∀ x : K, (x : E) ∈ frontier K → c x = c' x) :
    ∃ H : C(I × K, B), (∀ x, H (0, x) = c x) ∧ (∀ x, H (1, x) = c' x) ∧
      ∀ t (x : K), (x : E) ∈ frontier K → H (t, x) = c x := by
  classical
  have hπ : ∀ b : B, Subsingleton (HomotopyGroup (Fin 2) B b) := fun b => by
    obtain ⟨w, rfl⟩ := W.isQuotientCoveringMap.surjective b
    exact W.isQuotientCoveringMap.isCoveringMap.subsingleton_homotopyGroup_base w (hW 2 w)
  let S : Set (I × K) := {p | p.1 = 0 ∨ p.1 = 1 ∨ (p.2 : E) ∈ frontier K}
  let f : I × K → B := fun p => if p.1 = 1 then c' p.2 else c p.2
  have h0 : IsClosed {p : I × K | p.1 = 0 ∨ (p.2 : E) ∈ frontier K} :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_frontier.preimage (continuous_subtype_val.comp continuous_snd))
  have hf : ContinuousOn f S := by
    have hS : S = {p : I × K | p.1 = 1} ∪ {p | p.1 = 0 ∨ (p.2 : E) ∈ frontier K} :=
      Set.ext fun p => or_left_comm
    rw [hS]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq continuous_fst continuous_const) h0
    · exact (c'.continuous.comp continuous_snd).continuousOn.congr fun p hp => if_pos hp
    · refine (c.continuous.comp continuous_snd).continuousOn.congr fun p hp => ?_
      by_cases hp1 : p.1 = 1
      · rcases hp with hp | hp
        · exact absurd (hp.symm.trans hp1) zero_ne_one
        · exact (if_pos hp1).trans (h _ hp).symm
      · exact if_neg hp1
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_of_convex_body (E := ℝ × E)
    (K := Icc (0 : ℝ) 1 ×ˢ K) (k := 2) two_pos (by simp [hE]) hπ ((convex_Icc 0 1).prod hc)
    (isCompact_Icc.prod hcpt)
    (by rw [interior_prod_eq, interior_Icc]; exact (nonempty_Ioo.2 zero_lt_one).prod hne)
    (Homeomorph.Set.prod (Icc (0 : ℝ) 1) K).symm S (fun p => by
      change _ ↔ ((p.1 : ℝ), (p.2 : E)) ∈ _
      rw [frontier_prod_eq, hcpt.isClosed.closure_eq, closure_Icc, frontier_Icc zero_le_one]
      simp only [S, mem_ofPred_eq, mem_union, mem_prod, p.1.2, p.2.2, true_and, and_true,
        mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one]
      tauto)
    ⟨fun p => f p.1, continuousOn_iff_continuous_domRestrict.1 hf⟩
  refine ⟨g, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · exact (hg ⟨(0, x), Or.inl rfl⟩).trans (if_neg zero_ne_one)
  · exact (hg ⟨(1, x), Or.inr (Or.inl rfl)⟩).trans (if_pos rfl)
  · refine (hg ⟨(t, x), Or.inr (Or.inr hx)⟩).trans ?_
    by_cases ht : t = 1
    · exact (if_pos ht).trans (h x hx).symm
    · exact if_neg ht

end FusionFieldTheory
