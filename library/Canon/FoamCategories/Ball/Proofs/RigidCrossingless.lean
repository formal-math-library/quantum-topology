/-
Slices whose arcs over a disc have no double points are rigid there.
-/
import Canon.FoamCategories.Ball.Proofs.RigidDescending
import Canon.Lemmas.FloerLinks.Locality.RigidArcs
import Canon.Lemmas.FloerLinks.RootValue.ArcRanks

/-!
# Crossingless slices

In a drawing adapted to a disc over which the arcs of a link have no double points, no crossing
lies in the disc, and along the segments in the disc the parameter on their arc grows.  So the
inside is one of arcs without crossings, ordered along the flow, and its tangle maps of degree
zero to itself are told by the root value.

## Main results

* `FloerLinks.LocalMaps.hasCrossinglessRigidity`: **arcs without crossings are rigid.**
-/

noncomputable section

open CategoryTheory FoamCat Set Topology

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {L : Canon.Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- An arc ends where it leaves the disc: an interval of parameters over the disc that meets an
arc does not pass its end. -/
theorem le_hi_of_shadow_mem (A : L.DescendingArcs c r m) {j : Fin m} {a b : ℝ}
    (ha : a ≤ A.hi j) (h : ∀ t ∈ Icc a b, L.shadow (A.comp j) t ∈ Canon.roundDisc c r) :
    b ≤ A.hi j := by
  by_contra hb
  have hd := hasDerivAt_iff_tendsto_slope.1 (L.hasDerivAt_sqDist_self c (A.comp j) (A.hi j))
  have hpos : ∀ᶠ t in 𝓝[>] A.hi j, 0 < slope (L.sqDist c (A.comp j)) (A.hi j) t :=
    (hd.mono_left (nhdsGT_le_nhdsNE _)).eventually
      (lt_mem_nhds (mul_pos two_pos (A.speed_hi j)))
  obtain ⟨t, ht, hts⟩ := (hpos.and (Ioo_mem_nhdsGT (not_le.1 hb))).exists
  have h₁ : L.sqDist c (A.comp j) t ≤ r ^ 2 := h t ⟨ha.trans hts.1.le, hts.2.le⟩
  rw [slope_def_field, A.sqDist_hi j, div_pos_iff_of_pos_right (sub_pos.2 hts.1)] at ht
  linarith

/-- **Arcs without double points over a disc have no crossing there, and their segments there are
ordered along the flow.** -/
theorem crossingless_of_plain (A : L.DescendingArcs c r m)
    (hA : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      L.shadow (A.comp j) s = L.shadow (A.comp j') u → j = j' ∧ s = u)
    {B : Drawn L} {o : ℝ × ℝ} {ρ : ℝ} {n : ℕ} (hB : IsSelfAdapted c r B o ρ n) :
    B.diagram.numCrossings = n ∧
      ∀ s, RootValue.IsRankedInside (Canon.roundDisc o ρ) (B.diagram.resolution s) := by
  classical
  obtain ⟨hU, -, hne, -, -, hfit, -⟩ := hB.agree
  set D := B.diagram
  set U := Canon.roundDisc o ρ
  obtain ⟨-, -, comp, u, hu, hnext, -, hover⟩ :
      Draws D (Knot.Link.ofPeriodOne L (Equiv.refl _)) B.chart := B.draws
  let τ : Fin D.numEdges → ℝ → ℝ := fun e s => (2 * Real.pi)⁻¹ * u e s
  have hshadow : ∀ e, InDisc D U e → ∀ s ∈ Icc (0 : ℝ) 1,
      L.shadow (comp e) (τ e s) ∈ Canon.roundDisc c r := fun e he s hs => by
    rw [← hB.chart_disc]
    refine ⟨AffineMap.lineMap (D.tail e) (D.head e) s, hU.convex.segment_subset he.1 he.2
      (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs), ?_⟩
    exact ((hu e).2.2 s hs).symm
  have hzero : D.numCrossings = n := by
    refine le_antisymm (not_lt.1 fun hn => ?_) hfit.1
    obtain ⟨ho, hun⟩ := hfit.2.2.2 ⟨n, hn⟩ le_rfl
    obtain ⟨x, hx, hx'⟩ := (D.crosses ⟨n, hn⟩).2
    rw [openSegment_eq_image_lineMap] at hx hx'
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', he⟩ := hx'
    have h := hover ⟨n, hn⟩ s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') he.symm
    obtain ⟨j, hj, k, hk⟩ := A.cover _ _ (hshadow _ ho s (Ioo_subset_Icc_self hs))
    obtain ⟨j', hj', k', hk'⟩ := A.cover _ _ (hshadow _ hun s' (Ioo_subset_Icc_self hs'))
    have hsh : L.shadow (A.comp j) (τ (D.overEdge ⟨n, hn⟩) s + k) =
        L.shadow (A.comp j') (τ (D.underEdge ⟨n, hn⟩) s' + k') := by
      simp only [Canon.Link.shadow, Canon.Link.curve_add_int, hj, hj']
      exact ((hu _).2.2 s (Ioo_subset_Icc_self hs)).trans
        ((congrArg B.chart he.symm).trans ((hu _).2.2 s' (Ioo_subset_Icc_self hs')).symm)
    obtain ⟨rfl, heq⟩ := hA j j' _ hk _ hk' hsh
    have hc : L.curve (A.comp j) (τ (D.overEdge ⟨n, hn⟩) s) =
        L.curve (A.comp j) (τ (D.underEdge ⟨n, hn⟩) s') := by
      rw [← L.curve_add_int _ _ k, heq, L.curve_add_int]
    rw [Knot.Link.ofPeriodOne_apply, Knot.Link.ofPeriodOne_apply] at h
    exact absurd h (by
      show ¬ L.curve (comp _) (τ _ s') 2 < L.curve (comp _) (τ _ s) 2
      rw [← hj, ← hj', hc]
      exact lt_irrefl _)
  refine ⟨hzero, fun s => ?_⟩
  have place : ∀ e, ∃ k : ℤ, InDisc D U e →
      ∃ j, A.comp j = comp e ∧ τ e 0 + k ∈ Icc (A.lo j) (A.hi j) := fun e => by
    by_cases he : InDisc D U e
    · obtain ⟨j, hj, k, hk⟩ := A.cover _ _ (hshadow e he 0 (left_mem_Icc.2 zero_le_one))
      exact ⟨k, fun _ => ⟨j, hj, hk⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose shift hplace using place
  let T : Fin D.numEdges → ℝ := fun e => τ e 0 + shift e
  have step : ∀ e e', InDisc D U e → InDisc D U e' → D.tail e' = D.head e → T e < T e' := by
    intro e e' he he' h
    obtain ⟨j, hj, hk⟩ := hplace e he
    obtain ⟨j', hj', hk'⟩ := hplace e' he'
    have hmono : τ e 0 < τ e 1 := mul_lt_mul_of_pos_left
      ((hu e).2.1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one)
      (by positivity)
    have hend : τ e 1 + shift e ≤ A.hi j := le_hi_of_shadow_mem A hk.2 fun t ht => by
      have hcont : ContinuousOn (fun x => τ e x + shift e) (Icc 0 1) :=
        (continuousOn_const.mul (hu e).1).add continuousOn_const
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one hcont ht
      simp only [Canon.Link.shadow, Canon.Link.curve_add_int, hj]
      exact hshadow e he x hx
    have hcurve : L.curve (A.comp j') (T e') = L.curve (A.comp j) (τ e 1 + shift e) := by
      simp only [T, Canon.Link.curve_add_int, hj, hj']
      exact hnext e e' h
    obtain ⟨-, heq⟩ := A.inj j' j _ hk' _ ⟨by linarith [hk.1], hend⟩ hcurve
    simp only [T, heq]
    linarith
  refine RootValue.IsSegmentRank.isRankedInside_resolution (m := n)
    (ρ := fun e => (Finset.univ.filter fun e' => InDisc D U e' ∧ T e' < T e).card)
    ⟨fun e e' he he' h => ?_, fun k hk => absurd k.2 (by omega)⟩ hU hne hfit s
  have hlt := step e e' he he' h
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
    ⟨e, by simp [he, hlt], by simp⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨hx.1, hx.2.trans hlt⟩

/-- **Arcs without crossings are rigid.** -/
theorem hasCrossinglessRigidity {N : ℕ} (hN : 0 < N) : HasCrossinglessRigidity N := by
  intro X c r m A hA B o ρ n hB
  obtain ⟨hz, hr⟩ := crossingless_of_plain A hA hB
  exact Locality.isRigidAt_self_of_ranked hN hB.agree hz hr (mul_zero _)

end FloerLinks.LocalMaps

end
