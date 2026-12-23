/-
Limits of locally constant functions on the domains of bare maps.
-/
import Canon.Lemmas.BareCurves.ApproachGraph
import Canon.Lemmas.BareCurves.Sheets.Green

/-!
# Limits of locally constant functions

Let bare maps tend to a given one off finitely many points.  Functions on their domains that are
locally constant over a window, and bounded, have a limit that is locally constant over the window,
too.

## Main result

* `BareCurves.exists_limit_of_eventually_eq`
-/

open Filter Manifold Set SkeinCount Topology

noncomputable section

namespace BareCurves

variable {X : Type} [TopologicalSpace X] {L : Set X} {v : BareMap L} {P : Finset v.carrier}
  {ι : Type*} {b : ι → Σ v' : BareMap L, v.carrier → v'.carrier} {a : X → ℝ} {r : ℝ}
  {g : ∀ k, (b k).1.carrier → ℝ}

/-- Off `P` the functions are constant near each point, on the same neighbourhood. -/
theorem exists_mem_nhds_eventually_eq {l : Filter ι} (hb : Tendsto b l (v.exactApproach P))
    (ha : Continuous a) (hg : ∀ k x, a ((b k).1.toFun x) < r → ∀ᶠ y in 𝓝 x, g k y = g k x)
    {p : v.carrier} (hp : p ∉ P) (hr : a (v.toFun p) < r) :
    ∃ N ∈ 𝓝 p, ∀ᶠ k in l, ∀ q ∈ N, g k ((b k).2 q) = g k ((b k).2 p) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) v.carrier
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨K, hK, hKc, hKP⟩ := exists_mem_nhds_isClosed_subset
    (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨N, ⟨hN, hpN, hNc⟩, hNK⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.1
    (inter_mem hK ((ha.comp v.continuous_toFun).continuousAt.eventually_lt_const hs))
  refine ⟨N, hN.mem_nhds hpN, ?_⟩
  have h1 : ∀ᶠ w in v.exactApproach P, BareMap.IsExactOff Kᶜ
      {x : v.carrier × X | a x.2 < a (v.toFun x.1) + (r - s)} w.2 :=
    mem_iInf_of_mem Kᶜ (mem_iInf_of_mem ⟨hKc.isOpen_compl, subset_compl_comm.1 hKP⟩
      (mem_iInf_of_mem _ (mem_iInf_of_mem ⟨isOpen_lt (ha.comp continuous_snd)
        (((ha.comp v.continuous_toFun).comp continuous_fst).add continuous_const),
          fun q => by simpa using hsr⟩ (mem_principal_self _))))
  filter_upwards [hb.eventually h1] with k hk q hq
  obtain ⟨O, hKO, hO, -⟩ := hk.1
  refine hNc.isPreconnected.induction₂ (fun x y => g k ((b k).2 y) = g k ((b k).2 x))
    (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h'.trans h) (fun _ _ _ _ h => h.symm) hpN hq
  have h2 : ContinuousAt (b k).2 x :=
    (continuousOn_iff_continuous_domRestrict.2 hO.continuous).continuousAt
      (O.isOpen.mem_nhds (hKO (not_not.2 (hNK hx).1)))
  have h3 : a ((b k).1.toFun ((b k).2 x)) < a (v.toFun x) + (r - s) :=
    hk.2.1 x (not_not.2 (hNK hx).1)
  have h4 : a (v.toFun x) < s := (hNK hx).2
  exact mem_nhdsWithin_of_mem_nhds (h2.eventually (hg k _ (by linarith)))

/-- **Limits of locally constant functions** are locally constant. -/
theorem exists_limit_of_eventually_eq (l : Ultrafilter ι) (hb : Tendsto b l (v.exactApproach P))
    (ha : Continuous a) (hv : ∀ p ∈ (𝓡∂ 2).boundary v.carrier, r ≤ a (v.toFun p)) {B : ℝ}
    (hB : ∀ k x, |g k x| ≤ B)
    (hg : ∀ k x, a ((b k).1.toFun x) < r → ∀ᶠ y in 𝓝 x, g k y = g k x) :
    ∃ g₀ : v.carrier → ℝ, (∀ p, |g₀ p| ≤ B) ∧
      (∀ p, a (v.toFun p) < r → ∀ᶠ p' in 𝓝 p, g₀ p' = g₀ p) ∧
      ∀ r' < r, ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ k in l, ∀ p ∉ O, a (v.toFun p) ≤ r' →
        |g k ((b k).2 p) - g₀ p| ≤ ε := by
  have h1 (p) : ∃ c, |c| ≤ B ∧ Tendsto (fun k => g k ((b k).2 p)) l (𝓝 c) := by
    let f (k : ι) : ℝ := g k ((b k).2 p)
    have hf : ∀ᶠ k in l, f k ∈ Icc (-B) B := .of_forall fun k => abs_le.1 (hB k _)
    obtain ⟨c, hc, h⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map f) (le_principal_iff.2 hf)
    exact ⟨c, abs_le.2 hc, h⟩
  choose G hGB hG using h1
  -- the limit is locally constant off `P`
  have h2 {p : v.carrier} (hp : p ∉ P) (hpr : a (v.toFun p) < r) : ∀ᶠ q in 𝓝 p, G q = G p := by
    obtain ⟨N, hN, h⟩ := exists_mem_nhds_eventually_eq hb ha hg hp hpr
    exact mem_of_superset hN fun q hq => tendsto_nhds_unique (hG q)
      ((hG p).congr' (h.mono fun k hk => (hk q hq).symm))
  have hP (p : v.carrier) : ∀ᶠ q in 𝓝 p, q ∈ P → q = p := by
    have h : p ∉ (P : Set v.carrier) \ {p} := fun h => h.2 rfl
    filter_upwards [(P.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds h]
      with q hq hqP
    exact not_not.1 fun h' => hq ⟨hqP, h'⟩
  have h3 (p : v.carrier) : ∃ c, |c| ≤ B ∧
      (p ∈ P → a (v.toFun p) < r → ∀ᶠ q in 𝓝[≠] p, G q = c) := by
    by_cases hp : p ∈ P ∧ a (v.toFun p) < r
    swap
    · exact ⟨G p, hGB p, fun h h' => absurd ⟨h, h'⟩ hp⟩
    have hpi : (𝓡∂ 2).IsInteriorPoint p :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right fun h => (hv p h).not_gt hp.2
    obtain ⟨N, hN, hpN, hNO, hN'⟩ := Manifold.exists_isOpen_isPreconnected_diff_singleton
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) hpi
        ((hP p).and ((ha.comp v.continuous_toFun).continuousAt.eventually_lt_const hp.2))
    obtain ⟨z, hz, hzP⟩ := nonempty_sdiff_of_finite hN ⟨p, hpN⟩ P.finite_toSet
    refine ⟨G z, hGB z, fun _ _ => ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hpN), self_mem_nhdsWithin] with q hq hqp
    exact hN'.induction₂ (fun x y => G y = G x) (fun x hx => mem_nhdsWithin_of_mem_nhds
      (h2 (fun h => hx.2 ((hNO hx.1).1 h)) (hNO hx.1).2)) (fun _ _ _ _ _ _ h h' => h'.trans h)
        (fun _ _ _ _ h => h.symm) ⟨hz, fun h => hzP (h ▸ hp.1)⟩ ⟨hq, hqp⟩
  choose c hcB hc using h3
  classical
  let g₀ (p : v.carrier) : ℝ := if p ∈ P then c p else G p
  have h4 {p : v.carrier} (hp : p ∉ P) : g₀ p = G p := if_neg hp
  refine ⟨g₀, fun p => ?_, fun p hp => ?_, fun r' hr' O hO hPO ε hε => ?_⟩
  · simp only [g₀]
    split_ifs
    exacts [hcB p, hGB p]
  · by_cases hpP : p ∈ P
    · filter_upwards [hP p, eventually_nhdsWithin_iff.1 (hc p hpP hp)] with q hq hqc
      rcases eq_or_ne q p with rfl | hqp
      · rfl
      · rw [h4 fun h => hqp (hq h), hqc hqp]
        exact (if_pos hpP).symm
    · filter_upwards [hP p, h2 hpP hp] with q hq hqG
      rw [h4 fun h => hpP (hq h ▸ h), hqG, h4 hpP]
  · have hK : IsCompact {p | p ∉ O ∧ a (v.toFun p) ≤ r'} := (hO.isClosed_compl.inter
      (isClosed_le (ha.comp v.continuous_toFun) continuous_const)).isCompact
    have h5 : ∀ᶠ k in l, ∀ p ∈ {p | p ∉ O ∧ a (v.toFun p) ≤ r'}, |g k ((b k).2 p) - G p| ≤ ε := by
      refine hK.induction_on (p := fun S => ∀ᶠ k in l, ∀ p ∈ S, |g k ((b k).2 p) - G p| ≤ ε)
        (by simp) (fun S T hST h => h.mono fun k hk q hq => hk q (hST hq)) (fun S T h h' =>
          (h.and h').mono fun k hk q hq => hq.elim (hk.1 q) (hk.2 q)) fun p hp => ?_
      have hpP : p ∉ P := fun h => hp.1 (hPO h)
      obtain ⟨N, hN, h⟩ := exists_mem_nhds_eventually_eq hb ha hg hpP (hp.2.trans_lt hr')
      refine ⟨N ∩ {q | G q = G p}, mem_nhdsWithin_of_mem_nhds
        (inter_mem hN (h2 hpP (hp.2.trans_lt hr'))), ?_⟩
      filter_upwards [h, (hG p).eventually (Metric.closedBall_mem_nhds _ hε)] with k hk hkp q hq
      rw [hk q hq.1, hq.2]
      exact hkp
    filter_upwards [h5] with k hk p hp hpr
    rw [h4 fun h => hp (hPO h)]
    exact hk p ⟨hp, hpr⟩

end BareCurves
