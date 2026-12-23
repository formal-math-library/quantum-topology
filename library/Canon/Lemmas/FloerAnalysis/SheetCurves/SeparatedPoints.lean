/-
Holomorphic curves whose points stay in given parts of a surface.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.ExchangedZeros
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct

/-!
# Curves in parts of a surface

If a holomorphic curve over a connected part of the plane has no points at the boundary of some
disjoint open sets, and at one parameter one point in each of them, then it has one point in each of
them at all parameters.

## Main result

* `FloerAnalysis.exists_forall_eq_count_of_frontier`
-/

open Filter Function Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {W : Fin g → Set S}

/-- Connected sets of tuples with points in disjoint open sets: if one of them has a point in each
set, then all have. -/
theorem subset_image_pi_of_isPreconnected (hW : ∀ j, IsOpen (W j)) (hd : Pairwise (Disjoint on W))
    {V : Set (SymmetricProductSpace S g)} (hV : IsPreconnected V)
    (hVW : ∀ w ∈ V, ∀ p ∈ points w, p ∈ ⋃ j, W j)
    (h : (V ∩ SymmetricProductSpace.mk '' univ.pi W).Nonempty) :
    V ⊆ SymmetricProductSpace.mk '' univ.pi W := by
  have ho (e : Fin g → Fin g) : IsOpen (SymmetricProductSpace.mk '' univ.pi fun i => W (e i)) :=
    isOpenQuotientMap_mk.isOpenMap _ (isOpen_set_pi finite_univ fun i _ => hW _)
  refine hV.subset_left_of_subset_union (ho id)
    (isOpen_biUnion fun e (_ : e ∈ {e : Fin g → Fin g | ¬ Bijective e}) => ho e) ?_ ?_ h
  · refine disjoint_left.2 ?_
    rintro _ ⟨f, hf, rfl⟩ hf'
    obtain ⟨e, he, f', hf', h1⟩ := mem_iUnion₂.1 hf'
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff f f').1 h1.symm
    refine he ?_
    convert σ.bijective using 1
    funext i
    by_contra h2
    exact disjoint_left.1 (hd h2) (hf' i trivial) (hf (σ i) trivial)
  · intro w hw
    obtain ⟨f, rfl⟩ := mk_surjective w
    choose e he using fun i => mem_iUnion.1 (hVW _ hw (f i) (mem_points_mk.2 ⟨i, rfl⟩))
    by_cases h1 : Bijective e
    · refine .inl ⟨f ∘ (Equiv.ofBijective e h1).symm, fun i _ => ?_, ?_⟩
      · have h2 := he ((Equiv.ofBijective e h1).symm i)
        rwa [Equiv.ofBijective_apply_symm_apply e h1 i] at h2
      · exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨_, rfl⟩).symm
    · exact .inr (mem_biUnion h1 ⟨f, fun i _ => he i, rfl⟩)

variable [ChartedSpace ℂ S] [RiemannSurface S] {N : ℂ → S → ℕ∞}

/-- The part of a curve in an open set is a curve if there are no points at the boundary. -/
theorem isSheetCurveAt_indicator {V : Set S} (hV : IsOpen V) {q : ℂ × S}
    (h : q.2 ∈ closure V → IsSheetCurveAt N q) (h0 : q.2 ∈ frontier V → N q.1 q.2 = 0) :
    IsSheetCurveAt (fun σ => V.indicator (N σ)) q := by
  by_cases hq : q.2 ∈ V
  · obtain ⟨κ, hκ, hqκ, f, hf, hf0, hN⟩ := h (subset_closure hq)
    refine ⟨κ, hκ, hqκ, f, hf, hf0, ?_⟩
    have h1 := (κ.continuousAt_symm (κ.map_source hqκ)).eventually_mem
      (hV.mem_nhds ((κ.left_inv hqκ).symm ▸ hq))
    filter_upwards [hN, continuousAt_snd.eventually h1] with x hx hx'
    rw [indicator_of_mem hx', hx]
  · -- there are no points near `q`
    have h1 : ∀ᶠ x in 𝓝 q, V.indicator (N x.1) x.2 = 0 := by
      by_cases hq' : q.2 ∈ closure V
      · refine ((h hq').eventually_eq_zero (h0 (hV.frontier_eq ▸ ⟨hq', hq⟩))).mono fun x hx => ?_
        rw [indicator_apply_eq_zero]
        exact fun _ => hx
      · refine (continuousAt_snd.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds hq')).mono
          fun x hx => indicator_of_notMem (fun h => hx (subset_closure h)) _
    have hq1 := mem_chart_source ℂ q.2
    refine ⟨chartAt ℂ q.2, IsManifold.chart_mem_maximalAtlas _, hq1, fun _ => 1, analyticAt_const,
      .of_forall fun _ => one_ne_zero, ?_⟩
    have h2 : Tendsto (fun x : ℂ × ℂ => (x.1, (chartAt ℂ q.2).symm x.2))
        (𝓝 (q.1, chartAt ℂ q.2 q.2)) (𝓝 q) := by
      have h3 := ((chartAt ℂ q.2).continuousAt_symm ((chartAt ℂ q.2).map_source hq1)).tendsto
      rw [(chartAt ℂ q.2).left_inv hq1] at h3
      exact continuousAt_fst.prodMk_nhds (h3.comp continuousAt_snd)
    filter_upwards [h2.eventually h1] with x hx
    exact hx.trans (analyticAt_const.analyticOrderAt_eq_zero.2 one_ne_zero).symm

open Classical in
/-- **Curves with one point in each of some disjoint open sets**: if there are no points at the
boundary of these sets, then this holds at all parameters, or at none. -/
theorem exists_forall_eq_count_of_frontier [CompactSpace S] [ConnectedSpace S]
    (hW : ∀ j, IsOpen (W j)) (hd : Pairwise (Disjoint on W)) {z : S} (hz : z ∉ ⋃ j, W j) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (h : ∀ σ ∈ Ω, ∀ p ∈ closure (⋃ j, W j), IsSheetCurveAt N (σ, p))
    (h0 : ∀ σ ∈ Ω, ∀ p ∈ frontier (⋃ j, W j), N σ p = 0) {σ₁ : ℂ} (h1 : σ₁ ∈ Ω)
    {w₁ : SymmetricProductSpace S g} (hw₁ : w₁ ∈ SymmetricProductSpace.mk '' univ.pi W)
    (hN : ∀ p ∈ ⋃ j, W j, N σ₁ p = (points w₁).count p) {σ : ℂ} (hσ : σ ∈ Ω) :
    ∃ w ∈ SymmetricProductSpace.mk '' univ.pi W, ∀ p ∈ ⋃ j, W j, N σ p = (points w).count p := by
  have key (p : S) : (⋃ j, W j).indicator (N σ₁) p = (points w₁).count p := by
    by_cases hp : p ∈ ⋃ j, W j
    · rw [indicator_of_mem hp, hN p hp]
    · rw [indicator_of_notMem hp, Multiset.count_eq_zero_of_notMem, Nat.cast_zero]
      obtain ⟨f, hf, rfl⟩ := hw₁
      intro h2
      obtain ⟨j, rfl⟩ := mem_points_mk.1 h2
      exact hp (mem_iUnion.2 ⟨j, hf j trivial⟩)
  obtain ⟨v, hv, hvN⟩ := exists_mdifferentiableOn_of_eq_count hΩ hc
    (fun σ hσ p => isSheetCurveAt_indicator (isOpen_iUnion hW) (h σ hσ p) (h0 σ hσ p)) h1 key
  replace hvN (σ) (hσ : σ ∈ Ω) := hvN σ hσ ⟨z, by simp [indicator_of_notMem hz]⟩
  refine ⟨v σ, subset_image_pi_of_isPreconnected hW hd (hc.image v hv.continuousOn) ?_ ⟨w₁, ⟨σ₁, h1,
    SymmetricProductSpace.ext (Multiset.ext.2 fun p => ?_)⟩, hw₁⟩ ⟨σ, hσ, rfl⟩, fun p hp => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩ p hp
    by_contra h2
    have h3 := hvN σ hσ p
    rw [indicator_of_notMem h2, Nat.cast_eq_zero] at h3
    exact Multiset.count_ne_zero.2 hp h3
  · exact_mod_cast (hvN σ₁ h1 p).trans (key p)
  · rw [hvN σ hσ, indicator_of_mem hp]

end FloerAnalysis
