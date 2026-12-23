/-
The ends of strands that take the place of straight ones in a link, after Habiro, Claspers and
finite type invariants of links, §5.3.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeTransitivity

/-!
# The ends of inserted strands

A link meets a box in straight strands and a second link meets it in graphs over the height; near
each point of the second link the two follow one another wherever one of them is outside the
box.  The graphs, continued by the straight strands above and below the box, are then smooth:
near an end the second link is a smooth curve whose height has non-zero velocity, and the
difference of the two links, read at the height of the second, is the difference of a graph and
the straight strand.

## Main results

* `Clasper.BraidBall.contDiff_piecewise`: the continued graphs are smooth.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.BraidBall

open Canon.BraidWord (SeesBraidIn box)

/-- The height of a smooth curve in space is smooth. -/
theorem contDiffAt_height {c : ℝ → (EuclideanSpace ℝ (Fin 3))} {t : ℝ} (hc : ContDiffAt ℝ ∞ c t) :
    ContDiffAt ℝ ∞ (fun s => c s 2) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp t hc

/-- Two curves through one point, the first on the graph `G` and the second on the smooth graph
`G₀` at the heights in `S`, which coincide where one of them has another height: if the height of
the first moves at that point, the graph `G` continued by `G₀` is smooth there. -/
theorem contDiffAt_piecewise_of_curves {G G₀ : ℝ → (EuclideanSpace ℝ (Fin 3))} {S : Set ℝ}
    [∀ z, Decidable (z ∈ S)] {c a : ℝ → (EuclideanSpace ℝ (Fin 3))} {t : ℝ}
    (hc : ContDiffAt ℝ ∞ c t) (ha : ContDiffAt ℝ ∞ a t) (hd : deriv (fun s => c s 2) t ≠ 0)
    (hG₀ : ContDiff ℝ ∞ G₀)
    (hev : ∀ᶠ s in 𝓝 t, (c s 2 ∈ S → c s = G (c s 2)) ∧ (a s 2 ∈ S → a s = G₀ (a s 2)) ∧
      (c s 2 ∉ S ∨ a s 2 ∉ S → c s = a s)) :
    ContDiffAt ℝ ∞ (S.piecewise G G₀) (c t 2) := by
  set h : ℝ → ℝ := fun s => c s 2
  have hh : ContDiffAt ℝ ∞ h t := contDiffAt_height hc
  set D : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h t) hd)
  have hD : HasFDerivAt h (D : ℝ →L[ℝ] ℝ) t := by
    refine ((hh.differentiableAt (by simp)).hasDerivAt.hasFDerivAt).congr_fderiv ?_
    ext
    simp [D]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set τ := hh.localInverse hD hn
  have hτ : ContDiffAt ℝ ∞ τ (h t) := hh.to_localInverse hD hn
  have hτt : τ (h t) = t := hh.localInverse_apply_image hD hn
  have hright : ∀ᶠ z in 𝓝 (h t), h (τ z) = z :=
    (hh.hasStrictFDerivAt' hD hn).eventually_right_inverse
  have hev' := hτ.continuousAt.tendsto.eventually (hτt.symm ▸ hev)
  have key : S.piecewise G G₀ =ᶠ[𝓝 (h t)] fun z => c (τ z) - a (τ z) + G₀ (a (τ z) 2) := by
    filter_upwards [hright, hev'] with z hz ⟨h₁, h₂, h₃⟩
    have hz' : c (τ z) 2 = z := hz
    by_cases hS : z ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hS]
      have haS : a (τ z) 2 ∈ S := by
        by_contra hna
        refine hna ?_
        rw [← h₃ (Or.inr hna), hz']
        exact hS
      rw [h₁ (hz'.symm ▸ hS), ← h₂ haS, sub_add_cancel, hz']
    · rw [piecewise_eq_of_notMem _ _ _ hS, ← h₃ (Or.inl (hz'.symm ▸ hS)), hz', sub_self, zero_add]
  refine ContDiffAt.congr_of_eventuallyEq ?_ key
  rw [← hτt] at hc ha
  exact ((hc.comp _ hτ).sub (ha.comp _ hτ)).add
    (hG₀.contDiffAt.comp _ ((contDiffAt_height ha).comp (h t) hτ))

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a n : ℕ}

open Canon.BraidWord (componentSet isClosed_componentSet exists_componentSet eq_of_mem_componentSet)

/-- Near the point of a parameter a link consists of the points of nearby parameters. -/
theorem eventually_exists_param (L : Canon.ProperLink J M c a) {q : Canon.ComponentParam c a}
    (hq : q.IsValid) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝[L.image] q.point L.circle L.arc,
      ∃ s, |s - q.2| < δ ∧ q.curve L.circle L.arc s = y := by
  have hL := L.isProperLinkFamily
  obtain ⟨i, t⟩ := q
  -- the rest of the component, by parameters away from the given one
  obtain ⟨γ, R, hR, hγ, htR, hcover⟩ : ∃ (γ : ℝ → M) (R : Set ℝ), IsCompact R ∧
      ContinuousOn γ R ∧ γ t ∉ γ '' R ∧ γ = Canon.ComponentParam.curve L.circle L.arc (i, t) ∧
      componentSet L i ⊆ γ '' {s | |s - t| < δ} ∪ γ '' R := by
    rcases i with j | j
    · refine ⟨L.circle j, Icc (t + min δ (1 / 2)) (t + 1 - min δ (1 / 2)), isCompact_Icc,
        (hL.circle_smooth j).continuous.continuousOn, ?_, rfl, ?_⟩
      · rintro ⟨s, hs, he⟩
        obtain ⟨-, k, hk⟩ := hL.circle_injective j j s t he
        have hm : 0 < min δ (1 / 2 : ℝ) := lt_min hδ (by norm_num)
        have h1 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [hs.1, hs.2]
        have h2 : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [hs.1, hs.2]
        rw [Int.cast_lt] at h1 h2
        omega
      · rintro _ ⟨s, rfl⟩
        obtain ⟨s', hs', he⟩ :=
          (hL.circle_periodic j).exists_mem_Ico one_pos s (t - min δ (1 / 2))
        have hm : 0 < min δ (1 / 2 : ℝ) := lt_min hδ (by norm_num)
        rcases eq_or_lt_of_le hs'.1 with h | h
        · exact Or.inr ⟨s' + 1, ⟨by linarith [min_le_right δ (1 / 2 : ℝ)], by linarith⟩,
            (hL.circle_periodic j s').trans he.symm⟩
        rcases lt_or_ge s' (t + min δ (1 / 2)) with h' | h'
        · exact Or.inl ⟨s',
            show |s' - t| < δ from abs_lt.2 ⟨by linarith [min_le_left δ (1 / 2 : ℝ)],
            by linarith [min_le_left δ (1 / 2 : ℝ)]⟩, he.symm⟩
        · exact Or.inr ⟨s', ⟨h', by linarith [hs'.2]⟩, he.symm⟩
    · refine ⟨L.arc j, Icc 0 1 ∩ (Ioo (t - δ) (t + δ))ᶜ,
        isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl,
        (hL.arc_smooth j).continuousOn.mono inter_subset_left, ?_, rfl, ?_⟩
      · rintro ⟨s, ⟨hs, hs'⟩, he⟩
        obtain rfl := (hL.arc_injective j j s hs t hq he).2
        exact hs' ⟨by linarith, by linarith⟩
      · rintro _ ⟨s, hs, rfl⟩
        by_cases h : s ∈ Ioo (t - δ) (t + δ)
        · exact Or.inl ⟨s, show |s - t| < δ from abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩,
            rfl⟩
        · exact Or.inr ⟨s, ⟨hs, h⟩, rfl⟩
  obtain ⟨rfl, hcover⟩ := hcover
  set x := Canon.ComponentParam.point L.circle L.arc (i, t) with hx
  have hxi : x ∈ componentSet L i := by
    rcases i with j | j
    exacts [mem_range_self t, mem_image_of_mem _ hq]
  set K : Set M := Canon.ComponentParam.curve L.circle L.arc (i, t) '' R ∪
    ⋃ j ∈ {j | j ≠ i}, componentSet L j
  have hK : IsClosed K := (hR.image_of_continuousOn hγ).isClosed.union
    ((Set.toFinite _).isClosed_biUnion fun j _ => isClosed_componentSet L j)
  have hxK : x ∉ K := by
    rintro (h | h)
    · exact htR h
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      exact hj (eq_of_mem_componentSet hxj hxi)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hxK), self_mem_nhdsWithin]
    with y hyK hy
  obtain ⟨j, hj⟩ := exists_componentSet hy
  obtain rfl : j = i := by_contra fun hji => hyK (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
  rcases hcover hj with h | h
  · obtain ⟨s, hs, he⟩ := h
    exact ⟨s, hs, he⟩
  · exact absurd (Or.inl h) hyK

/-- Near a point of one of several graphs that never meet, a link that meets the box in them is,
at the heights of the box, on that graph. -/
theorem eventually_eq_graph {e : (EuclideanSpace ℝ (Fin 3)) → M} (he : Injective e)
    {L : Canon.ProperLink J M c a}
    {G : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))} (hGc : ∀ p, ContinuousOn (G p) (Icc 0 1))
    (hGh : ∀ p z, G p z 2 = z)
    (hGin : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      G p z 0 ∈ Ioo (0 : ℝ) (n + 1) ∧ G p z 1 ∈ Ioo (-1 : ℝ) 1)
    (hGinj : ∀ p q, ∀ z ∈ Icc (0 : ℝ) 1, G p z = G q z → p = q)
    (hin : L.image ∩ e '' box n = e '' ⋃ p, G p '' Icc 0 1)
    (p : Fin n) {z₀ : ℝ} (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝 (G p z₀), e v ∈ L.image → v 2 ∈ Icc (0 : ℝ) 1 → v = G p (v 2) := by
  set others : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ q ∈ {q : Fin n | q ≠ p}, G q '' Icc 0 1
  have hclosed : IsClosed others :=
    ((Set.toFinite _).isCompact_biUnion fun q _ =>
      isCompact_Icc.image_of_continuousOn (hGc q)).isClosed
  have hnot : G p z₀ ∉ others := fun h => by
    obtain ⟨q, hq, z, hz, hqz⟩ := mem_iUnion₂.1 h
    obtain rfl : z = z₀ := by
      simpa [hGh] using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) hqz
    exact hq (hGinj q p z hz hqz)
  have hU : IsOpen (((fun x : (EuclideanSpace ℝ (Fin 3)) => x 0) ⁻¹' Ioo (0 : ℝ) (n + 1) ∩
      (fun x : (EuclideanSpace ℝ (Fin 3)) => x 1) ⁻¹' Ioo (-1 : ℝ) 1) ∩ othersᶜ) :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))).inter hclosed.isOpen_compl
  filter_upwards [hU.mem_nhds ⟨hGin p z₀ hz₀, hnot⟩] with v ⟨⟨h₀, h₁⟩, ho⟩ hv h₂
  obtain ⟨w, hw, hwv⟩ := hin.subset
    ⟨hv, mem_image_of_mem e ⟨Ioo_subset_Icc_self h₀, Ioo_subset_Icc_self h₁, h₂⟩⟩
  obtain rfl := he hwv
  obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hw
  obtain rfl : q = p := by_contra fun hq => ho (mem_iUnion₂.2 ⟨q, hq, z, hz, rfl⟩)
  rw [hGh]

/-- A link meets a box in straight strands and another in graphs with their ends, and near each
point of the second the two follow one another outside the box: then the graphs continued by the
straight strands are smooth. -/
theorem contDiff_piecewise {e : (EuclideanSpace ℝ (Fin 3)) → M} {L L' : Canon.ProperLink J M c a}
    (h : SeesBraidIn e ([] : Canon.BraidWord n) L) {G : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hG : ∀ p, ContDiff ℝ ∞ (G p)) (hGh : ∀ p z, G p z 2 = z)
    (hGin : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      G p z 0 ∈ Ioo (0 : ℝ) (n + 1) ∧ G p z 1 ∈ Ioo (-1 : ℝ) 1)
    (hGinj : ∀ p q, ∀ z ∈ Icc (0 : ℝ) 1, G p z = G q z → p = q)
    (hGend : ∀ p, ∀ z ∈ ({0, 1} : Set ℝ),
      G p z = Canon.BraidWord.strand ([] : Canon.BraidWord n) p z)
    (hin : L'.image ∩ e '' box n = e '' ⋃ p, G p '' Icc 0 1)
    (hfollow : ∀ q : Canon.ComponentParam c a, q.IsValid →
      J.IsInteriorPoint (q.point L'.circle L'.arc) → ∃ g : ℝ → M, ContMDiffAt 𝓘(ℝ) J ∞ g q.2 ∧
        ∀ᶠ s in 𝓝 q.2, g s ∈ L.image ∧ (g s ∉ e '' box n ∨ q.curve L'.circle L'.arc s ∉ e '' box n →
          q.curve L'.circle L'.arc s = g s))
    (p : Fin n) :
    ContDiff ℝ ∞ ((Icc (0 : ℝ) 1).piecewise (G p)
      (Canon.BraidWord.strand ([] : Canon.BraidWord n) p)) := by
  set G₀ := Canon.BraidWord.strand ([] : Canon.BraidWord n)
  have hG₀ : ∀ p, ContDiff ℝ ∞ (G₀ p) := fun p => Canon.BraidWord.contDiff_strand _ p
  have hinv : ∀ y, invFun e (e y) = y := leftInverse_invFun h.isOpenEmbedding.injective
  refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
  by_cases hmid : z₀ ∈ Ioo (0 : ℝ) 1
  · refine (hG p).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmid] with z hz
    exact piecewise_eq_of_mem _ _ _ (Ioo_subset_Icc_self hz)
  by_cases hout : z₀ ∉ Icc (0 : ℝ) 1
  · refine (hG₀ p).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hout] with z hz
    exact piecewise_eq_of_notMem _ _ _ hz
  push Not at hout
  have hz₀ : z₀ ∈ ({0, 1} : Set ℝ) := by
    rcases eq_or_lt_of_le hout.1 with h' | h'
    · exact Or.inl h'.symm
    rcases eq_or_lt_of_le hout.2 with h'' | h''
    · exact Or.inr h''
    · exact absurd ⟨h', h''⟩ hmid
  have hin₀ : L.image ∩ e '' box n = e '' ⋃ p, G₀ p '' Icc 0 1 := h.inter_box
  -- the component of the second link through the end
  obtain ⟨hxL', -⟩ := hin.symm.subset
    ⟨G p z₀, mem_iUnion.2 ⟨p, z₀, hout, rfl⟩, rfl⟩
  obtain ⟨q, hq, hqx⟩ : ∃ q : Canon.ComponentParam c a, q.IsValid ∧
      q.point L'.circle L'.arc = e (G p z₀) := by
    rcases hxL' with hx | hx <;> obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
    · exact ⟨(Sum.inl i, s), trivial, hs⟩
    · exact ⟨(Sum.inr i, s), hs.1, hs.2⟩
  have hint : J.IsInteriorPoint (q.point L'.circle L'.arc) := hqx ▸ h.isInteriorPoint _
  set γ := q.curve L'.circle L'.arc with hγdef
  set t := q.2 with ht
  obtain ⟨hγ, himg, hv⟩ : ContMDiffAt 𝓘(ℝ) J ∞ γ t ∧ (∀ᶠ s in 𝓝 t, γ s ∈ L'.image) ∧
      Canon.curveVelocity J γ t ≠ 0 := by
    have hL' := L'.isProperLinkFamily
    rcases q with ⟨i | i, s⟩
    · exact ⟨hL'.circle_smooth i s, Eventually.of_forall (Canon.BraidWord.circle_mem_image L' i),
        hL'.circle_velocity i s⟩
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 s := by
      rw [J.isInteriorPoint_iff_not_isBoundaryPoint] at hint
      have hne : ¬(s = 0 ∨ s = 1) := fun hs => hint ((hL'.arc_boundary i s hq).2 hs)
      push Not at hne
      exact Icc_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm hne.1)) (lt_of_le_of_ne hq.2 hne.2)
    refine ⟨(hL'.arc_smooth i).contMDiffAt hI, ?_, ?_⟩
    · filter_upwards [hI] with r hr using Canon.BraidWord.arc_mem_image L' i hr
    · have := hL'.arc_velocity i s hq
      rwa [mfderivWithin_of_mem_nhds hI] at this
  have hγt : γ t = e (G p z₀) := hqx
  set y : ℝ → (EuclideanSpace ℝ (Fin 3)) := fun s => invFun e (γ s) with hy
  have hys : ContDiffAt ℝ ∞ y t :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_invFun _).comp_of_eq hγ hγt)
  have hyt : y t = G p z₀ := by simp only [hy, hγt, hinv]
  have hey : ∀ᶠ s in 𝓝 t, e (y s) = γ s := by
    filter_upwards [hγ.continuousAt.eventually_mem
      (h.isOpenEmbedding.isOpen_range.mem_nhds (by rw [hγt]; exact mem_range_self _))] with s hs
    obtain ⟨v, hv⟩ := hs
    simp only [hy, ← hv, hinv]
  have hgraph : ∀ᶠ s in 𝓝 t, y s 2 ∈ Icc (0 : ℝ) 1 → y s = G p (y s 2) := by
    filter_upwards [hey, himg, (hyt.symm ▸ hys.continuousAt.tendsto :
      Tendsto y (𝓝 t) (𝓝 (G p z₀))).eventually (eventually_eq_graph h.isOpenEmbedding.injective
        (fun p => (hG p).continuous.continuousOn) hGh hGin hGinj hin p hout)] with s h₁ h₂ h₃
    exact h₃ (h₁.symm ▸ h₂)
  -- the height moves at the end
  have hd : deriv (fun s => y s 2) t ≠ 0 := fun h0 => by
    have hy' : HasDerivAt y (deriv y t) t := (hys.differentiableAt (by simp)).hasDerivAt
    have hh : HasDerivAt (fun s => y s 2) 0 t :=
      h0 ▸ ((contDiffAt_height hys).differentiableAt (by simp)).hasDerivAt
    have hgr : HasDerivAt (fun s => G p (y s 2)) 0 t := by
      have := ((hG p).differentiable (by simp) _).hasDerivAt.scomp t hh
      rwa [zero_smul] at this
    have hdiff := hy'.sub hgr
    rw [sub_zero] at hdiff
    have hslope := hasDerivAt_iff_tendsto_slope.1 hdiff
    have hfreq : ∃ᶠ s in 𝓝[≠] t, slope (fun s => y s - G p (y s 2)) t s = 0 := by
      rw [frequently_nhdsWithin_iff, frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hgraph)
      have hcl : z₀ ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact hout
      have : (𝓝[Ioo (0 : ℝ) 1] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have htend : Tendsto (fun z => e (G p z)) (𝓝[Ioo (0 : ℝ) 1] z₀)
          (𝓝[L'.image] q.point L'.circle L'.arc) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
          (hin.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, Ioo_subset_Icc_self hz, rfl⟩, rfl⟩).1⟩
        rw [hqx]
        exact (h.isOpenEmbedding.continuous.comp (hG p).continuous).continuousWithinAt
      obtain ⟨z, ⟨s, hs, hsz⟩, hz⟩ :=
        ((htend.eventually (eventually_exists_param L' hq hδ)).and self_mem_nhdsWithin).exists
      have hsy : y s = G p z := by
        show invFun e (γ s) = _
        rw [show γ s = e (G p z) from hsz, hinv]
      obtain ⟨hsU, -⟩ := hball (show s ∈ Metric.ball t δ by rwa [Metric.mem_ball, Real.dist_eq])
      refine ⟨s, hsU, ?_, ?_⟩
      · rw [slope_def_module]
        simp [hsy, hyt, hGh]
      · rintro rfl
        have e₂ : z = z₀ := by
          simpa [hGh] using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2)
              (hsy.symm.trans hyt)
        rcases hz₀ with h' | h' <;> rw [← e₂] at h'
        · exact hz.1.ne' h'
        · exact hz.2.ne (mem_singleton_iff.1 h')
    have hy0 : deriv y t = 0 :=
      tendsto_nhds_unique_of_frequently_eq hslope tendsto_const_nhds hfreq
    refine hv ?_
    have hev : γ =ᶠ[𝓝 t] e ∘ y := hey.mono fun s hs => hs.symm
    show mfderiv 𝓘(ℝ) J γ t (1 : ℝ) = 0
    rw [hev.mfderiv_eq, mfderiv_comp t (h.contMDiff.mdifferentiableAt (by simp))
      (hys.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    show mfderiv (𝓡 3) J e (y t) (fderiv ℝ y t 1) = 0
    rw [fderiv_apply_one_eq_deriv, hy0]
    exact map_zero _
  -- so the second link leaves the box there, where it follows the first
  have houtside : ∃ᶠ s in 𝓝 t, y s 2 ∉ Icc (0 : ℝ) 1 := by
    intro hall
    simp only [not_not] at hall
    have ht2 : y t 2 = z₀ := by rw [hyt, hGh]
    rcases hz₀ with rfl | hz₁
    · exact hd (IsLocalMin.deriv_eq_zero (hall.mono fun s hs => by simpa [ht2] using hs.1))
    · obtain rfl : z₀ = 1 := hz₁
      exact hd (IsLocalMax.deriv_eq_zero (hall.mono fun s hs => by simpa [ht2] using hs.2))
  obtain ⟨g, hg, hgev⟩ := hfollow q hq hint
  have hnotB : ∀ v : (EuclideanSpace ℝ (Fin 3)), v 2 ∉ Icc (0 : ℝ) 1 → e v ∉ e '' box n := fun v hv
      ⟨w, hw, he⟩ =>
    hv (h.isOpenEmbedding.injective he ▸ hw.2.2)
  have hgt : g t = γ t :=
    tendsto_nhds_unique_of_frequently_eq hg.continuousAt hγ.continuousAt
      ((houtside.and_eventually (hey.and hgev)).mono fun s hs =>
        (hs.2.2.2 (Or.inr (show γ _ ∉ e '' box n from fun hB =>
          hnotB _ hs.1 (hs.2.1.symm ▸ hB)))).symm)
  set b : ℝ → (EuclideanSpace ℝ (Fin 3)) := fun s => invFun e (g s) with hb
  have hbs : ContDiffAt ℝ ∞ b t :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_invFun _).comp_of_eq hg (hgt.trans hγt))
  have hbt : b t = G₀ p z₀ := by simp only [hb, hgt, hγt, hinv, hGend p z₀ hz₀, G₀]
  have heb : ∀ᶠ s in 𝓝 t, e (b s) = g s := by
    filter_upwards [hg.continuousAt.eventually_mem
      (h.isOpenEmbedding.isOpen_range.mem_nhds (by rw [hgt, hγt]; exact mem_range_self _))]
      with s hs
    obtain ⟨v, hv⟩ := hs
    simp only [hb, ← hv, hinv]
  have hgraph₀ : ∀ᶠ s in 𝓝 t, b s 2 ∈ Icc (0 : ℝ) 1 → b s = G₀ p (b s 2) := by
    filter_upwards [heb, hgev, (hbt.symm ▸ hbs.continuousAt.tendsto :
      Tendsto b (𝓝 t) (𝓝 (G₀ p z₀))).eventually (eventually_eq_graph h.isOpenEmbedding.injective
        (fun p => (hG₀ p).continuous.continuousOn) (fun p z => Canon.BraidWord.strand_two _ p z)
        (fun p z hz => Canon.BraidWord.isInner_strand _ p z hz)
        (fun p q z _ e' => (Canon.BraidWord.strand_injective _ e').1) hin₀ p hout)]
      with s h₁ h₂ h₃
    exact h₃ (h₁.symm ▸ h₂.1)
  have hyz : y t 2 = z₀ := by rw [hyt, hGh]
  rw [← hyz]
  refine contDiffAt_piecewise_of_curves hys hbs hd (hG₀ p) ?_
  filter_upwards [hgraph, hgraph₀, hey, heb, hgev] with s h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁, h₂, fun hor => h.isOpenEmbedding.injective ?_⟩
  rw [h₃, h₄]
  refine h₅.2 ?_
  rcases hor with h' | h'
  · exact Or.inr fun hB => hnotB _ h' (h₃.symm ▸ hB)
  · exact Or.inl fun hB => hnotB _ h' (h₄.symm ▸ hB)

end Clasper.BraidBall
