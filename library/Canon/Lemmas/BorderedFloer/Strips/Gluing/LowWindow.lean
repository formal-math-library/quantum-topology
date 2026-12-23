/-
Windows far down a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.KernelMotion
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.EndCharts
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Windows far down

Far down the strip a deformation changes nothing, and a curve whose surface projection is not
constant near a puncture at `-∞` moves along the translations at points as far down as one likes.
A function of a point of the surface carried by a compact part of a chart sums over the points of
a tuple to a continuous function.

## Main results

* `BorderedFloer.Strips.DeformationData.exists_low`: nothing is deformed far down.
* `BorderedFloer.Strips.IsSimpleCurve.exists_moving_low`: moving points far down.
* `BorderedFloer.Strips.continuous_tupleSum`: sums over tuples.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- A function carried by a compact part of a chart, composed with the chart. -/
theorem continuous_indicator_chart {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [T2Space S] {c : OpenPartialHomeomorph S ℂ} {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ c.target)
    {φ : T → ℂ → ℝ} (hφ : ContinuousOn (Function.uncurry φ) (univ ×ˢ c.target))
    (h0 : ∀ t, ∀ y ∉ K, φ t y = 0) :
    Continuous fun q : T × S => c.source.indicator (fun a => φ q.1 (c a)) q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 ∈ c.source
  · have h : ContinuousAt (fun q : T × S => φ q.1 (c q.2)) q :=
      ContinuousAt.comp (g := Function.uncurry φ) (f := fun q : T × S => (q.1, c q.2))
        (hφ.continuousAt (prod_mem_nhds univ_mem (c.open_target.mem_nhds (c.map_source hq))))
        (continuousAt_fst.prodMk ((c.continuousAt hq).comp continuousAt_snd))
    exact h.congr (eventually_of_mem (prod_mem_nhds univ_mem (c.open_source.mem_nhds hq))
      fun p hp => (indicator_of_mem (f := fun a => φ p.1 (c a)) hp.2).symm)
  · have hC : IsClosed (c.symm '' K) :=
      (hK.image_of_continuousOn (c.continuousOn_symm.mono hKc)).isClosed
    have hnot : q.2 ∉ c.symm '' K := fun ⟨y, hy, he⟩ => hq (he ▸ c.map_target (hKc hy))
    refine (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem
      (prod_mem_nhds univ_mem (hC.isOpen_compl.mem_nhds hnot)) fun p hp => ?_)
    show (0 : ℝ) = c.source.indicator (fun a => φ p.1 (c a)) p.2
    symm
    by_cases hp' : p.2 ∈ c.source
    · rw [indicator_of_mem hp']
      exact h0 _ _ fun hy => hp.2 ⟨_, hy, c.left_inv hp'⟩
    · rw [indicator_of_notMem hp']

open SymmetricProductSpace in
/-- **Sums over the points of tuples.** -/
theorem continuous_tupleSum {T S : Type*} [TopologicalSpace T] [TopologicalSpace S] {d : ℕ}
    {φ : T → S → ℝ} (hφ : Continuous (Function.uncurry φ)) :
    Continuous fun q : T × SymmetricProductSpace S d => ((points q.2).map (φ q.1)).sum := by
  have hq : IsOpenQuotientMap
      (Prod.map id SymmetricProductSpace.mk : T × (Fin d → S) → T × SymmetricProductSpace S d) :=
    IsOpenQuotientMap.id.prodMap SymmetricProductSpace.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff]
  have h : Continuous fun q : T × (Fin d → S) => ∑ i, φ q.1 (q.2 i) :=
    continuous_finsetSum _ fun i _ => hφ.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  refine h.congr fun q => ?_
  simp only [Function.comp_apply, Prod.map_snd, Prod.map_fst, id_eq, points_mk, Multiset.map_coe,
    Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]

variable {X : Type} [TopologicalSpace X] {v : X → ℂ} {ι κ : Type} [Fintype κ]

/-- **Nothing is deformed far down.** -/
theorem DeformationData.exists_low [ChartedSpace (EuclideanHalfSpace 2) X] [Finite ι]
    (D : DeformationData v ι κ) :
    ∃ T : ℝ, ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ r,
      (D.deform b r).im < T ∨ (v r).im < T → D.deform b r = v r := by
  have := Fintype.ofFinite ι
  have hb1 : ∀ i, IsCompact (closedBall (0 : Fin (D.order i - 1) → ℂ) 1 ×ˢ
      closedBall (0 : ℂ) (D.cut i).rOut) :=
    fun i => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  choose C hC using fun i => (hb1 i).exists_bound_of_continuousOn
    ((contDiff_unfolding (χ := D.cut i) (m := D.order i)).continuous.continuousOn)
  choose C' hC' using fun l => ((isCompact_closedBall (0 : κ → ℝ) 1).prod
    (isCompact_closedBall (D.centre l) (D.bump l).rOut)).exists_bound_of_continuousOn
    (contDiff_heightShift D.bump).continuous.continuousOn
  set T := -(∑ i, (‖D.value i‖ + |C i|) + ∑ l, |C' l| + 1)
  refine ⟨T, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : D.Parameter) one_pos] with b hb r hr
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hb
  have hT : ∀ z : ℂ, ‖z‖ ≤ ∑ i, (‖D.value i‖ + |C i|) + ∑ l, |C' l| → ¬ z.im < T :=
    fun z hz h => by
    have := (Complex.abs_im_le_norm z).trans hz
    linarith [neg_abs_le z.im]
  have hge : 0 ≤ ∑ i, (‖D.value i‖ + |C i|) :=
    Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hge' : 0 ≤ ∑ l, |C' l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  by_cases hcore : ∃ i, r ∈ D.core i
  · obtain ⟨i, z, hz, rfl⟩ := hcore
    have hmem : (D.disc i).symm z ∈ (D.disc i).source :=
      (D.disc i).map_target (D.closedBall_subset i hz)
    have hval : ∀ b : D.Parameter, ‖b.1‖ ≤ 1 → ‖D.deform b ((D.disc i).symm z)‖ ≤
        ∑ i, (‖D.value i‖ + |C i|) + ∑ l, |C' l| := fun b hb => by
      rw [D.deform_of_mem b hmem, (D.disc i).right_inv (D.closedBall_subset i hz)]
      have h1 : ‖unfolding (D.cut i) (D.order i) (b.1 i) z‖ ≤ |C i| :=
        ((hC i) (b.1 i, z) ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm b.1 i).trans hb), hz⟩).trans
          (le_abs_self _)
      have h2 := Finset.single_le_sum (f := fun i => ‖D.value i‖ + |C i|)
        (fun i _ => add_nonneg (norm_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      linarith [norm_add_le (D.value i) (unfolding (D.cut i) (D.order i) (b.1 i) z)]
    refine absurd hr (not_or.2 ⟨hT _ (hval b hb.1), ?_⟩)
    have h0 := hval 0 (by simp)
    rw [D.deform_zero] at h0
    exact hT _ h0
  push Not at hcore
  by_cases hl : ∀ l, (D.bump l).rOut ≤ dist (v r) (D.centre l)
  · exact D.deform_eq_self b hcore hl
  push Not at hl
  obtain ⟨l, hl⟩ := hl
  have hval : ∀ β : κ → ℝ, ‖β‖ ≤ 1 → ‖heightShift D.bump β (v r)‖ ≤
      ∑ i, (‖D.value i‖ + |C i|) + ∑ l, |C' l| := fun β hβ => by
    have h1 := (hC' l (β, v r) ⟨mem_closedBall_zero_iff.2 hβ, mem_closedBall.2 hl.le⟩).trans
      (le_abs_self _)
    have h2 := Finset.single_le_sum (f := fun l => |C' l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
    exact (h1.trans h2).trans (le_add_of_nonneg_left hge)
  refine absurd hr (not_or.2 ⟨?_, ?_⟩)
  · rw [D.deform_of_notMem_core b hcore]
    exact hT _ (hval b.2 hb.2)
  · have h0 := hval 0 (by simp)
    rw [heightShift_zero] at h0
    exact hT _ h0

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {V : Set H.Surface}
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}

/-- The point of the coordinates `(s, t)` as a complex number. -/
def windowPoint (s : ℝ) (t : ℝ) : ℂ := s + t * Complex.I

@[simp] theorem re_windowPoint (s t : ℝ) : (windowPoint s t).re = s := by simp [windowPoint]

@[simp] theorem im_windowPoint (s t : ℝ) : (windowPoint s t).im = t := by simp [windowPoint]

/-- The derivative of the point in the time. -/
theorem hasDerivAt_windowPoint (s t : ℝ) : HasDerivAt (windowPoint s) Complex.I t := by
  unfold windowPoint
  simpa using (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)

/-- **Moving points far down.**  Near a puncture at `-∞` about which the surface projection is not
constant, it moves with the time as far down as one likes. -/
theorem IsSimpleCurve.exists_moving_low
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm) (c : StripChart v)
    (hc : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source)
    (hnb : insert q₀ c.source ∈ 𝓝 q₀) {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hψq : u q₀ ∈ ψ.source)
    (hne : ¬ ∀ᶠ p in 𝓝 q₀, u p = u q₀) (T : ℝ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t < T, windowPoint s t ∈ c.target ∧
      u (c.invFun (windowPoint s t)) ∈ ψ.source ∧
      deriv (fun t => ψ (u (c.invFun (windowPoint s t)))) t ≠ 0 := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨R, hR⟩ := exists_high_bot h.isStripMap hq₀ c hnb hcv
    (N := u ⁻¹' ψ.source) (h.continuous.1.continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds hψq))
  by_contra! hcon
  -- the values are constant in the time
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t < R, windowPoint s t ∈ c.target ∧
      u (c.invFun (windowPoint s t)) ∈ ψ.source := fun s hs t ht =>
    hR _ (by simpa [closedStrip] using hs) (by simpa using ht)
  have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t < min R T,
      u (c.invFun (windowPoint s t)) = u q₀ := by
    intro s hs t₀ ht₀
    set f := fun t => ψ (u (c.invFun (windowPoint s t)))
    have hdiff : ∀ t < min R T, DifferentiableAt ℝ f t := fun t ht => by
      obtain ⟨h1, h2⟩ := hmem s (Ioo_subset_Icc_self hs) t (ht.trans_le (min_le_left _ _))
      have hrb : c.invFun (windowPoint s t) ∉ (𝓡∂ 2).boundary X := fun hb =>
        (c.mem_boundary_iff _ (c.map_target' h1)).1 hb
          (by rw [c.right_inv' h1]; simpa [openStrip] using hs)
      have hd := contDiffAt_reading hJ h hc (c.map_target' h1) hrb hψ h2
      rw [c.right_inv' h1] at hd
      exact (hd.differentiableAt (by simp)).comp (f := windowPoint s) t
        (hasDerivAt_windowPoint s t).differentiableAt
    have heq : ∀ t ≤ t₀, f t = f t₀ := fun t ht => by
      refine IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio
        (fun t ht' => (hdiff t ht').differentiableWithinAt) (fun t ht' => ?_) (ht.trans_lt ht₀) ht₀
      have hm := hmem s (Ioo_subset_Icc_self hs) t (lt_of_lt_of_le ht' (min_le_left _ _))
      exact hcon s hs t (lt_of_lt_of_le ht' (min_le_right _ _)) hm.1 hm.2
    have hlim : Tendsto (fun t => u (c.invFun (windowPoint s t))) atBot (𝓝 (u q₀)) := by
      refine (h.continuous.1.tendsto q₀).comp fun N hN => ?_
      obtain ⟨R', hR'⟩ := exists_high_bot h.isStripMap hq₀ c hnb hcv hN
      exact (eventually_lt_atBot R').mono fun t ht =>
        (hR' _ (by simpa [closedStrip] using Ioo_subset_Icc_self hs) (by simpa using ht)).2
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ((eventually_le_atBot t₀).mono fun t ht => ?_)
    exact (ψ.injOn (hmem s (Ioo_subset_Icc_self hs) t
      ((ht.trans_lt ht₀).trans_le (min_le_left _ _))).2
      (hmem s (Ioo_subset_Icc_self hs) t₀ (ht₀.trans_le (min_le_left _ _))).2 (heq t ht)).symm
  -- so it is constant near the puncture
  refine hne ?_
  have hdown := eventually_nhdsWithin_iff.1
    ((h.tendsto.1 q₀ hq₀).eventually (eventually_lt_atBot (min R T)))
  filter_upwards [hdown, hnb] with p hp hpc
  rcases hpc with rfl | hps
  · rfl
  have hpt : v p ∈ c.target := hcv hps ▸ c.map_source' hps
  have hre : (v p).re ∈ Icc (0 : ℝ) 1 := h.strip p (disjoint_left.1 hc hps)
  have him := hp fun he => disjoint_left.1 hc hps (.inl (he ▸ hq₀))
  rw [show p = c.invFun (v p) by rw [← hcv hps]; exact (c.left_inv' hps).symm]
  have hcw : ContinuousWithinAt (fun z => u (c.invFun z)) c.target (v p) :=
    h.continuous.1.continuousAt.comp_continuousWithinAt (c.continuousOn_invFun _ hpt)
  set d : ℝ := if (v p).re ≤ 1 / 2 then 1 else -1 with hd
  have hpath : Tendsto (fun ε : ℝ => windowPoint ((v p).re + ε * d) (v p).im) (𝓝[>] 0)
      (𝓝 (v p)) := by
    have hc' : Continuous fun ε : ℝ => windowPoint ((v p).re + ε * d) (v p).im := by
      unfold windowPoint
      fun_prop
    have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [windowPoint, Complex.re_add_im] using this
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, (v p).re + ε * d ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    rw [hd]
    split_ifs <;> constructor <;> nlinarith [hre.1, hre.2, hε.1, hε.2]
  refine tendsto_nhds_unique (hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpath, hin.mono
    fun ε hε => (hmem _ (Ioo_subset_Icc_self hε) _ (him.trans_le (min_le_left _ _))).1⟩)) ?_
  exact tendsto_const_nhds.congr' (hin.mono fun ε hε => (hconst _ hε _ him).symm)

end BorderedFloer.Strips
