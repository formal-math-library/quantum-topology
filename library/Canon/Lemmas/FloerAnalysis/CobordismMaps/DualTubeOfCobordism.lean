/-
A two-handle cobordism with the tube of the dual knot gives a dual tube.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Dual tubes of two-handle cobordisms

The outgoing end of a two-handle cobordism along a tube `T` is, off a closed set, the top of the
cylinder off the closed solid torus.  A tube of the dual knot reads this identification as the
twist of `T` at the radii above one, so it fills the closed set, preserves orientation, and the
twist extends the identification to a bijection that makes it a dual tube.

## Main definitions

* `FloerAnalysis.IsExteriorMap W T c i V`: `i` reads the outgoing end at the top of the cylinder.
* `FloerAnalysis.DualTube.ofTwoHandle`: the dual tube of a two-handle cobordism.

## Main results

* `FloerAnalysis.exists_isExteriorMap`: a two-handle cobordism has such a map.
* `FloerAnalysis.DualTube.outEnd_ofTwoHandle`: the identification is that of the cobordism.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.Tube

/-- Whether two pairs of coordinates give the same point does not depend on the tube. -/
theorem apply_eq_apply_of_apply_eq {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {L : Link (𝓡 3) M 1} {L' : Link (𝓡 3) M' 1}
    (T : Tube L) (T' : Tube L') {a b : ℝ × ℂ} (h : T 0 a = T 0 b) : T' 0 a = T' 0 b :=
  T'.apply_eq_iff.2 (T.apply_eq_iff.1 h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1} (T : Tube L)

/-- A closed solid torus of any radius is the image of one period of it. -/
theorem image_univ_prod_closedBall (r : ℝ) :
    T 0 '' (univ ×ˢ Metric.closedBall 0 r) =
      T 0 '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 r) := by
  refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
  rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
  have h2 : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨(toIcoMod h2 0 s, w), ⟨Ico_subset_Icc_self ?_, hw⟩, ?_⟩
  · simpa using toIcoMod_mem_Ico h2 0 s
  · rw [T.apply_eq_iff]
    refine ⟨rfl, rfl, -toIcoDiv h2 0 s, ?_⟩
    have h := toIcoMod_add_toIcoDiv_zsmul h2 0 s
    rw [zsmul_eq_mul] at h
    push_cast
    linarith

/-- The twist read in the tube, the core kept. -/
def turnKeepCore (p : ℝ × ℂ) : M := if p.2 = 0 then T 0 p else T.dualTurnMap p

/-- Off the core it is the twist. -/
theorem turnKeepCore_of_ne {p : ℝ × ℂ} (hp : p.2 ≠ 0) : T.turnKeepCore p = T.dualTurnMap p :=
  if_neg hp

/-- The twist read in the tube, the core kept, has period `2π`. -/
theorem turnKeepCore_add_two_pi (t : ℝ) (w : ℂ) :
    T.turnKeepCore (t + 2 * Real.pi, w) = T.turnKeepCore (t, w) := by
  unfold turnKeepCore
  split_ifs
  · exact T.periodic 0 t w
  · exact T.dualTurnMap_add_two_pi t w

/-- The twist keeps the radius. -/
theorem exists_turnKeepCore_eq (p : ℝ × ℂ) :
    ∃ r, ‖r.2‖ = ‖p.2‖ ∧ T 0 r = T.turnKeepCore p := by
  by_cases hp : p.2 = 0
  · exact ⟨p, rfl, (if_pos hp).symm⟩
  · obtain ⟨a, rfl⟩ : ∃ a, dualPolarMap a = p := ⟨_, dualPolarMap_log hp⟩
    exact ⟨_, norm_snd_dualPolarMap_dualTurn a,
      (T.dualTurnMap_dualPolarMap a).symm.trans (T.turnKeepCore_of_ne hp).symm⟩

/-- Every point of the tube is a twisted one of the same radius. -/
theorem exists_turnKeepCore (r : ℝ × ℂ) :
    ∃ p, ‖p.2‖ = ‖r.2‖ ∧ T.turnKeepCore p = T 0 r := by
  by_cases hr : r.2 = 0
  · exact ⟨r, rfl, if_pos hr⟩
  · obtain ⟨a, rfl⟩ : ∃ a, dualPolarMap (dualTurn a) = r :=
      ⟨dualTurn.symm (r.1, Complex.log r.2), by
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact dualPolarMap_log hr⟩
    refine ⟨_, (norm_snd_dualPolarMap_dualTurn a).symm, ?_⟩
    rw [T.turnKeepCore_of_ne (Complex.exp_ne_zero _), T.dualTurnMap_dualPolarMap]

/-- Coordinates with the same twisted point give the same point of any tube. -/
theorem apply_eq_apply_of_turnKeepCore_eq {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {L' : Link (𝓡 3) M' 1} (T' : Tube L')
    {p q : ℝ × ℂ} (h : T.turnKeepCore p = T.turnKeepCore q) : T' 0 p = T' 0 q := by
  obtain ⟨a, ha, hae⟩ := T.exists_turnKeepCore_eq p
  obtain ⟨b, hb, hbe⟩ := T.exists_turnKeepCore_eq q
  have hab : ‖p.2‖ = ‖q.2‖ := by
    rw [← ha, ← hb, (T.injective (hae.trans (h.trans hbe.symm))).2.1]
  refine T.apply_eq_apply_of_apply_eq T' ?_
  by_cases hp : p.2 = 0
  · have hq : q.2 = 0 := norm_eq_zero.1 (by rw [← hab, hp, norm_zero])
    rwa [turnKeepCore, turnKeepCore, if_pos hp, if_pos hq] at h
  · have hq : q.2 ≠ 0 := fun e => hp (norm_eq_zero.1 (by rw [hab, e, norm_zero]))
    obtain ⟨a, rfl⟩ : ∃ a, dualPolarMap a = p := ⟨_, dualPolarMap_log hp⟩
    obtain ⟨b, rfl⟩ : ∃ b, dualPolarMap b = q := ⟨_, dualPolarMap_log hq⟩
    have step : ∀ {a b : ℝ × ℂ}, T 0 (dualPolarMap a) = T 0 (dualPolarMap b) →
        T 0 (dualPolarMap (dualTurn a)) = T 0 (dualPolarMap (dualTurn b)) := fun {a b} e => by
      rw [← T.dualTurnMap_dualPolarMap a, ← T.dualTurnMap_dualPolarMap b,
        ← T.dualDescend_apply T.dualTurnMap_add_two_pi (dualPolarMap a),
        ← T.dualDescend_apply T.dualTurnMap_add_two_pi (dualPolarMap b), e]
    rw [T.turnKeepCore_of_ne hp, T.turnKeepCore_of_ne hq, T.dualTurnMap_dualPolarMap,
      T.dualTurnMap_dualPolarMap] at h
    have h3 := step (step h)
    rwa [dualTurn_cube, dualTurn_cube] at h3

end Knot.Tube

namespace FloerAnalysis

open Knot.Tube

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {K' : Knot.Link (𝓡 3) X'.carrier 1} {T' : Knot.Tube K'} {W : BasedCobordism X X'}
  {c : X.carrier × unitInterval → W.bordism.carrier} {i : X'.carrier → X.carrier}
  {V : Set X'.carrier}

/-- The map `i` carries the open set `V` diffeomorphically, with the orientations, onto the
complement of the closed solid torus of `T`, and reads the outgoing end at the top of the
cylinder. -/
structure IsExteriorMap (W : BasedCobordism X X') (T : Knot.Tube K)
    (c : X.carrier × unitInterval → W.bordism.carrier) (i : X'.carrier → X.carrier)
    (V : Set X'.carrier) : Prop where
  isOpen : IsOpen V
  isClosedEmbedding : Topology.IsClosedEmbedding c
  injective_outEnd : Injective W.bordism.outEnd
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ i V
  preservesAt : ∀ y ∈ V, X'.orientation.PreservesAt X.orientation i y
  image_eq : i '' V = T.closedTubeᶜ
  outEnd_eq : ∀ y ∈ V, W.bordism.outEnd y = c (i y, 1)
  basepoint_mem : X'.basepoint ∈ V
  apply_basepoint : i X'.basepoint = X.basepoint

/-- **A two-handle cobordism** reads its outgoing end off a closed set as the exterior. -/
theorem exists_isExteriorMap (h : W.IsTwoHandle T c) : ∃ i V, IsExteriorMap W T c i V := by
  obtain ⟨-, hb, S, f, γ, hS, htr, hγ, harc⟩ := h
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, hbd, -, i, B, hB, hsm, -, hor, himg, htop, -⟩ := htr
  have houtinj : Injective W.bordism.outEnd := fun a b e =>
    Sum.inr_injective (hbd.2.1.injective (a₁ := Sum.inr a) (a₂ := Sum.inr b) e)
  have hBc : IsClosed B := by
    obtain ⟨g, -, hg, -, rfl, -⟩ := hB
    refine ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      (hg.continuousOn.mono ?_)).isClosed
    exact prod_mono (singleton_subset_iff.2 (Metric.mem_ball_self one_pos)) Subset.rfl
  have hST : range S.toFun ⊆ T.closedTube := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    have hn : ‖(⟨u.1 0, u.1 1⟩ : ℂ)‖ = 1 := by
      have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h1
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      simp only [Real.norm_eq_abs, sq_abs] at h1
      show u.1 0 * u.1 0 + u.1 1 * u.1 1 = 1
      linarith [h1, sq (u.1 0), sq (u.1 1)]
    have hz : (⟨u.1 0, u.1 1⟩ : ℂ) ≠ 0 := fun e => by simp [e] at hn
    rw [hS u v (Complex.arg ⟨u.1 0, u.1 1⟩) (by rw [Complex.cos_arg hz, hn, div_one])
      (by rw [Complex.sin_arg, hn, div_one])]
    refine T.mem_closedTube_iff_one.2 ⟨_, ?_, rfl⟩
    have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq]
  have hVo : IsOpen (Bᶜ ∩ i ⁻¹' T.closedTubeᶜ) :=
    hsm.continuousOn.isOpen_inter_preimage hBc.isOpen_compl T.isClosed_closedTube.isOpen_compl
  have htop' : ∀ y ∈ Bᶜ ∩ i ⁻¹' T.closedTubeᶜ, W.bordism.outEnd y = c (i y, 1) :=
    fun y hy => htop y hy.1 fun hm => hy.2 (hST hm)
  have himg' : i '' (Bᶜ ∩ i ⁻¹' T.closedTubeᶜ) = T.closedTubeᶜ := by
    rw [image_inter_preimage, himg, inter_eq_right]
    exact fun x hx hm => hx (hST (range_comp_subset_range _ S.toFun hm))
  obtain ⟨y, hy, hye⟩ := himg'.ge (show X.basepoint ∈ T.closedTubeᶜ from hb)
  have hyb : y = X'.basepoint := houtinj (by
    rw [htop' y hy, hye, ← hγ 1, harc.fst_eq_snd (Or.inr rfl)]
    exact W.arc.target)
  subst hyb
  exact ⟨i, _, hVo, hc, houtinj, hsm.mono inter_subset_left, fun y hy => hor y hy.1, himg', htop',
    hy, hye⟩

namespace IsExteriorMap

variable (hi : IsExteriorMap W T c i V)
include hi

/-- The point over a point off the closed solid torus. -/
theorem mem_of_outEnd_eq {x : X.carrier} (hx : x ∉ T.closedTube) {y : X'.carrier}
    (he : W.bordism.outEnd y = c (x, 1)) : y ∈ V ∧ i y = x := by
  obtain ⟨y', hy', rfl⟩ := hi.image_eq.ge (show x ∈ T.closedTubeᶜ from hx)
  obtain rfl := hi.injective_outEnd (he.trans (hi.outEnd_eq y' hy').symm)
  exact ⟨hy', rfl⟩

/-- On its open set the map is injective. -/
theorem injOn : InjOn i V := fun a ha b hb e =>
  hi.injective_outEnd (by rw [hi.outEnd_eq a ha, hi.outEnd_eq b hb, e])

/-- The points over the top of the cylinder off the solid torus of radius two form a closed
subset. -/
theorem exists_isClosed_subset : ∃ U, IsClosed U ∧ U ⊆ V ∧
    ∀ y ∈ V, i y ∉ T 0 '' {q | ‖q.2‖ < 2} → y ∈ U := by
  refine ⟨W.bordism.outEnd ⁻¹' (c '' ((T 0 '' {q | ‖q.2‖ < 2})ᶜ ×ˢ {(1 : unitInterval)})),
    (hi.isClosedEmbedding.isClosedMap _
      ((T.isOpenMap 0 _ (isOpen_lt continuous_snd.norm
        (continuous_const (y := (2 : ℝ))))).isClosed_compl.prod
        (isClosed_singleton (x := (1 : unitInterval))))).preimage W.bordism.outEnd.continuous,
    fun y hy => ?_, fun y hy hm => ?_⟩
  · rw [mem_preimage, mem_image] at hy
    obtain ⟨⟨x, t⟩, hxt, he⟩ := hy
    obtain ⟨hx, ht⟩ := mem_prod.1 hxt
    obtain rfl : t = 1 := ht
    refine (hi.mem_of_outEnd_eq (fun hm => hx ?_) he.symm).1
    obtain ⟨a, ha, rfl⟩ := T.mem_closedTube_iff_one.1 hm
    exact ⟨a, lt_of_le_of_lt ha one_lt_two, rfl⟩
  · rw [mem_preimage, mem_image]
    exact ⟨(i y, 1), mem_prod.2 ⟨hm, rfl⟩, (hi.outEnd_eq y hy).symm⟩

variable (hd : W.IsDualTube T c T')
include hd

/-- At the radii above one the dual tube reads the map as the twist of the tube. -/
theorem apply_tube {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) :
    T' 0 p ∈ V ∧ i (T' 0 p) = T.dualTurnMap p := by
  obtain ⟨⟨t, z⟩, rfl⟩ : ∃ q, dualPolarMap q = p :=
    ⟨_, dualPolarMap_log (norm_pos_iff.1 (zero_lt_one.trans hp))⟩
  rw [norm_snd_dualPolarMap, Real.one_lt_exp_iff] at hp
  rw [T.dualTurnMap_dualPolarMap]
  have he : Complex.exp ((Real.log z.re : ℝ) : ℂ) = ((z.re : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp]
  refine hi.mem_of_outEnd_eq (fun hm => ?_) ?_
  · obtain ⟨a, ha, hae⟩ := T.mem_closedTube_iff_one.1 hm
    rw [(T.injective (s := a.1) (w := a.2) hae).2.1] at ha
    rw [Complex.norm_exp, dualTurn_apply, Real.exp_le_one_iff] at ha
    exact hp.not_ge ha
  · have h := hd t (Real.log z.re) z.im
    rw [he, Complex.re_add_im] at h
    refine h.trans (congrArg (fun w => c (T 0 (z.im - t, Complex.exp w), (1 : unitInterval))) ?_)
    apply Complex.ext <;> simp [dualTurn_apply]

/-- A point over the tube of `T` is the point of the dual tube of the same radius. -/
theorem exists_tube_eq {y : X'.carrier} (hy : y ∈ V) {r : ℝ × ℂ} (hr : T 0 r = i y) :
    ∃ q, 1 < ‖q.2‖ ∧ ‖q.2‖ = ‖r.2‖ ∧ T' 0 q = y := by
  have hr1 : 1 < ‖r.2‖ := not_le.1 fun hle =>
    (hi.image_eq.le ⟨_, hy, rfl⟩) (T.mem_closedTube_iff_one.2 ⟨r, hle, hr⟩)
  obtain ⟨a, rfl⟩ : ∃ a, dualPolarMap (dualTurn a) = r :=
    ⟨dualTurn.symm (r.1, Complex.log r.2), by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact dualPolarMap_log (norm_pos_iff.1 (zero_lt_one.trans hr1))⟩
  rw [norm_snd_dualPolarMap_dualTurn] at hr1
  obtain ⟨haV, hai⟩ := hi.apply_tube hd hr1
  exact ⟨_, hr1, (norm_snd_dualPolarMap_dualTurn a).symm,
    hi.injOn haV hy (by rw [hai, T.dualTurnMap_dualPolarMap, hr])⟩

/-- The closed solid torus of the dual knot lies off the open set. -/
theorem tube_notMem {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) : T' 0 p ∉ V := by
  intro hpV
  obtain ⟨U, hUc, hUV, hU⟩ := hi.exists_isClosed_subset
  have key : ∀ q : ℝ × ℂ, ‖q.2‖ ≤ 1 → T' 0 q ∈ V → T' 0 q ∈ U := by
    intro q hq hqV
    refine hU _ hqV ?_
    rintro ⟨r, -, hr⟩
    obtain ⟨a, ha, -, hae⟩ := hi.exists_tube_eq hd hqV hr
    rw [(T'.injective (s := a.1) (w := a.2) hae).2.1] at ha
    exact ha.not_ge hq
  have h1 : T' 0 ((0, 1) : ℝ × ℂ) ∈ V := by
    obtain ⟨C, hC, hCle⟩ : ∃ C : Set (ℝ × ℂ), IsPreconnected C ∧ ∀ q, q ∈ C ↔ ‖q.2‖ ≤ 1 :=
      ⟨univ ×ˢ Metric.closedBall 0 1,
        isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected,
        fun q => by rw [mem_prod, mem_closedBall_zero_iff]; exact and_iff_right (mem_univ _)⟩
    by_contra hqV
    have hu : IsOpen {q : ℝ × ℂ | T' 0 q ∈ V} := hi.isOpen.preimage (T'.continuous 0)
    have hv : IsOpen {q : ℝ × ℂ | T' 0 q ∉ U} :=
      (hUc.preimage (T'.continuous 0)).isOpen_compl
    have hp1 : ((0, 1) : ℝ × ℂ) ∈ C := (hCle _).2 (by rw [norm_one])
    obtain ⟨r, hr, hrV, hrU⟩ := hC {q | T' 0 q ∈ V} {q | T' 0 q ∉ U} hu hv
      (fun r _ => (em (T' 0 r ∈ V)).imp id fun hn hm => hn (hUV hm))
      ⟨p, (hCle p).2 hp, hpV⟩ ⟨_, hp1, fun hm => hqV (hUV hm)⟩
    exact hrU (key r ((hCle r).1 hr) hrV)
  have hf : Tendsto (fun r : ℝ => ((0 : ℝ), (r : ℂ))) (𝓝[>] 1) (𝓝 ((0, 1) : ℝ × ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const.prodMk Complex.continuous_ofReal).tendsto (1 : ℝ))
  have hl : Tendsto (fun r : ℝ => T 0 (0, (r : ℂ))) (𝓝[>] 1) (𝓝 (T 0 (0, 1))) :=
    (T.continuous 0).continuousAt.tendsto.comp hf
  have hr : Tendsto (fun r : ℝ => T 0 (0, (r : ℂ))) (𝓝[>] 1) (𝓝 (i (T' 0 (0, 1)))) := by
    refine ((((hi.contMDiffOn.contMDiffAt (hi.isOpen.mem_nhds h1)).continuousAt).comp
      (T'.continuous 0).continuousAt).tendsto.comp hf).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    refine (hi.apply_tube hd (p := (0, (r : ℂ))) (by simpa [abs_of_pos hr0] using hr)).2.trans ?_
    rw [Knot.Tube.dualTurnMap, ← Complex.ofReal_log hr0.le, dualTurn_apply, dualPolarMap]
    refine congrArg (T 0) (Prod.ext (by simp) ?_)
    simp [show (⟨Real.log r, 0⟩ : ℂ) = ((Real.log r : ℝ) : ℂ) from rfl, ← Complex.ofReal_exp,
      Real.exp_log hr0]
  exact hi.image_eq.le ⟨_, h1, tendsto_nhds_unique hr hl⟩
    (T.mem_closedTube_iff_one.2 ⟨(0, 1), by simp, rfl⟩)

/-- The open set and the tube of the dual knot cover the manifold. -/
theorem mem_or_mem_range (y : X'.carrier) : y ∈ V ∨ y ∈ range (T' 0) := by
  obtain ⟨U, hUc, hUV, hU⟩ := hi.exists_isClosed_subset
  have heq : V ∪ range (T' 0) = U ∪ T' 0 '' (univ ×ˢ Metric.closedBall 0 2) := by
    refine Set.ext fun y => ⟨?_, fun h => h.elim (fun h => Or.inl (hUV h)) fun ⟨q, _, hq⟩ =>
      Or.inr ⟨q, hq⟩⟩
    rintro (hy | ⟨q, rfl⟩)
    · by_cases hm : i y ∈ T 0 '' {q | ‖q.2‖ < 2}
      · obtain ⟨r, (hr2 : ‖r.2‖ < 2), hr⟩ := hm
        obtain ⟨a, -, han, hae⟩ := hi.exists_tube_eq hd hy hr
        exact Or.inr ⟨a, mem_prod.2 ⟨mem_univ _, mem_closedBall_zero_iff.2 (han ▸ hr2.le)⟩, hae⟩
      · exact Or.inl (hU y hy hm)
    · by_cases hq : ‖q.2‖ ≤ 2
      · exact Or.inr ⟨q, mem_prod.2 ⟨mem_univ _, mem_closedBall_zero_iff.2 hq⟩, rfl⟩
      · have hqV := (hi.apply_tube hd (one_lt_two.trans (not_le.1 hq))).1
        refine Or.inl (hU _ hqV ?_)
        rintro ⟨r, (hr : ‖r.2‖ < 2), he⟩
        obtain ⟨a, -, han, hae⟩ := hi.exists_tube_eq hd hqV he
        rw [(T'.injective (s := a.1) (w := a.2) hae).2.1] at han
        exact hq (han ▸ hr.le)
  have hcl : IsClopen (V ∪ range (T' 0)) := by
    refine ⟨heq ▸ hUc.union ?_, hi.isOpen.union (T'.isOpenMap 0).isOpen_range⟩
    rw [T'.image_univ_prod_closedBall]
    exact ((isCompact_Icc.prod (isCompact_closedBall 0 2)).image (T'.continuous 0)).isClosed
  exact (hcl.eq_univ ⟨_, Or.inl hi.basepoint_mem⟩).ge (mem_univ y)

/-- **The tube of the dual knot preserves orientation.** -/
theorem preservesOrientation_tube (hT : T.PreservesOrientation X.orientation) :
    T'.PreservesOrientation X'.orientation := by
  intro j
  rw [Subsingleton.elim j 0]
  set o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hs : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) 1 (T' 0) p := fun p =>
    ((T'.contMDiff_self 0).of_le (by simp)).contMDiffAt
  have hA : IsOpen {p | o.PreservesAt X'.orientation (T' 0) p} :=
    isOpen_iff_mem_nhds.2 fun p hp => Manifold.Orientation.PreservesAt.eventually hp (hs p)
  have hA' : IsClosed {p | o.PreservesAt X'.orientation (T' 0) p} := by
    refine isClosed_of_closure_subset fun p hp => ?_
    exact Manifold.Orientation.preservesAt_of_mem_closure (hs p) (T'.mfderiv_self_bijective 0 p) hp
  have hp₀ : ((0, 2) : ℝ × ℂ) ∈ {p | o.PreservesAt X'.orientation (T' 0) p} := by
    have h2 : 1 < ‖((0, 2) : ℝ × ℂ).2‖ := by simp
    have hev : T.dualTurnMap =ᶠ[𝓝 ((0, 2) : ℝ × ℂ)] i ∘ T' 0 := Filter.mem_of_superset
      ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds h2) fun q hq =>
        (hi.apply_tube hd hq).2.symm
    have hV := (hi.apply_tube hd h2).1
    exact Manifold.Orientation.PreservesAt.of_comp_left (hi.preservesAt _ hV)
      ((T.contMDiffAt_dualTurnMap_and_preservesAt hT (by simp)).2.congr_of_eventuallyEq hev)
      ((hi.contMDiffOn.contMDiffAt (hi.isOpen.mem_nhds hV)).mdifferentiableAt (by simp))
      ((T'.contMDiff_self 0).mdifferentiableAt (by simp))
  exact fun p => (IsClopen.eq_univ ⟨hA', hA⟩ ⟨_, hp₀⟩).ge (mem_univ p)

/-- The map and the twist together are a bijection. -/
theorem exists_equiv : ∃ e : X'.carrier ≃ X.carrier,
    (∀ y ∈ V, e y = i y) ∧ ∀ p, e (T' 0 p) = T.turnKeepCore p := by
  classical
  let f : X'.carrier → X.carrier := fun y =>
    if y ∈ V then i y else T'.dualDescend T.turnKeepCore y
  have hfV : ∀ y ∈ V, f y = i y := fun y hy => if_pos hy
  have hfT : ∀ p, f (T' 0 p) = T.turnKeepCore p := fun p => by
    by_cases hp : ‖p.2‖ ≤ 1
    · exact (if_neg (hi.tube_notMem hd hp)).trans
        (T'.dualDescend_apply T.turnKeepCore_add_two_pi p)
    · obtain ⟨hV, he⟩ := hi.apply_tube hd (not_le.1 hp)
      exact (hfV _ hV).trans (he.trans (T.turnKeepCore_of_ne fun e => hp (by simp [e])).symm)
  have hout : ∀ y ∉ V, ∃ p, ‖p.2‖ ≤ 1 ∧ T' 0 p = y := fun y hy => by
    obtain ⟨p, rfl⟩ := (hi.mem_or_mem_range hd y).resolve_left hy
    exact ⟨p, not_lt.1 fun hp => hy (hi.apply_tube hd hp).1, rfl⟩
  have hclosed : ∀ y ∉ V, f y ∈ T.closedTube := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hout y hy
    obtain ⟨r, hr, hre⟩ := T.exists_turnKeepCore_eq p
    exact hfT p ▸ T.mem_closedTube_iff_one.2 ⟨r, hr.trans_le hp, hre⟩
  have hopen : ∀ y ∈ V, f y ∉ T.closedTube := fun y hy =>
    hi.image_eq.le ⟨y, hy, (hfV y hy).symm⟩
  have hinj : Injective f := fun a b h => by
    by_cases ha : a ∈ V <;> by_cases hb : b ∈ V
    · exact hi.injOn ha hb (by rwa [hfV a ha, hfV b hb] at h)
    · exact absurd (h ▸ hclosed b hb) (hopen a ha)
    · exact absurd (h ▸ hclosed a ha) (hopen b hb)
    · obtain ⟨p, -, rfl⟩ := hout a ha
      obtain ⟨q, -, rfl⟩ := hout b hb
      rw [hfT, hfT] at h
      exact T.apply_eq_apply_of_turnKeepCore_eq T' h
  have hsurj : Surjective f := fun x => by
    by_cases hx : x ∈ T.closedTube
    · obtain ⟨r, -, rfl⟩ := T.mem_closedTube_iff_one.1 hx
      obtain ⟨p, -, hp⟩ := T.exists_turnKeepCore r
      exact ⟨T' 0 p, (hfT p).trans hp⟩
    · obtain ⟨y, hy, rfl⟩ := hi.image_eq.ge hx
      exact ⟨y, hfV y hy⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hfV, hfT⟩

/-- The bijection carries core to core and is smooth with the orientations off the core. -/
theorem spec_equiv (hT : T.PreservesOrientation X.orientation) {e : X'.carrier ≃ X.carrier}
    (hV : ∀ y ∈ V, e y = i y) (he : ∀ p, e (T' 0 p) = T.turnKeepCore p) :
    (∀ y, e y ∈ range (K 0) ↔ y ∈ range (K' 0)) ∧ ∀ y ∉ range (K' 0),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ e y ∧ X'.orientation.PreservesAt X.orientation e y := by
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · rcases hi.mem_or_mem_range hd y with hy | ⟨p, rfl⟩
    · refine iff_of_false (fun hm => ?_) fun ⟨s, hs⟩ => ?_
      · obtain ⟨s, hs⟩ := hm
        exact hi.image_eq.le ⟨y, hy, (hV y hy).symm⟩
          (T.mem_closedTube_iff_one.2 ⟨(s, 0), by simp, (T.core 0 s).trans hs⟩)
      · rw [← hs, ← T'.core 0 s] at hy
        exact hi.tube_notMem hd (p := (s, 0)) (by simp) hy
    · obtain ⟨r, hr, hre⟩ := T.exists_turnKeepCore_eq p
      rw [he, ← hre, T.apply_mem_range_core_iff, T'.apply_mem_range_core_iff, ← norm_eq_zero,
        hr, norm_eq_zero]
  · rcases hi.mem_or_mem_range hd y with hyV | ⟨p, rfl⟩
    · have hev : i =ᶠ[𝓝 y] e :=
        Filter.mem_of_superset (hi.isOpen.mem_nhds hyV) fun z hz => (hV z hz).symm
      exact ⟨(hi.contMDiffOn.contMDiffAt (hi.isOpen.mem_nhds hyV)).congr_of_eventuallyEq hev.symm,
        (hi.preservesAt y hyV).congr_of_eventuallyEq hev⟩
    · have hp : p.2 ≠ 0 := fun h0 => hy (T'.apply_mem_range_core_iff.2 h0)
      have hev : T'.dualDescend T.turnKeepCore =ᶠ[𝓝 (T' 0 p)] e :=
        Filter.mem_of_superset ((T'.isOpenMap 0).isOpen_range.mem_nhds ⟨p, rfl⟩)
          fun z ⟨q, hq⟩ => by
            subst hq
            exact (T'.dualDescend_apply T.turnKeepCore_add_two_pi q).trans (he q).symm
      have hkeep : T.dualTurnMap =ᶠ[𝓝 p] T.turnKeepCore :=
        Filter.mem_of_superset ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp)
          fun q hq => (T.turnKeepCore_of_ne hq).symm
      obtain ⟨hs, ho⟩ := T.contMDiffAt_dualTurnMap_and_preservesAt hT hp
      have h1 := T'.contMDiffAt_dualDescend T.turnKeepCore_add_two_pi
        (hs.congr_of_eventuallyEq hkeep.symm)
      refine ⟨h1.congr_of_eventuallyEq hev.symm, (Manifold.Orientation.PreservesAt.of_comp_right
        (j := T' 0) (hi.preservesOrientation_tube hd hT 0 p) ?_ (h1.mdifferentiableAt (by simp))
        ((T'.contMDiff_self 0).mdifferentiableAt (by simp))).congr_of_eventuallyEq hev⟩
      rw [show T'.dualDescend T.turnKeepCore ∘ T' 0 = T.turnKeepCore from
        funext fun q => T'.dualDescend_apply T.turnKeepCore_add_two_pi q]
      exact ho.congr_of_eventuallyEq hkeep

end IsExteriorMap

namespace DualTube

variable (h : W.IsTwoHandle T c) (hd : W.IsDualTube T c T')
include h hd

/-- The bijection of a two-handle cobordism with the tube of the dual knot. -/
theorem exists_toBase_ofTwoHandle :
    ∃ e : X'.carrier ≃ X.carrier, T'.PreservesOrientation X'.orientation ∧
      (∀ q, e (T' 0 (dualPolarMap q)) = T 0 (dualPolarMap (dualTurn q))) ∧
      (∀ y, e y ∈ range (K 0) ↔ y ∈ range (K' 0)) ∧
      (∀ y ∉ range (K' 0), ContMDiffAt (𝓡 3) (𝓡 3) ∞ e y ∧
        X'.orientation.PreservesAt X.orientation e y) ∧
      e X'.basepoint = X.basepoint ∧
      ∀ y, e y ∉ T.closedTube → W.bordism.outEnd y = c (e y, 1) := by
  obtain ⟨i, V, hi⟩ := exists_isExteriorMap h
  obtain ⟨e, hV, he⟩ := hi.exists_equiv hd
  obtain ⟨hcore, hsm⟩ := hi.spec_equiv hd h.1 hV he
  refine ⟨e, hi.preservesOrientation_tube hd h.1, fun q => ?_, hcore, hsm,
    (hV _ hi.basepoint_mem).trans hi.apply_basepoint, fun y hy => ?_⟩
  · rw [he, T.turnKeepCore_of_ne (Complex.exp_ne_zero _), T.dualTurnMap_dualPolarMap]
  · obtain ⟨y', hy', he'⟩ := hi.image_eq.ge (show e y ∈ T.closedTubeᶜ from hy)
    obtain rfl : y' = y := e.injective ((hV y' hy').trans he')
    rw [hV y' hy']
    exact hi.outEnd_eq y' hy'

/-- **The dual tube of a two-handle cobordism** with the tube of the dual knot. -/
def ofTwoHandle : DualTube X X' T where
  knot := K'
  tube := T'
  preservesOrientation := (exists_toBase_ofTwoHandle h hd).choose_spec.1
  toBase := (exists_toBase_ofTwoHandle h hd).choose
  toBase_dualPolarMap := (exists_toBase_ofTwoHandle h hd).choose_spec.2.1
  toBase_mem_core_iff := (exists_toBase_ofTwoHandle h hd).choose_spec.2.2.1
  contMDiffAt_toBase y hy := ((exists_toBase_ofTwoHandle h hd).choose_spec.2.2.2.1 y hy).1
  preservesAt_toBase y hy := ((exists_toBase_ofTwoHandle h hd).choose_spec.2.2.2.1 y hy).2
  toBase_basepoint := (exists_toBase_ofTwoHandle h hd).choose_spec.2.2.2.2.1

/-- The identification of the dual tube is that of the cobordism off the closed solid torus. -/
theorem outEnd_ofTwoHandle {y : X'.carrier}
    (hy : (ofTwoHandle h hd).toBase y ∉ T.closedTube) :
    W.bordism.outEnd y = c ((ofTwoHandle h hd).toBase y, 1) :=
  (exists_toBase_ofTwoHandle h hd).choose_spec.2.2.2.2.2 y hy

end DualTube

end FloerAnalysis

end
