/-
Curves near the boundary of a disc are discs.
-/
import Canon.Lemmas.BareCurves.FilledDiscs
import Canon.Lemmas.BareCurves.LocalDisc

/-!
# Curves near discs

A curve that is close to a given one off a hole in a small disc fills this hole with a disc.

## Main result

* `BareCurves.exists_fillsDisc`
-/

open FurtherProofs.OoguriVafa (partialDeriv)
open Complex EuclideanHalfSpace Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X}

/-- A coordinate of a surface on a disc of an axis has an inverse. -/
private theorem exists_inverse_coordinate {S T : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] [Nonempty T] {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {H : Set ℂ} {R : ℝ} {Φ : OpenPartialHomeomorph X Along}
    {κ : ℂ → S} (h : IsAxis E L u H R Φ κ) (hR : 1 ≤ R) {O : Set T} (hO : IsOpen O) {s : T → ℂ}
    (hs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ s O) (hsO : BijOn s O (H ∩ ball 0 1))
    (hsd : ∀ y ∈ O, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) s y))
    (hK : ∀ r < 1, ∃ K ⊆ O, IsCompact K ∧ ∀ y ∈ O, ‖s y‖ < r → y ∈ K) :
    ∃ d : S → T, (∀ p ∈ axisDisc Φ u 1, d p ∈ O ∧ s (d p) = lineCoord Φ u p) ∧
      (∀ y ∈ O, y ∈ d '' axisDisc Φ u 1) ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ d (axisDisc Φ u 1) ∧
      InjOn d (axisDisc Φ u 1) ∧
      (∀ p ∈ axisDisc Φ u 1, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) d p)) ∧
      ∀ V ⊆ axisDisc Φ u 1, IsOpen V → IsOpen (d '' V) := by
  have hD : IsOpen (axisDisc Φ u 1) := isOpen_axisDisc hu.continuous 1
  have hDR {p : S} (hp : p ∈ axisDisc Φ u 1) : p ∈ axisDisc Φ u R := ⟨hp.1, hp.2.trans_le hR⟩
  have hD1 {p : S} (hp : p ∈ axisDisc Φ u 1) : lineCoord Φ u p ∈ H ∩ ball 0 1 :=
    ⟨(h.coord_mem (hDR hp)).1, mem_ball_zero_iff.2 ((h.norm_coord (hDR hp)).trans_lt hp.2)⟩
  have hs1 {y : T} (hy : y ∈ O) : s y ∈ H ∩ ball 0 R ∧ κ (s y) ∈ axisDisc Φ u 1 := by
    obtain ⟨h1, h2⟩ := hsO.mapsTo hy
    have h3 : s y ∈ H ∩ ball 0 R := ⟨h1, ball_subset_ball hR h2⟩
    exact ⟨h3, h.param_mem h3 (mem_ball_zero_iff.1 h2)⟩
  choose! d hd using fun p (hp : p ∈ axisDisc Φ u 1) => hsO.surjOn (hD1 hp)
  have hds {p : S} (hp : p ∈ axisDisc Φ u 1) {y : T} (hy : y ∈ O) (h1 : s y = lineCoord Φ u p) :
      d p = y := hsO.injOn (hd p hp).1 hy ((hd p hp).2.trans h1.symm)
  have hκ {y : T} (hy : y ∈ O) : d (κ (s y)) = y :=
    hds (hs1 hy).2 hy (h.coord_param (hs1 hy).1).symm
  have hdc : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ d (axisDisc Φ u 1) := by
    refine Manifold.contMDiffOn_of_comp_left hD hO hs (fun y hy =>
      Manifold.isInvertible_of_injective_of_finrank_eq (E := EuclideanSpace ℝ (Fin 2)) (E' := ℂ)
        (hsd y hy) (by simp [finrank_real_complex])) (fun p hp => ?_) (fun p hp => (hd p hp).1)
      (ContMDiffOn.congr (fun p hp => (h.contMDiffAt_coord hu hp.1).contMDiffWithinAt)
        fun p hp => (hd p hp).2)
    obtain ⟨r, hr, hr1⟩ := exists_between hp.2
    obtain ⟨K, hKO, hK, hKr⟩ := hK r hr1
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ axisDisc Φ u r :=
      (isOpen_axisDisc hu.continuous r).mem_nhds ⟨hp.1, hr⟩
    refine ContinuousAt.continuousWithinAt (hK.tendsto_nhds_of_unique_mapClusterPt
      (h1.mono fun q hq => ?_) fun y hy h2 => ?_)
    · have hq1 : q ∈ axisDisc Φ u 1 := ⟨hq.1, hq.2.trans hr1⟩
      refine hKr _ (hd q hq1).1 ?_
      rw [(hd q hq1).2, h.norm_coord (hDR hq1)]
      exact hq.2
    · have h3 := h2.continuousAt_comp (hs.continuousOn.continuousAt (hO.mem_nhds (hKO hy)))
      have h4 : Tendsto (s ∘ d) (𝓝 p) (𝓝 (lineCoord Φ u p)) := by
        refine (h.contMDiffAt_coord hu hp.1).continuousAt.tendsto.congr' ?_
        filter_upwards [hD.mem_nhds hp] with q hq using (hd q hq).2.symm
      exact (hds hp (hKO hy) (eq_of_nhds_neBot (ClusterPt.mono h3 h4))).symm
  refine ⟨d, hd, fun y hy => ⟨_, (hs1 hy).2, hκ hy⟩, hdc, fun p hp q hq h1 => ?_, fun p hp => ?_,
    fun V hV hV' => ?_⟩
  · rw [← h.param_coord (hDR hp), ← (hd p hp).2, h1, (hd q hq).2, h.param_coord (hDR hq)]
  · have h1 : s ∘ d =ᶠ[𝓝 p] lineCoord Φ u := by
      filter_upwards [hD.mem_nhds hp] with q hq using (hd q hq).2
    have h2 := mfderiv_comp p ((hs.contMDiffAt (hO.mem_nhds (hd p hp).1)).mdifferentiableAt
      (by simp)) ((hdc.contMDiffAt (hD.mem_nhds hp)).mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq] at h2
    have h3 := h.injective_axisDeriv hu (hDR hp)
    rw [axisDeriv, h2] at h3
    exact Function.Injective.of_comp h3
  · have h1 : ContinuousOn (fun y => κ (s y)) O :=
      h.contMDiffOn_param.continuousOn.comp hs.continuousOn fun y hy => (hs1 hy).1
    convert! h1.isOpen_inter_preimage hO hV' using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(hd p (hV hp)).1, ?_⟩
      rwa [mem_preimage, (hd p (hV hp)).2, h.param_coord (hDR (hV hp))]
    · exact fun hy => ⟨_, hy.2, hκ hy.1⟩

variable {u : BareMap L}

/-- **Discs.**  A curve that is close to `u` near the boundary of a disc is a disc close to `u`. -/
theorem exists_fillsDisc [T2Space X] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {H : Set ℂ} {R : ℝ} {Φ : OpenPartialHomeomorph X Along} {κ : ℂ → u.carrier},
    IsAxis E L u.toFun H R Φ κ → 4 ≤ R → ∀ {J' : EndoField E X} {ε : ℝ}, ε ≤ C⁻¹ →
    IsNearStandard (structureIn Φ J') ε → ∀ {v : BareMap L} {W : Set u.carrier}
      {U : Set (u.carrier × X)} {ψ : u.carrier → v.carrier}, BareMap.IsExactOff W U ψ →
    (∀ p ∈ W, p ∈ axisDisc Φ u.toFun 4 → p ∈ axisDisc Φ u.toFun (1 / 4)) →
    IsAxisTube Φ u.toFun ε U → ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun →
    (∀ y, v.toFun y ∈ Φ.source → ‖Φ (v.toFun y)‖ < 2 → ∀ a,
      curveDeriv (E := E) v.toFun y (turn a) =
        structureAt J' (v.toFun y) (curveDeriv v.toFun y a)) →
    ∃ d, FillsDisc E Φ u.toFun W ψ v.toFun (C * ε) d := by
  obtain ⟨C, hC, hdisc⟩ := exists_disc_of_ring
  refine ⟨max C 1, le_max_right C 1, ?_⟩
  intro H R Φ κ h hR J' ε hε hJ v W U ψ hψ hW hU hv hvJ
  obtain ⟨⟨O₁, hWO, hi, hh⟩, hc1, hc2⟩ := hψ
  obtain ⟨hψs, hψd⟩ := contMDiffOn_of_isHolomorphic hi hh
  have h4 : ball 0 4 ⊆ Φ.target := (ball_subset_ball hR).trans h.ball_subset
  have hR' {p : u.carrier} {r : ℝ} (hr : r ≤ 4) (hp : p ∈ axisDisc Φ u.toFun r) :
      p ∈ axisDisc Φ u.toFun R := ⟨hp.1, hp.2.trans_le (hr.trans hR)⟩
  -- the ring
  let A : Set u.carrier := {p | p ∈ axisDisc Φ u.toFun 1 ∧ 1 / 4 < ‖Φ (u.toFun p)‖}
  have hAW {p : u.carrier} (hp : p ∈ A) : p ∉ W := fun hpW =>
    (hW p hpW ⟨hp.1.1, hp.1.2.trans (by norm_num)⟩).2.not_gt hp.2
  have hclose {p : u.carrier} (hp : p ∉ W) (hp3 : p ∈ axisDisc Φ u.toFun 3) :
      v.toFun (ψ p) ∈ Φ.source ∧ ‖Φ (v.toFun (ψ p)) - Φ (u.toFun p)‖ < ε :=
    (hU _ (hc1 p hp)).1 hp3
  have hz1 {z : ℂ} (hz : z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}) : z ∈ H ∩ ball 0 R :=
    ⟨hz.1, mem_ball_zero_iff.2 (hz.2.2.trans_le (by linarith))⟩
  have hκA {z : ℂ} (hz : z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}) : κ z ∈ A :=
    ⟨h.param_mem (hz1 hz) hz.2.2, hz.2.1.trans_eq (h.norm_param (hz1 hz)).symm⟩
  have hne : Nonempty u.carrier := ⟨κ 0⟩
  obtain ⟨θ, hθ, hθs, hθt⟩ := exists_leftInverse_of_isHolomorphic hi hh
  have hε0 : 0 < ε := by
    have h1 : ((1 / 2 : ℝ) : ℂ) ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1} := by
      refine ⟨?_, by rw [mem_ofPred_eq, norm_real]; norm_num⟩
      rcases h.isHalf with rfl | rfl
      · exact mem_univ _
      · exact (ofReal_im _).ge
    have h2 := hκA h1
    exact (norm_nonneg _).trans_lt (hclose (hAW h2) ⟨h2.1.1, h2.1.2.trans (by norm_num)⟩).2
  have hε1 : ε ≤ 1 := hε.trans (inv_le_one_of_one_le₀ (le_max_right C 1))
  have hVo {V : Set u.carrier} (hV : IsOpen V) (hVO : V ⊆ O₁) : IsOpen (ψ '' V) :=
    isOpen_image_of_isOpenEmbedding hi hV hVO
  have hψW : InjOn ψ O₁ := injOn_iff_injective.2 hi.injective
  -- the points that are sent near the axis
  have hnear {y : v.carrier} (hy : v.toFun y ∈ Φ.source) (hy2 : ‖Φ (v.toFun y)‖ ≤ 2) :
      (∃ p ∉ W, ψ p = y ∧ p ∈ axisDisc Φ u.toFun 3 ∧ ‖Φ (v.toFun y) - Φ (u.toFun p)‖ < ε) ∨
        y ∉ ψ '' Wᶜ ∧ ‖Φ (v.toFun y)‖ < 1 / 4 + ε := by
    by_cases hyW : y ∈ ψ '' Wᶜ
    · obtain ⟨p, hp, rfl⟩ := hyW
      obtain ⟨h1, h2⟩ := (hU _ (hc1 p hp)).2 hy hy2
      have h3 := norm_le_norm_add_norm_sub (Φ (v.toFun (ψ p))) (Φ (u.toFun p))
      exact .inl ⟨p, hp, rfl, ⟨h1.1, by linarith⟩, h2⟩
    · obtain ⟨p, hp, h1⟩ := hc2 y hyW
      obtain ⟨h2, h3⟩ := (hU _ h1).2 hy hy2
      have h4 := norm_le_norm_add_norm_sub' (Φ (v.toFun y)) (Φ (u.toFun p))
      exact .inr ⟨hyW, by linarith [(hW p hp h2).2]⟩
  -- the part of the curve near the point
  let K : Set u.carrier := {p | u.toFun p ∈ Φ.source ∧ 1 ≤ ‖Φ (u.toFun p)‖ ∧ ‖Φ (u.toFun p)‖ ≤ 3}
  let O : Set v.carrier := {y | v.toFun y ∈ Φ.source ∧ ‖Φ (v.toFun y)‖ < 2} \ ψ '' K
  have hΦ {x : X} (hx : x ∈ Φ.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Along) ∞ Φ x :=
    h.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)
  have hKW {p : u.carrier} (hp : p ∈ K) : p ∉ W := fun hpW => by
    linarith [(hW p hpW ⟨hp.1, by linarith [hp.2.2]⟩).2, hp.2.1]
  have hO : IsOpen O := (isOpen_axisDisc v.continuous_toFun 2).sdiff
    ((isClosed_shell h4 u.continuous_toFun 1 (by norm_num)).isCompact.image_of_continuousOn
      (hψs.continuousOn.mono fun p hp => hWO (hKW hp))).isClosed
  have hg : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Along) ∞ (fun y => Φ (v.toFun y)) O := fun y hy =>
    ((hΦ hy.1.1).comp y (hv y)).contMDiffWithinAt
  have hturn : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = turn (EuclideanSpace.single 1 1) := by
    ext j
    fin_cases j <;> simp [turn]
  have hgJ : ∀ y ∈ O, partialDeriv (fun y => Φ (v.toFun y)) 0 y =
      structureIn Φ J' (Φ (v.toFun y)) (partialDeriv (fun y => Φ (v.toFun y)) 1 y) :=
    fun y hy => by
      let D : E →L[ℝ] Along := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ (v.toFun y)
      have h1 (j : Fin 2) : partialDeriv (fun y => Φ (v.toFun y)) j y =
          D (curveDeriv v.toFun y (EuclideanSpace.single j 1)) :=
        DFunLike.congr_fun (mfderiv_comp y ((hΦ hy.1.1).mdifferentiableAt (by simp))
          (hv.mdifferentiable (by simp) y)) _
      rw [h1, h1, hturn, hvJ y hy.1.1 hy.1.2]
      exact (structureIn_mfderiv h.contMDiffOn h.contMDiffOn_symm hy.1.1 _).symm
  have hgn : ∀ y ∈ O, ∃ q ∈ connectedComponent y, q ∈ O → Φ (v.toFun q) ≠ Φ (v.toFun y) :=
    fun y hy => by
      obtain ⟨q, hq, hqy⟩ := v.isBare y
      exact ⟨q, hq, fun hqO h1 => hqy (Φ.injOn hqO.1.1 hy.1.1 h1)⟩
  let t (y : v.carrier) : ℂ := lineCoord Φ u.toFun (θ y)
  have hring {a b : ℝ} (ha : a < 4) :
      IsOpen {p | p ∈ axisDisc Φ u.toFun b ∧ a < ‖Φ (u.toFun p)‖} := by
    convert! (isOpen_axisDisc (Φ := Φ) u.continuous_toFun b).sdiff
      (isClosed_shell h4 u.continuous_toFun 0 ha) using 1
    ext p
    refine and_congr_right fun hp => ⟨fun h1 h2 => h1.not_ge h2.2.2, fun h1 => ?_⟩
    by_contra h2
    exact h1 ⟨hp.1, norm_nonneg _, not_lt.1 h2⟩
  have hQ : IsOpen (ψ '' A) := hVo (hring (by norm_num)) fun p hp => hWO (hAW hp)
  have hQO : ψ '' A ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hclose (hAW hp) ⟨hp.1.1, hp.1.2.trans (by norm_num)⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · have h3 := norm_le_norm_add_norm_sub' (Φ (v.toFun (ψ p))) (Φ (u.toFun p))
      linarith [hp.1.2]
    · rintro ⟨q, hq, hqp⟩
      rw [hψW (hWO (hKW hq)) (hWO (hAW hp)) hqp] at hq
      exact hq.2.1.not_gt hp.1.2
  have htA {p : u.carrier} (hp : p ∈ A) : t (ψ p) = lineCoord Φ u.toFun p :=
    congrArg (lineCoord Φ u.toFun) (hθ p (hWO (hAW hp)))
  have hθA {p : u.carrier} (hp : p ∈ A) : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ θ (ψ p) ∧
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (lineCoord Φ u.toFun) (θ (ψ p)) := by
    refine ⟨hθs.contMDiffAt ((hVo O₁.isOpen subset_rfl).mem_nhds ⟨p, hWO (hAW hp), rfl⟩), ?_⟩
    rw [hθ p (hWO (hAW hp))]
    exact h.contMDiffAt_coord hu hp.1.1
  have ht : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ t (ψ '' A) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((hθA hp).2.comp _ (hθA hp).1).contMDiffWithinAt
  have htI : ∀ y ∈ ψ '' A, partialDeriv t 0 y = I * partialDeriv t 1 y := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 (j : Fin 2) : partialDeriv t j (ψ p) = axisDeriv Φ u.toFun (θ (ψ p))
        (surfaceDeriv θ (ψ p) (EuclideanSpace.single j 1)) :=
      DFunLike.congr_fun (mfderiv_comp (ψ p) ((hθA hp).2.mdifferentiableAt (by simp))
        ((hθA hp).1.mdifferentiableAt (by simp))) _
    rw [h1, h1, hturn, hθt _ ⟨p, hWO (hAW hp), rfl⟩, h.axisDeriv_turn]
    rw [hθ p (hWO (hAW hp))]
    exact hR' (by norm_num) hp.1
  have htQ : BijOn t (ψ '' A) (H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}) := by
    refine ⟨?_, ?_, fun z hz => ⟨ψ (κ z), ⟨κ z, hκA hz, rfl⟩, ?_⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h1 := hR' (by norm_num) hp.1
      rw [htA hp]
      exact ⟨(h.coord_mem h1).1, by rw [mem_ofPred_eq, h.norm_coord h1]; exact ⟨hp.2, hp.1.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      rw [htA hp, htA hq] at hpq
      rw [← h.param_coord (hR' (by norm_num) hp.1), hpq, h.param_coord (hR' (by norm_num) hq.1)]
    · rw [htA (hκA hz), h.coord_param (hz1 hz)]
  have htb : ∀ y ∈ ψ '' A, y ∈ (𝓡∂ 2).boundary v.carrier → t y ∈ frontier H := by
    rintro _ ⟨p, hp, rfl⟩ hb
    have h1 := hR' (by norm_num) hp.1
    rw [htA hp, ← h.mem_boundary_iff _ (h.coord_mem h1), h.param_coord h1]
    exact (hψd _ (hWO (hAW hp))).1.1 hb
  have hcv : IsCurveIn (structureIn Φ J') H {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}
      fun z => Φ (v.toFun (ψ (κ z))) := by
    refine h.isCurveIn hu (f := fun p => v.toFun (ψ p)) ((isOpen_lt continuous_const
      continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) (fun z hz =>
        mem_ball_zero_iff.2 (hz.2.trans_le (by linarith))) (fun z hz => ?_) fun z hz hzb =>
          v.mapsTo_boundary ((hψd _ (hWO (hAW (hκA hz)))).1.2 hzb)
    have h1 := hκA hz
    obtain ⟨⟨h2, h3⟩, -⟩ := hQO ⟨_, h1, rfl⟩
    have h4 := hψs.contMDiffAt (O₁.isOpen.mem_nhds (hWO (hAW h1)))
    have h5 (a) : curveDeriv (E := E) (fun p => v.toFun (ψ p)) (κ z) a =
        curveDeriv v.toFun (ψ (κ z)) (surfaceDeriv ψ (κ z) a) :=
      DFunLike.congr_fun (mfderiv_comp (κ z) (hv.mdifferentiable (by simp) _)
        (h4.mdifferentiableAt (by simp))) a
    refine ⟨(hv _).comp _ h4, h2, h3.trans_le (by linarith), fun a => ?_⟩
    rw [h5, h5, (hψd _ (hWO (hAW h1))).2.2, hvJ _ h2 h3]
  have hgv : ∀ y ∈ ψ '' A, Φ (v.toFun y) = Φ (v.toFun (ψ (κ (t y)))) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [htA hp, h.param_coord (hR' (by norm_num) hp.1)]
  have hvε : ∀ z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1},
      ‖Φ (v.toFun (ψ (κ z))) - (z, 0)‖ ≤ ε := fun z hz => by
    have h1 := hκA hz
    rw [← (h.chart_param (hz1 hz)).2]
    exact (hclose (hAW h1) ⟨h1.1.1, h1.1.2.trans (by norm_num)⟩).2.le
  have hrest : ∀ y ∈ O \ ψ '' A, ‖Φ (v.toFun y)‖ ≤ 1 / 4 + ε := fun y hy => by
    rcases hnear hy.1.1.1 hy.1.1.2.le with ⟨p, hp, rfl, hp3, h1⟩ | ⟨-, h1⟩
    · have h2 : ‖Φ (u.toFun p)‖ < 1 := by
        by_contra h2
        exact hy.1.2 ⟨p, ⟨hp3.1, not_lt.1 h2, hp3.2.le⟩, rfl⟩
      have h3 : ‖Φ (u.toFun p)‖ ≤ 1 / 4 := by
        by_contra h3
        exact hy.2 ⟨p, ⟨⟨hp3.1, h2⟩, not_le.1 h3⟩, rfl⟩
      have h4 := norm_le_norm_add_norm_sub' (Φ (v.toFun (ψ p))) (Φ (u.toFun p))
      linarith
    · exact h1.le
  have hcomp : ∀ r < 1, IsCompact (O \ {y ∈ ψ '' A | r < ‖t y‖}) := fun r hr => by
    let B : Set u.carrier := {p | p ∈ axisDisc Φ u.toFun 4 ∧ max r (1 / 4) < ‖Φ (u.toFun p)‖}
    have hBW {p : u.carrier} (hp : p ∈ B) : p ∉ W := fun hpW =>
      (hW p hpW hp.1).2.not_ge ((le_max_right _ _).trans hp.2.le)
    have hr4 : max r (1 / 4) < 1 := max_lt hr (by norm_num)
    have h1 : O \ {y ∈ ψ '' A | r < ‖t y‖} =
        {y | v.toFun y ∈ Φ.source ∧ 0 ≤ ‖Φ (v.toFun y)‖ ∧ ‖Φ (v.toFun y)‖ ≤ 2} \ ψ '' B := by
      ext y
      constructor
      · rintro ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩
        refine ⟨⟨h2, norm_nonneg _, h3.le⟩, ?_⟩
        rintro ⟨p, hp, rfl⟩
        obtain ⟨h6, h7⟩ := (hU _ (hc1 p (hBW hp))).2 h2 h3.le
        have h8 := norm_le_norm_add_norm_sub (Φ (v.toFun (ψ p))) (Φ (u.toFun p))
        by_cases h9 : ‖Φ (u.toFun p)‖ < 1
        · have h10 : p ∈ A := ⟨⟨h6.1, h9⟩, (le_max_right _ _).trans_lt hp.2⟩
          refine h5 ⟨⟨p, h10, rfl⟩, ?_⟩
          rw [htA h10, h.norm_coord (hR' (by norm_num) h10.1)]
          exact (le_max_left _ _).trans_lt hp.2
        · exact h4 ⟨p, ⟨h6.1, not_lt.1 h9, by linarith⟩, rfl⟩
      · rintro ⟨⟨h2, -, h3⟩, h4⟩
        rcases hnear h2 h3 with ⟨p, hp, rfl, hp3, h5⟩ | ⟨h5, h6⟩
        · have h6 : ‖Φ (u.toFun p)‖ ≤ max r (1 / 4) := by
            by_contra h6
            exact h4 ⟨p, ⟨⟨hp3.1, hp3.2.trans (by norm_num)⟩, not_le.1 h6⟩, rfl⟩
          have h7 := norm_le_norm_add_norm_sub' (Φ (v.toFun (ψ p))) (Φ (u.toFun p))
          refine ⟨⟨⟨h2, by linarith⟩, ?_⟩, ?_⟩
          · rintro ⟨q, hq, hqp⟩
            rw [hψW (hWO (hKW hq)) (hWO hp) hqp] at hq
            linarith [hq.2.1]
          · rintro ⟨⟨q, hq, hqp⟩, h8⟩
            rw [hψW (hWO (hAW hq)) (hWO hp) hqp] at hq
            rw [htA hq, h.norm_coord (hR' (by norm_num) hq.1)] at h8
            exact (max_lt h8 hq.2).not_ge h6
        · refine ⟨⟨⟨h2, by linarith⟩, ?_⟩, ?_⟩
          · rintro ⟨p, hp, rfl⟩
            exact h5 ⟨p, hKW hp, rfl⟩
          · rintro ⟨⟨p, hp, rfl⟩, -⟩
            exact h5 ⟨p, hAW hp, rfl⟩
    rw [h1]
    exact ((isClosed_shell h4 v.continuous_toFun 0 (by norm_num)).sdiff
      (hVo (hring (hr4.trans (by norm_num))) fun p hp => hWO (hBW hp))).isCompact
  obtain ⟨s, G, hs, hsO, hst, hsd, hG, hgG, hGε, hGd⟩ := hdisc h.isHalf (hε.trans (inv_anti₀ hC
    (le_max_left C 1))) hJ hO hg hgJ (fun y hy hyb => (h.mem_iff _ hy.1.1
      (hy.1.2.trans_le (by linarith))).1 (v.mapsTo_boundary hyb)) hgn hQ hQO ht htI htQ htb hcv hgv
        hvε hrest hcomp
  -- the inverse of the coordinate
  have hz {p : u.carrier} (hp : p ∈ axisDisc Φ u.toFun 1) : lineCoord Φ u.toFun p ∈ H ∩ ball 0 1 :=
    ⟨(h.coord_mem (hR' (by norm_num) hp)).1, mem_ball_zero_iff.2 ((h.norm_coord
      (hR' (by norm_num) hp)).trans_lt hp.2)⟩
  have : Nonempty v.carrier := ⟨ψ (κ 0)⟩
  obtain ⟨d, hd, hdO, hdc, hdi, hdd, hdo⟩ := exists_inverse_coordinate hu h (by linarith) hO hs hsO
    (fun y hy => (hsd y hy).1) fun r hr => ⟨O \ {y ∈ ψ '' A | max r (1 / 2) < ‖t y‖}, sdiff_subset,
      hcomp _ (max_lt hr (by norm_num)), fun y hy h1 => ⟨hy, fun h2 => by
        rw [hst y h2.1 ((le_max_right _ _).trans_lt h2.2)] at h1
        exact h1.not_ge ((le_max_left _ _).trans h2.2.le)⟩⟩
  refine ⟨d, hdc, hdi, hdd, hdo, fun p hp hp2 => ?_, fun p hpW hp => ?_,
    fun y hy hy2 hyW => hdO y ⟨⟨hy, hy2⟩, fun ⟨p, hp, hpy⟩ => (hyW p (hKW hp) hpy).2.not_ge hp.2.1⟩,
    fun p hp => (hd p hp).1.1, fun p hp => ?_⟩
  · have h1 : p ∈ A := ⟨hp, by linarith⟩
    refine hsO.injOn (hd p hp).1 (hQO ⟨p, h1, rfl⟩) ((hd p hp).2.trans ?_)
    rw [hst _ ⟨p, h1, rfl⟩ (by rwa [htA h1, h.norm_coord (hR' (by norm_num) hp)]), htA h1]
  · rintro ⟨q, hq, hqp⟩
    have h1 := (hd q hq).1
    rw [hqp] at h1
    obtain ⟨h2, h3⟩ := (hU _ (hc1 p hpW)).2 h1.1.1 h1.1.2.le
    have h4 := norm_le_norm_add_norm_sub (Φ (v.toFun (ψ p))) (Φ (u.toFun p))
    have h5 := h1.1.2
    exact h1.2 ⟨p, ⟨h2.1, not_lt.1 fun h6 => hp ⟨h2.1, h6⟩, by linarith⟩, rfl⟩
  · have hp1 : p ∈ axisDisc Φ u.toFun 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
    have h1 := hz hp1
    refine ⟨(hv.mdifferentiable (by simp) _).comp p ((hdc.contMDiffAt ((isOpen_axisDisc
      u.continuous_toFun 1).mem_nhds hp1)).mdifferentiableAt (by simp)), (hd p hp1).1.1.1, ?_,
        fun a => ?_⟩
    · rw [hgG _ (hd p hp1).1, (hd p hp1).2, h.chart_eq (hR' (by norm_num) hp1)]
      exact (hGε _ h1).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hε0.le)
    have h2 : HasFDerivWithinAt G (fderivWithin ℝ G H (lineCoord Φ u.toFun p)) H
        (lineCoord Φ u.toFun p) :=
      (((hG _ h1).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin H (isOpen_ball.mem_nhds h1.2))).hasFDerivWithinAt
    have h3 : (fun q => Φ (v.toFun (d q))) =ᶠ[𝓝 p] fun q => G (lineCoord Φ u.toFun q) := by
      filter_upwards [(isOpen_axisDisc u.continuous_toFun 1).mem_nhds hp1] with q hq
      rw [hgG _ (hd q hq).1, (hd q hq).2]
    have h4 := DFunLike.congr_fun ((h.hasMFDerivAt_comp hu (hR' (by norm_num) hp1)
      h2).congr_of_eventuallyEq h3).mfderiv a
    have h5 := ContinuousLinearMap.le_of_opNorm_le _ (hGd _ ⟨h1.1, mem_ball_zero_iff.2
      ((h.norm_coord (hR' (by norm_num) hp1)).trans_lt hp.2)⟩)
      (axisDeriv Φ u.toFun p a)
    refine (congrArg (fun x : Along => ‖x - (axisDeriv Φ u.toFun p a, 0)‖) h4).trans_le
      (h5.trans ?_)
    gcongr
    exact le_max_left C 1

end BareCurves
