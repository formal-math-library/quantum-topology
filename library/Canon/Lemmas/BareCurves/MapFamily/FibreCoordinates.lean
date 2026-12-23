/-
Coordinates for the maps that small functions give.
-/
import Canon.Lemmas.BareCurves.MapFamily.Equation
import Canon.Lemmas.Manifold.LeftCancellation

/-!
# Coordinates near a map

Small functions `z` with values in a summand of a trivial bundle give maps `F · (z ·)` near a map of
a surface with boundary.  Near each point, the condition on `z` and the equation `F p z = x` are one
equation in `ℂ ^ n`, with an invertible derivative.  So `z` is determined by `x`, and depends
smoothly on it.

## Main results

* `BareCurves.IsAddition.exists_coordinates`: this equation.
* `BareCurves.IsAddition.eventually_exists_eq`: the points near `F p z` are values of `F`.
* `BareCurves.IsAddition.eventually_eq_of_eq`: the functions are unique.
* `BareCurves.IsAddition.contMDiff_of_contMDiff`: the functions are smooth if the maps are.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff NNReal

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {F : S → (Fin n → ℂ) → X}

section Fibre

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : S → (Fin n → ℂ) → V}
  {q : S × (Fin n → ℂ)}

/-- A family of maps is differentiable along the fibres. -/
theorem mdifferentiableAt_fibre (hF : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E)
    (fun q : S × (Fin n → ℂ) => F q.1 q.2) q) :
    MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F q.1) q.2 :=
  hF.comp q.2 (f := fun z => (q.1, z)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The derivatives along the fibres are continuous. -/
theorem continuousAt_fderiv_fibre
    (hG : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, V) ∞
      (fun q : S × (Fin n → ℂ) => G q.1 q.2) q) :
    ContinuousAt (fun q : S × (Fin n → ℂ) => fderiv ℝ (G q.1) q.2) q := by
  refine (contMDiffAt_clm fun c => ?_).continuousAt (I := (𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) (n := ∞)
    (I' := 𝓘(ℝ, (Fin n → ℂ) →L[ℝ] V))
  refine (contMDiffAt_field_iff.1 (contMDiffAt_fibreDeriv hG c)).2.congr_of_eventuallyEq
    (.of_forall fun q => ?_)
  exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] V => L c) mfderiv_eq_fderiv.symm).trans
    (congrArg (fun L : V →L[ℝ] V => L (fibreDeriv G q.1 q.2 c))
      (TangentBundle.coordChange_model_space _ _ _)).symm

/-- Near a point, a family of functions is close to its linear part. -/
theorem exists_approximatesLinearOn
    (hG : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, V) ∞
      (fun q : S × (Fin n → ℂ) => G q.1 q.2) q) {c : ℝ≥0} (hc : 0 < c) :
    ∃ r > 0, ∀ᶠ p in 𝓝 q.1, ApproximatesLinearOn (G p) (fderiv ℝ (G q.1) q.2) (ball q.2 r) c := by
  have h1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hG.of_le (m := 1) (by simp))
  have h2 := (continuousAt_fderiv_fibre hG).eventually (ball_mem_nhds _ (NNReal.coe_pos.2 hc))
  obtain ⟨P, hP, Q, hQ, h3⟩ :=
    eventually_prod_iff.1 (nhds_prod_eq (x := q.1) (y := q.2) ▸ h1.and h2)
  obtain ⟨r, hr, hrQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  refine ⟨r, hr, hP.mono fun p hp z hz z' hz' => ?_⟩
  refine (convex_ball q.2 r).norm_image_sub_le_of_norm_fderiv_le' (fun z hz => ?_) (fun z hz => ?_)
    hz' hz
  · exact (mdifferentiableAt_fibre
      ((h3 hp (hrQ z hz)).1.mdifferentiableAt (by simp))).differentiableAt
  · exact (mem_ball_iff_norm.1 (h3 hp (hrQ z hz)).2).le

end Fibre

section Coordinates

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {L : Set X} {u : S → X}
  {I : S → E →L[ℝ] E} {R : S → Set E} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}
  {ρ : ℝ}

/-- **Coordinates near a map**: near each point, one equation in `ℂ ^ n` says that `z` is in the
summand and that `F p z` is a given point. -/
theorem IsAddition.exists_coordinates (hF : IsAddition L u a b F ρ)
    (h : IsTangentSummand u I R a b) {q₀ : S × (Fin n → ℂ)} (hq : q₀.2 ∈ ball (0 : Fin n → ℂ) ρ)
    (hq' : a q₀.1 (b q₀.1 q₀.2) = q₀.2) :
    ∃ (Θ : S → (Fin n → ℂ) → Fin n → ℂ) (κ : X → Fin n → ℂ),
      (∀ᶠ q in 𝓝 q₀, ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
        (fun q : S × (Fin n → ℂ) => Θ q.1 q.2) q) ∧
      fderiv ℝ (Θ q₀.1) q₀.2 = .id ℝ (Fin n → ℂ) ∧
      (∀ᶠ x in 𝓝 (F q₀.1 q₀.2), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) ∞ κ x) ∧
      ∀ᶠ x : (S × (Fin n → ℂ)) × X in 𝓝 (q₀, F q₀.1 q₀.2), Θ x.1.1 x.1.2 = κ x.2 ↔
        a x.1.1 (b x.1.1 x.1.2) = x.1.2 ∧ F x.1.1 x.1.2 = x.2 := by
  obtain ⟨p₀, z₀⟩ := q₀
  set c := extChartAt 𝓘(ℝ, E) (F p₀ z₀)
  have hc := isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (F p₀ z₀)
  have hc0 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (F p₀ z₀)
  obtain ⟨B, hB⟩ := isInvertible_of_injective_of_finrank_eq
    ((injective_iff_map_eq_zero ((fibreDeriv F p₀ z₀ : _ →L[ℝ] E).comp (a p₀))).2
      (hF.eq_zero p₀ z₀ hq)) rfl
  have hFc := (hF.contMDiffAt (p := p₀) hq).continuousAt
  have hs {x : X} (hx : x ∈ c.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x => a p₀ (B.symm (c x))) x :=
    ((a p₀).comp (B.symm : E →L[ℝ] E)).contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (by simpa [c] using hx))
  refine ⟨fun p z => a p₀ (B.symm (c (F p z))) + (z - a p (b p z)), fun x => a p₀ (B.symm (c x)),
    ?_, ?_, (hc.eventually_mem hc0).mono fun x hx => hs hx, ?_⟩
  · filter_upwards [hFc.eventually (hc.eventually_mem hc0),
      (isOpen_ball.preimage continuous_snd).mem_nhds (show (p₀, z₀) ∈ _ from hq)] with q hq hq'
    exact ((hs hq).comp q (hF.contMDiffAt hq')).add (contMDiffAt_snd.sub
      (((h.contMDiff_comp.comp contMDiff_fst).clm_apply contMDiff_snd) q))
  · have h1 := mdifferentiableAt_fibre ((hF.contMDiffAt (p := p₀) hq).mdifferentiableAt (by simp))
    have h2 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E))
      (mem_chart_source _ (F p₀ z₀))).hasMFDerivAt.comp z₀ h1.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h2
    have h3 : HasFDerivAt (fun z => c (F p₀ z)) (fibreDeriv F p₀ z₀ : _ →L[ℝ] E) z₀ :=
      h2.hasFDerivAt
    refine ((((a p₀).comp (B.symm : E →L[ℝ] E)).hasFDerivAt.comp z₀ h3).add
      ((hasFDerivAt_id z₀).sub ((a p₀).comp (b p₀)).hasFDerivAt)).fderiv.trans
        (ContinuousLinearMap.ext fun ζ => ?_)
    have h4 : B (b p₀ ζ) = fibreDeriv F p₀ z₀ ζ :=
      (congrArg (fun L : E →L[ℝ] E => L (b p₀ ζ)) hB).trans (hF.fibreDeriv_proj h.apply_apply hq ζ)
    change a p₀ (B.symm (fibreDeriv F p₀ z₀ ζ)) + (ζ - a p₀ (b p₀ ζ)) = ζ
    rw [← h4, B.symm_apply_apply, add_sub_cancel]
  · have h1 : ContinuousAt (fun p => ((a p).comp (b p)).comp (a p₀)) p₀ :=
      (h.contMDiff_comp p₀).continuousAt.clm_comp continuousAt_const
    have h2 : Function.Injective (((a p₀).comp (b p₀)).comp (a p₀)) := fun e e' he => by
      simpa [h.apply_apply] using congrArg (b p₀) he
    filter_upwards [(continuous_fst.fst.tendsto ((p₀, z₀), F p₀ z₀)).eventually (h1.eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds h2)),
      (continuous_fst.tendsto ((p₀, z₀), F p₀ z₀)).eventually
        (hFc.eventually (hc.eventually_mem hc0)),
      (continuous_snd.tendsto ((p₀, z₀), F p₀ z₀)).eventually (hc.eventually_mem hc0)]
      with ⟨⟨p, z⟩, x⟩ hp hz hx
    refine ⟨fun he => ?_, fun ⟨h3, h4⟩ => ?_⟩
    · have h3 : z - a p (b p z) = a p₀ (B.symm (c x - c (F p z))) := by
        rw [map_sub, map_sub, eq_sub_iff_add_eq, add_comm]
        exact he
      have h4 : B.symm (c x - c (F p z)) = 0 := by
        refine (injective_iff_map_eq_zero _).1 hp _ ?_
        change a p (b p (a p₀ _)) = 0
        rw [← h3, map_sub, h.apply_apply, sub_self, map_zero]
      rw [h4, map_zero, sub_eq_zero] at h3
      rw [map_eq_zero_iff _ B.symm.injective, sub_eq_zero] at h4
      exact ⟨h3.symm, c.injOn hz hx h4.symm⟩
    · change a p₀ (B.symm (c (F p z))) + (z - a p (b p z)) = _
      rw [show a p (b p z) = z from h3, show F p z = x from h4, sub_self, add_zero]

variable [IsManifold (𝓡∂ 2) ∞ S] (hF : IsAddition L u a b F ρ) (h : IsTangentSummand u I R a b)
  {q₀ : S × (Fin n → ℂ)} (hq : q₀.2 ∈ ball (0 : Fin n → ℂ) ρ) (hq' : a q₀.1 (b q₀.1 q₀.2) = q₀.2)
include hF h hq hq'

/-- The points near a value of the maps are values of the maps near it. -/
theorem IsAddition.eventually_exists_eq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : S × X in 𝓝 (q₀.1, F q₀.1 q₀.2),
      ∃ z ∈ ball q₀.2 ε, a x.1 (b x.1 z) = z ∧ F x.1 z = x.2 := by
  obtain ⟨Θ, κ, hΘ, hΘ', hκ, hx⟩ := hF.exists_coordinates h hq hq'
  obtain ⟨p₀, z₀⟩ := q₀
  obtain ⟨r, hr, h1⟩ := exists_approximatesLinearOn hΘ.self_of_nhds (c := 2⁻¹) (by norm_num)
  have h0 : Θ p₀ z₀ = κ (F p₀ z₀) := hx.self_of_nhds.2 ⟨hq', rfl⟩
  have h2 := (((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd).tendsto
    ((p₀, F p₀ z₀), z₀)).eventually hx
  rw [nhds_prod_eq] at h2
  obtain ⟨P, hP, Q, hQ, h3⟩ := eventually_prod_iff.1 h2
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hη : 0 < min ε (min r δ) := lt_min hε (lt_min hr hδ)
  have h4 : ContinuousAt (fun x : S × X => dist (κ x.2) (Θ x.1 z₀)) (p₀, F p₀ z₀) :=
    (hκ.self_of_nhds.continuousAt.comp (x := (p₀, F p₀ z₀)) continuousAt_snd).dist
      (hΘ.self_of_nhds.continuousAt.comp (f := fun x : S × X => (x.1, z₀)) (x := (p₀, F p₀ z₀))
        (continuousAt_fst.prodMk continuousAt_const))
  filter_upwards [hP, (continuous_fst.tendsto (p₀, F p₀ z₀)).eventually h1,
    h4.eventually_le_const ((dist_eq_zero.2 h0.symm).trans_lt
      (show 0 < min ε (min r δ) / 4 by positivity))] with x hx h5 h6
  rw [hΘ'] at h5
  obtain ⟨z, hz, hz'⟩ := h5.surjOn_closedBall_of_nonlinearRightInverse
    (⟨id, 1, by simp, by simp⟩ : (ContinuousLinearMap.id ℝ (Fin n → ℂ)).NonlinearRightInverse)
    (half_pos hη).le (closedBall_subset_ball ((half_lt_self hη).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))) (a := κ x.2) (by
        refine mem_closedBall.2 (h6.trans_eq ?_)
        norm_num
        ring)
  have hz2 := closedBall_subset_ball (half_lt_self hη) hz
  exact ⟨z, ball_subset_ball (min_le_left _ _) hz2, (h3 hx (hδQ z (ball_subset_ball
    ((min_le_right _ _).trans (min_le_right _ _)) hz2))).1 hz'⟩

/-- Near a point, different functions with values in the summand give different points. -/
theorem IsAddition.eventually_eq_of_eq :
    ∀ᶠ x : ((Fin n → ℂ) × (Fin n → ℂ)) × S in 𝓝 ((q₀.2, q₀.2), q₀.1),
      a x.2 (b x.2 x.1.1) = x.1.1 → a x.2 (b x.2 x.1.2) = x.1.2 → F x.2 x.1.1 = F x.2 x.1.2 →
        x.1.1 = x.1.2 := by
  obtain ⟨Θ, κ, hΘ, hΘ', -, hx⟩ := hF.exists_coordinates h hq hq'
  obtain ⟨p₀, z₀⟩ := q₀
  obtain ⟨r, hr, h1⟩ := exists_approximatesLinearOn hΘ.self_of_nhds (c := 2⁻¹) (by norm_num)
  have h2 : ContinuousAt (fun x : ((Fin n → ℂ) × (Fin n → ℂ)) × S => F x.2 x.1.2)
      ((z₀, z₀), p₀) := (hF.contMDiffAt (p := p₀) hq).continuousAt.comp
        (f := fun x : ((Fin n → ℂ) × (Fin n → ℂ)) × S => (x.2, x.1.2)) (x := ((z₀, z₀), p₀))
          (continuousAt_snd.prodMk continuous_fst.snd.continuousAt)
  filter_upwards [(continuous_snd.tendsto ((z₀, z₀), p₀)).eventually h1,
    (continuous_fst.fst.tendsto ((z₀, z₀), p₀)).eventually (ball_mem_nhds _ hr),
    (continuous_fst.snd.tendsto ((z₀, z₀), p₀)).eventually (ball_mem_nhds _ hr),
    ((continuousAt_snd.prodMk continuous_fst.fst.continuousAt).prodMk h2).eventually hx,
    ((continuousAt_snd.prodMk continuous_fst.snd.continuousAt).prodMk h2).eventually hx]
    with x h3 h4 h5 h6 h7 hz hz' he
  have h8 := h3 _ h4 _ h5
  rw [h6.2 ⟨hz, he⟩, h7.2 ⟨hz', rfl⟩, hΘ', sub_self, zero_sub, norm_neg] at h8
  have h9 : ‖x.1.1 - x.1.2‖ ≤ 2⁻¹ * ‖x.1.1 - x.1.2‖ := by simpa using h8
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

omit hq hq' in
/-- Continuous functions with values in the summand are smooth when they give smooth maps. -/
theorem IsAddition.contMDiff_of_contMDiff {z : S → Fin n → ℂ} (hz : Continuous z)
    (hzρ : ∀ p, z p ∈ ball (0 : Fin n → ℂ) ρ) (hz' : ∀ p, a p (b p (z p)) = z p)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ fun p => F p (z p)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z := by
  intro p₀
  obtain ⟨Θ, κ, hΘ, hΘ', hκ, hx⟩ :=
    hF.exists_coordinates h (q₀ := (p₀, z p₀)) (hzρ p₀) (hz' p₀)
  have h1 : ∀ᶠ q in 𝓝 (p₀, z p₀), Function.Injective (fderiv ℝ (Θ q.1) q.2) :=
    (continuousAt_fderiv_fibre hΘ.self_of_nhds).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds fun ζ ζ' hζ => by simpa [hΘ'] using hζ)
  obtain ⟨O', hO'1, hO', hO'2⟩ := eventually_nhds_iff.1 (hΘ.and h1)
  have hzc : Continuous fun p => (p, z p) := continuous_id.prodMk hz
  have h2 := ((hzc.tendsto p₀).eventually (hO'.eventually_mem hO'2)).and
    (((hw.continuous.tendsto p₀).eventually hκ).and
      (((hzc.prodMk hw.continuous).tendsto p₀).eventually hx))
  obtain ⟨O, hO1, hO, hO2⟩ := eventually_nhds_iff.1 h2
  have hf {q : S × (Fin n → ℂ)} (hq : q ∈ O') : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ))
      ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) ∞ (fun q : S × (Fin n → ℂ) => (q.1, Θ q.1 q.2)) q :=
    contMDiffAt_fst.prodMk (hO'1 q hq).1
  have h3 := contMDiffOn_of_comp_left (I := 𝓡∂ 2) (I' := (𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ))
    (I'' := (𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) (f := fun q : S × (Fin n → ℂ) => (q.1, Θ q.1 q.2))
    (h := fun p => (p, z p)) hO hO' (fun q hq => (hf hq).contMDiffWithinAt) (fun q hq => ?_)
    hzc.continuousOn (fun p hp => (hO1 p hp).1)
    (ContMDiffOn.congr (f := fun p => (p, κ (F p (z p))))
      (fun p hp => (contMDiffAt_id.prodMk ((hO1 p hp).2.1.comp p (hw p))).contMDiffWithinAt)
      fun p hp => Prod.ext rfl ((hO1 p hp).2.2.2 ⟨hz' p, rfl⟩))
  · exact contMDiffAt_snd.comp p₀ (h3.contMDiffAt (hO.mem_nhds hO2))
  · refine isInvertible_of_injective_of_finrank_eq (E := EuclideanSpace ℝ (Fin 2) × (Fin n → ℂ))
      (E' := EuclideanSpace ℝ (Fin 2) × (Fin n → ℂ))
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_) rfl
    have h4 := (hO'1 q hq).1.mdifferentiableAt (by simp)
    rw [mfderiv_prodMk mdifferentiableAt_fst h4, mfderiv_fst] at hv
    have h5 : v.1 = 0 := congrArg Prod.fst hv
    have h6 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (fun p => Θ p q.2) q.1 v.1 : Fin n → ℂ) = 0 :=
      (congrArg _ h5).trans (map_zero _)
    have h7 := (mfderiv_prod_eq_add_apply h4).symm.trans (congrArg Prod.snd hv)
    refine Prod.ext h5 ((injective_iff_map_eq_zero _).1 (hO'1 q hq).2 _ ?_)
    rw [← mfderiv_eq_fderiv]
    exact ((congrArg₂ (fun x y : Fin n → ℂ => x + y) h6 rfl).trans (zero_add _)).symm.trans h7

end Coordinates

end BareCurves
