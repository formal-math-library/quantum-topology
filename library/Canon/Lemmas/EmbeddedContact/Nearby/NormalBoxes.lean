/-
The normal discs of a holomorphic curve in finitely many charts.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndJets
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends
import Canon.Lemmas.FloerApplications.Taubes.Surface.LocalSolution

/-!
# Normal discs in finitely many charts

Finitely many coordinates of a punctured holomorphic curve and charts of the manifold suffice to
describe the curve and its normal discs with uniform bounds.

## Main results

* `EmbeddedContact.exists_isBoundedMap_end`: the curve and its frame near a puncture.
* `EmbeddedContact.exists_isNormalBox_end`: the discs near a puncture.
* `EmbeddedContact.exists_isNormalBox_chart`: the discs near a point of the surface.
* `EmbeddedContact.exists_isNormalBox`: all discs.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Manifold3 Metric Set
open GaugeAnalysis (curveDeriv_mul_I)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M}

/-- **The curve and its frame near a puncture**, in a coordinate of the surface and a chart. -/
theorem exists_isBoundedMap_end [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hY : IsSurfaceField v σ l Y) {ψ : (x : M) → TangentSpace (𝓡 3) x} (hψ : IsEndFrame α J v σ ψ)
    {p : v.Domain} (hp : p ∈ v.punctures) {k : ℤ} (he : ∀ᶠ z in 𝓝[≠] p, e z = complexLine α J
      (v.map z).2 (normalPart α J v z (0, ψ (v.map z).2)) (endTurn v p (σ p) k z)) (t : ℝ) :
    ∃ (x₀ : M) (S ρ : ℝ) (b : ℂ → ℂ), 0 < ρ ∧
      let κ := endMap v p (σ p)
      let Ω := {ζ : ℂ | S < σ p * ζ.re ∧ |ζ.im - t| < ρ}
      IsCoordinate v Y κ b Ω ∧ IsBoundedMap Ω {0}ᶜ b ∧
        (∀ ζ ∈ Ω, (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source) ∧
        IsBoundedMap Ω (extChartAt (𝓡 3) x₀).target
          (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ∧
        IsBoundedMap Ω {L | L.IsInvertible} fun ζ =>
          ((fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod
            (fderiv ℝ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ζ)).coprod
              (frameInChart x₀ α J e (κ ζ)) := by
  obtain ⟨C, m, hend, hψC⟩ := hψ.exists_isEnd p hp
  obtain ⟨-, hT2, -, hman, hvs, hvJ, -, -⟩ := hv
  obtain ⟨Ψ, w, τ, t₀, c, s₀, δ, hτ, hδ, hΨ, hΨC, hw, hvw⟩ :=
    exists_endCylinder hα hn hJ hvs hvJ hend
  set s : ℝ := ((σ p : ℤ) : ℝ) with hs
  have hs2 : s * s = 1 := by
    rw [hs, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hs1 : |s| = 1 := by rcases Int.units_eq_one_or (σ p) with h | h <;> simp [hs, h]
  -- the curve in the coordinate of the end
  have hvζ (ζ : ℂ) (hζ : s₀ < s * ζ.re) : v.map (endMap v p (σ p) ζ) =
      (s * (τ * (s * ζ.re + c + (w (s * ζ.re, s * ζ.im - t₀)).1)),
        Ψ ((s * ζ.im - t₀, 0) + (w (s * ζ.re, s * ζ.im - t₀)).2)) := by
    rw [← hvw (s * ζ.re, s * ζ.im - t₀) hζ, sub_add_cancel]
    congr 1
    rcases Int.units_eq_one_or (σ p) with h | h
    · simp [endMap, hs, h]
    · rw [endMap, h, Parametrisation.endPoint_neg]
      simp [hs, h]
  -- the parameters near the orbit
  set x₀ := Ψ (s * t - t₀, 0) with hx₀
  have hO := isOpen_jetDomain (x₀ := x₀) (s := s) (t₀ := t₀) hΨ.continuous
  have hO₁ := (contDiffOn_jetVector (x₀ := x₀) (τ := τ) (s := s) (t₀ := t₀)
    hΨ).continuousOn.isOpen_inter_preimage hO
      (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set (ℝ × Space)))
  have hF := contDiffOn_jetFrame (x₀ := x₀) (τ := τ) (s := s) (t₀ := t₀) (k := k) hα hJ hΨ
    hψ.contMDiff
  have hO₂ := hF.continuousOn.isOpen_inter_preimage hO₁ isOpen_isInvertible
  have h0 : ((t, 0, 0) : EndJet) ∈ jetDomain x₀ Ψ s t₀ ∩ jetVector x₀ Ψ τ s t₀ ⁻¹' {0}ᶜ ∩
      jetFrame α J x₀ ψ Ψ τ s t₀ k ⁻¹' {L | L.IsInvertible} := by
    have h1 : ψ x₀ ≠ 0 := fun h => zero_ne_one
      ((ContinuousAlternatingMap.map_coord_zero _ 0 h).symm.trans (hψC x₀ (hΨC _)))
    refine ⟨⟨?_, ?_⟩, isInvertible_jetFrame hα hJ hτ.ne' rfl (hψ.contact_apply x₀) h1⟩
    · change Ψ (jetPoint s t₀ (t, 0, 0)) ∈ (extChartAt (𝓡 3) x₀).source
      rw [show jetPoint s t₀ (t, 0, 0) = (s * t - t₀, 0) by simp [jetPoint]]
      exact mem_extChartAt_source x₀
    · intro h
      have h2 := congrArg Prod.fst h
      simp [jetVector, hτ.ne'] at h2
  obtain ⟨ε, hε, hεO⟩ := isOpen_iff.1 hO₂ _ h0
  -- the coordinates
  obtain ⟨R, hR, hRe⟩ := exists_isCoordinate_end hY hp he
  obtain ⟨R', hR'⟩ := exists_endMap (σ p) (eventually_true (𝓝[≠] p))
  obtain ⟨S₁, hS₁⟩ := hw.exists_isBoundedMap hδ hε (s * t - t₀) (ε / 2)
  obtain ⟨S₂, hS₂⟩ := hw.fderiv.exists_isBoundedMap hδ hε (s * t - t₀) (ε / 2)
  set S := max (max s₀ (max R R')) (max S₁ S₂) with hS
  have hS0 : s₀ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hSR : max R R' ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hb₁ := hS₁ S ((le_max_left _ _).trans (le_max_right _ _))
  have hb₂ := hS₂ S ((le_max_right _ _).trans (le_max_right _ _))
  set Ω := {ζ : ℂ | S < σ p * ζ.re ∧ |ζ.im - t| < ε / 2} with hΩ'
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const (continuous_const.mul continuous_re)).inter
    (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)
  have hκ := hR.mono hΩ fun ζ hζ => ((le_max_left _ _).trans hSR).trans_lt hζ.1
  set κ := endMap v p (σ p)
  -- the bounded quantities
  set Θ := {z : ℝ × ℝ | S < z.1 ∧ |z.2 - (s * t - t₀)| < ε / 2}
  have hΘ : IsOpen Θ := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  let a : ℂ →L[ℝ] ℝ × ℝ := (s • reCLM).prod (s • imCLM)
  have hz (ζ : ℂ) : (0, -t₀) + a ζ = (s * ζ.re, s * ζ.im - t₀) := by simp [a, neg_add_eq_sub]
  have haΘ (ζ : ℂ) (hζ : ζ ∈ Ω) : (0, -t₀) + a ζ ∈ Θ := by
    refine hz ζ ▸ ⟨hζ.1, ?_⟩
    rw [show s * ζ.im - t₀ - (s * t - t₀) = s * (ζ.im - t) by ring, abs_mul, hs1, one_mul]
    exact hζ.2
  have hi : IsBoundedMap Ω (ball t ε) Complex.im := by
    have h1 : IsBoundedMap (ball t (ε / 2)) (ball t ε) id :=
      .of_isCompact contDiffOn_id isOpen_univ (isCompact_closedBall t (ε / 2)) (subset_univ _)
        isOpen_ball ball_subset_closedBall (closedBall_subset_ball (half_lt_self hε))
    simpa using h1.comp_affine isOpen_ball hΩ imCLM 0 fun ζ hζ => by
      simpa [Real.dist_eq] using hζ.2
  set q : ℂ → EndJet := fun ζ => (ζ.im, w ((0, -t₀) + a ζ), fderiv ℝ w ((0, -t₀) + a ζ))
  have hq : IsBoundedMap Ω (ball ((t, 0, 0) : EndJet) ε) q := by
    rw [← ball_prod_same, ← ball_prod_same]
    exact hi.prodMk ((hb₁.comp_affine hΘ hΩ a _ haΘ).prodMk (hb₂.comp_affine hΘ hΩ a _ haΘ) hΩ) hΩ
  have hqv (ζ : ℂ) (hζ : ζ ∈ Ω) : v.map (κ ζ) =
      (s * (τ * (s * ζ.re + c + (w ((0, -t₀) + a ζ)).1)), Ψ (jetPoint s t₀ (q ζ))) := by
    rw [hvζ ζ (hS0.trans_lt hζ.1), ← hz]
    rfl
  have hqO (ζ : ℂ) (hζ : ζ ∈ Ω) := hεO (hq.mapsTo hζ)
  have hx (ζ : ℂ) (hζ : ζ ∈ Ω) : (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source := by
    rw [hqv ζ hζ]
    exact (hqO ζ hζ).1.1
  have hV : IsBoundedMap Ω (extChartAt (𝓡 3) x₀).target
      fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2 := by
    refine (hq.comp hΩ (g := fun q => extChartAt (𝓡 3) x₀ (Ψ (jetPoint s t₀ q)))
      ((contDiffOn_chart_comp hΨ).comp (g := fun p => extChartAt (𝓡 3) x₀ (Ψ p))
        (ContDiff.contDiffOn (by unfold jetPoint; fun_prop)) fun q hq => (hεO hq).1.1) isOpen_ball
          fun q hq => (extChartAt (𝓡 3) x₀).map_source (hεO hq).1.1).congr fun ζ hζ => ?_
    rw [hqv ζ hζ]
  have hb : IsBoundedMap Ω {0}ᶜ fun ζ => exp (2 * Real.pi * l p * ζ.im * I) :=
    hi.comp hΩ (g := fun x : ℝ => exp (2 * Real.pi * l p * x * I))
      (ContDiff.contDiffOn (((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp))
        isOpen_ball fun x _ => exp_ne_zero _
  have hA : IsBoundedMap Ω {L | L.IsInvertible} fun ζ =>
      ((fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod
        (fderiv ℝ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ζ)).coprod
          (frameInChart x₀ α J e (κ ζ)) := by
    refine (hq.comp hΩ (hF.mono fun q hq => (hεO hq).1) isOpen_ball
      fun q hq => (hεO hq).2).congr fun ζ hζ => ?_
    have hvζ' := hvJ _ (hκ.mem_interior hζ)
    have hD := prod_fderiv_curve hα hJ hκ hζ hvs hvζ' (hx ζ hζ)
    set d := conj (exp (2 * Real.pi * l p * ζ.im * I)) * Y (κ ζ)
    -- the derivative in the direction of the height
    have h1 : lineChange (v.map (κ ζ)).2 x₀ (v.map (κ ζ)).2 (curveDeriv v (κ ζ) d) =
        jetVector x₀ Ψ τ s t₀ (q ζ) := by
      have h2 := DFunLike.congr_fun hD 1
      have h3 : HasFDerivAt (fun ζ => w ((0, -t₀) + a ζ))
          ((fderiv ℝ w ((0, -t₀) + a ζ)).comp a) ζ :=
        ((hb₁.contDiffOn.contDiffAt (hΘ.mem_nhds (haΘ ζ hζ))).differentiableAt
          (by simp)).hasFDerivAt.comp ζ (a.hasFDerivAt.const_add _)
      have h4 := ((((reCLM.hasFDerivAt (x := ζ)).const_mul s).add_const c).add h3.fst).const_mul τ
      have h5 := (h4.const_mul s).congr_of_eventuallyEq (f₁ := fun ζ => (v.map (κ ζ)).1)
        (by filter_upwards [hΩ.mem_nhds hζ] with ζ hζ; rw [hqv ζ hζ]; rfl)
      have h6 : HasFDerivAt (fun ζ => jetPoint s t₀ (q ζ)) ((s • imCLM).prod 0 +
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp ((fderiv ℝ w ((0, -t₀) + a ζ)).comp a)) ζ :=
        ((((imCLM.hasFDerivAt (x := ζ)).const_mul s).sub_const t₀).prodMk
          (hasFDerivAt_const 0 ζ)).add h3.snd
      have h7 := ((((contDiffOn_chart_comp (x₀ := x₀) hΨ).contDiffAt
        (((isOpen_extChartAt_source x₀).preimage hΨ.continuous).mem_nhds
          (hqO ζ hζ).1.1)).differentiableAt (by simp)).hasFDerivAt.comp ζ h6).congr_of_eventuallyEq
            (f₁ := fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2)
            (by filter_upwards [hΩ.mem_nhds hζ] with ζ hζ; rw [hqv ζ hζ]; rfl)
      rw [h5.fderiv, h7.fderiv] at h2
      have h8 : complexLine α J (v.map (κ ζ)).2 (curveDeriv v (κ ζ) d) 1 =
          curveDeriv v (κ ζ) d := by
        rw [complexLine_apply]
        simp
      have h9 : a 1 = (s, 0) := by simp [a]
      refine (congrArg _ h8.symm).trans (h2.symm.trans (Prod.ext ?_ ?_))
      · change s * (τ * (s * 1 + (fderiv ℝ w ((0, -t₀) + a ζ) (a 1)).1)) =
          τ + s * τ * (fderiv ℝ w ((0, -t₀) + a ζ) (s, 0)).1
        rw [h9]
        linear_combination τ * hs2
      · change fderiv ℝ (fun p => extChartAt (𝓡 3) x₀ (Ψ p)) (jetPoint s t₀ (q ζ))
          ((s * 0, 0) + (fderiv ℝ w ((0, -t₀) + a ζ) (a 1)).2) = _
        rw [h9, mul_zero]
        exact congrArg _ (zero_add _)
    have h2 : curveDeriv v (κ ζ) d ≠ 0 := fun h => (hqO ζ hζ).1.2 (by
      rw [← h1, h, map_zero]
      rfl)
    rw [hD, ← chartLine_lineChange (hx ζ hζ), frameInChart_eq hα hJ hvζ' (hx ζ hζ) h2
      (hRe ζ (((le_max_left _ _).trans hSR).trans_lt hζ.1)), h1, lineChange_field (hx ζ hζ),
      endTurn_endMap k (hR' ζ (((le_max_right _ _).trans hSR).trans_lt hζ.1)).1, hqv ζ hζ]
    rfl
  exact ⟨x₀, S, ε / 2, _, half_pos hε, hκ, hb, hx, hV, hA⟩

/-- **Normal discs near a puncture.** -/
theorem exists_isNormalBox_end [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) {p : v.Domain} (hp : p ∈ v.punctures) (t : ℝ) :
    ∃ (r : ℝ) (x₀ : M) (S ρ : ℝ), 0 < r ∧ 0 < ρ ∧
      IsNormalBox α J E v e Y r x₀ (endMap v p (σ p)) {ζ | S < σ p * ζ.re ∧ |ζ.im - t| < ρ} := by
  obtain ⟨ψ, k, hψ, hframe⟩ := hv.exists_isLineFrame
  obtain ⟨x₀, S, ρ, b, hρ, hκ, hb, hx, hV, hA⟩ := exists_isBoundedMap_end hα hn hJ hv.isCurve
    hv.isSurfaceField hψ hp (hframe.eventually_eq p hp) t
  obtain ⟨r, hr, h⟩ := exists_isNormalBox_of_isBoundedMap hE hκ hb hx (hκ.contDiffOn_comp
    (contMDiff_fst.comp_contMDiffOn hv.isCurve.2.2.2.2.1)) hV hA
  exact ⟨r, x₀, S, ρ, hr, hρ, h⟩

/-- Smooth sections along a curve are smooth in charts. -/
theorem contDiffOn_lineChange {η : v.Domain → ℝ × Space} {U : Set v.Domain}
    (hη : IsSmoothAlong v η U) {κ : ℂ → v.Domain} {Ω : Set ℂ}
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ Ω) (hm : MapsTo κ Ω U)
    (hx : ∀ ζ ∈ Ω, (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    ContDiffOn ℝ ∞ (fun ζ => lineChange (v.map (κ ζ)).2 x₀ (v.map (κ ζ)).2 (η (κ ζ))) Ω := by
  have h1 := hη.2.comp hκ hm
  rw [(trivializationAt Space (TangentSpace (𝓡 3)) x₀).contMDiffOn_iff fun ζ hζ => by
    have h2 := hx ζ hζ
    rw [extChartAt_source] at h2
    simpa using h2] at h1
  exact (hη.1.comp hκ hm).contDiffOn.prodMk h1.2.contDiffOn

/-- **Normal discs near a point of the surface.** -/
theorem exists_isNormalBox_chart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hE : IsLocalAddition E) (hv : IsFramedCurve α J v σ l e Y T A) {z₀ : v.Domain}
    (hz₀ : z₀ ∈ v.interior) : ∃ (r : ℝ) (Ω : Set ℂ), 0 < r ∧
      IsNormalBox α J E v e Y r (v.map z₀).2 (chartAt ℂ z₀).symm Ω ∧
        (chartAt ℂ z₀).symm '' Ω ∈ 𝓝 z₀ := by
  obtain ⟨ψ, k, -, hframe⟩ := hv.exists_isLineFrame
  obtain ⟨-, hT2, -, hman, hvs, hvJ, -, -⟩ := hv.isCurve
  set κ := (chartAt ℂ z₀).symm
  set w₀ := chartAt ℂ z₀ z₀
  set x₀ := (v.map z₀).2
  have hκ₀ : κ w₀ = z₀ := (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)
  have h1 := isCoordinate_chart hv.isSurfaceField z₀
  set b := fun w => (conj (fieldInChart v Y z₀ w))⁻¹
  set Ω₁ := (chartAt ℂ z₀).target ∩ κ ⁻¹' v.interior
  have hvκ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun w => v.map (κ w)) Ω₁ :=
    hvs.comp h1.contMDiffOn fun w hw => hw.2
  have hvκ₂ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w => (v.map (κ w)).2) Ω₁ :=
    contMDiff_snd.comp_contMDiffOn hvκ
  have hΩ₂ := hvκ₂.continuousOn.isOpen_inter_preimage h1.isOpen
    (isOpen_extChartAt_source (I := 𝓡 3) x₀)
  set Ω₂ := Ω₁ ∩ (fun w => (v.map (κ w)).2) ⁻¹' (extChartAt (𝓡 3) x₀).source
  have h2 := h1.mono hΩ₂ inter_subset_left
  have hx (ζ : ℂ) (hζ : ζ ∈ Ω₂) : (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source := hζ.2
  have hh : ContDiffOn ℝ ∞ (fun ζ => (v.map (κ ζ)).1) Ω₂ :=
    ((contMDiff_fst.comp_contMDiffOn hvκ).mono inter_subset_left).contDiffOn
  have hV : ContDiffOn ℝ ∞ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) Ω₂ :=
    ((contMDiffOn_extChartAt (I := 𝓡 3) (x := x₀)).comp (hvκ₂.mono inter_subset_left)
      fun ζ hζ => by
        have h3 := hx ζ hζ
        rwa [extChartAt_source] at h3).contDiffOn
  have hW : ContDiffOn ℝ ∞ (fun ζ => frameInChart x₀ α J e (κ ζ)) Ω₂ :=
    ((contDiffOn_chartLine (x₀ := x₀) hα hJ).comp (hV.prodMk (contDiffOn_lineChange
      hframe.isSmoothAlong h2.contMDiffOn (fun ζ hζ => h2.mem_interior hζ) hx)) fun ζ hζ =>
        ⟨(extChartAt (𝓡 3) x₀).map_source (hx ζ hζ), mem_univ _⟩).congr fun ζ hζ =>
          (chartLine_lineChange (hx ζ hζ) _).symm
  set D := fun ζ => ((fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod
    (fderiv ℝ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ζ)).coprod
      (frameInChart x₀ α J e (κ ζ))
  have hD : ContDiffOn ℝ ∞ D Ω₂ := by
    have h3 := (contDiffOn_const (c := ContinuousLinearMap.inl ℝ ℝ Space)).clm_comp
      (hh.fderiv_of_isOpen hΩ₂ (m := ∞) le_rfl)
    have h4 := (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Space)).clm_comp
      (hV.fderiv_of_isOpen hΩ₂ (m := ∞) le_rfl)
    refine (((h3.add h4).clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℂ ℂ))).add
      (hW.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℂ ℂ)))).congr fun ζ _ => ?_
    refine ContinuousLinearMap.ext fun x => ?_
    simp [D]
  have hw₀ : w₀ ∈ Ω₂ := by
    refine ⟨⟨mem_chart_target ℂ z₀, ?_⟩, ?_⟩
    · rwa [mem_preimage, hκ₀]
    · rw [mem_preimage, hκ₀]
      exact mem_extChartAt_source x₀
  have h3 : (D w₀).IsInvertible := by
    have hz := h2.mem_interior hw₀
    have h4 := hv.injective_curveDeriv _ hz
    have h5 : curveDeriv v (κ w₀) 1 ≠ 0 := fun h => one_ne_zero (h4 (h.trans (map_zero _).symm))
    have h6 : curveDeriv v (κ w₀) (conj (b w₀) * Y (κ w₀)) ≠ 0 := fun h =>
      mul_ne_zero ((map_ne_zero conj).2 (h2.ne_zero hw₀)) (hv.isSurfaceField.ne_zero _ hz)
        (h4 (h.trans (map_zero _).symm))
    have h7 := (normalPart_eq_self_iff hα hJ (hvJ _ hz) h5).1 (hframe.apply_eq _ hz)
    have h8 := isInvertible_coprod_chartLine hα hJ (hx w₀ hw₀) h6 (hframe.ne_zero _ hz) (h7 _)
      (curveDeriv_mul_I hα hJ (hvJ _ hz) _ ▸ h7 _) one_ne_zero
    rw [one_smul, ContinuousLinearMap.comp_id, chartLine_lineChange (hx w₀ hw₀),
      chartLine_lineChange (hx w₀ hw₀), ← prod_fderiv_curve hα hJ h2 hw₀ hvs (hvJ _ hz)
      (hx w₀ hw₀)] at h8
    exact h8
  have hΩ₃ := hD.continuousOn.isOpen_inter_preimage hΩ₂ isOpen_isInvertible
  obtain ⟨δ, hδ, hδΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ₃.mem_nhds ⟨hw₀, h3⟩)
  have hs := hδΩ.trans inter_subset_left
  have hs' := ball_subset_closedBall.trans hs
  have hB {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {O : Set F}
      (hf : ContDiffOn ℝ ∞ f Ω₂) (hO : MapsTo f (closedBall w₀ δ) O) :
      IsBoundedMap (ball w₀ δ) O f :=
    .of_isCompact hf hΩ₂ (isCompact_closedBall w₀ δ) hs isOpen_ball ball_subset_closedBall hO
  obtain ⟨r, hr, h⟩ := exists_isNormalBox_of_isBoundedMap hE (h2.mono isOpen_ball hs')
    (hB h2.contDiffOn fun ζ hζ => h2.ne_zero (hs hζ)) (fun ζ hζ => hx ζ (hs' hζ)) (hh.mono hs')
    (hB hV fun ζ hζ => (extChartAt (𝓡 3) x₀).map_source (hx ζ (hs hζ)))
    (hB hD fun ζ hζ => (hδΩ hζ).2)
  refine ⟨r, ball w₀ δ, hr, h, ?_⟩
  have h4 := κ.image_mem_nhds (mem_chart_target ℂ z₀) (ball_mem_nhds w₀ hδ)
  rwa [hκ₀] at h4

/-- **Normal discs in finitely many charts**, with uniform bounds. -/
theorem exists_isNormalBox [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) : ∃ (r : ℝ) (n : ℕ) (x₀ : Fin n → M)
      (κ : Fin n → ℂ → v.Domain) (Ω : Fin n → Set ℂ), 0 < r ∧
      (∀ j, IsNormalBox α J E v e Y r (x₀ j) (κ j) (Ω j)) ∧ v.interior ⊆ ⋃ j, κ j '' Ω j := by
  obtain ⟨hcpt, hT2, -⟩ := hv.isCurve
  let P (s : Set v.Domain) : Prop := ∃ (r : ℝ) (B : Set (M × (ℂ → v.Domain) × Set ℂ)),
    0 < r ∧ B.Finite ∧ (∀ b ∈ B, IsNormalBox α J E v e Y r b.1 b.2.1 b.2.2) ∧
      s ⊆ ⋃ b ∈ B, b.2.1 '' b.2.2
  have hmono (s t : Set v.Domain) (h : s ⊆ t) : P t → P s := fun ⟨r, B, hr, hB, hb, ht⟩ =>
    ⟨r, B, hr, hB, hb, h.trans ht⟩
  have hunion (s t : Set v.Domain) : P s → P t → P (s ∪ t) := by
    rintro ⟨r, B, hr, hB, hb, hs⟩ ⟨r', B', hr', hB', hb', ht⟩
    refine ⟨min r r', B ∪ B', lt_min hr hr', hB.union hB', ?_, ?_⟩
    · rintro b (h | h)
      exacts [(hb b h).mono (min_le_left _ _), (hb' b h).mono (min_le_right _ _)]
    · rw [biUnion_union]
      exact union_subset_union hs ht
  have hempty : P ∅ := ⟨1, ∅, one_pos, finite_empty, fun _ h => h.elim, empty_subset _⟩
  have hone {r : ℝ} {x₀ : M} {κ : ℂ → v.Domain} {Ω : Set ℂ} (hr : 0 < r)
      (h : IsNormalBox α J E v e Y r x₀ κ Ω) : P (κ '' Ω) :=
    ⟨r, {(x₀, κ, Ω)}, hr, finite_singleton _, by rintro _ rfl; exact h, by simp⟩
  -- near the punctures
  have hp (p : v.Domain) (hp : p ∈ v.punctures) : ∃ U ∈ 𝓝 p, P (U ∩ v.interior) := by
    let Q (A : Set ℝ) : Prop :=
      ∃ S : ℝ, P {z | ∃ x > S, ∃ t ∈ A, halfCylinder v p (σ p) x t = z}
    have h1 : Q (Icc 0 1) := by
      refine isCompact_Icc.induction_on (p := Q) ?_ ?_ ?_ fun t _ => ?_
      · exact ⟨0, hmono _ _ (by rintro z ⟨x, -, t, ht, -⟩; exact ht.elim) hempty⟩
      · rintro A A' h ⟨S, hS⟩
        exact ⟨S, hmono _ _ (by rintro z ⟨x, hx, t, ht, rfl⟩; exact ⟨x, hx, t, h ht, rfl⟩) hS⟩
      · rintro A A' ⟨S, hS⟩ ⟨S', hS'⟩
        refine ⟨max S S', hmono _ _ ?_ (hunion _ _ hS hS')⟩
        rintro z ⟨x, hx, t, ht | ht, rfl⟩
        · exact .inl ⟨x, (le_max_left _ _).trans_lt hx, t, ht, rfl⟩
        · exact .inr ⟨x, (le_max_right _ _).trans_lt hx, t, ht, rfl⟩
      · obtain ⟨r, x₀, S, ρ, hr, hρ, h⟩ :=
          exists_isNormalBox_end hα hn hJ hE hv hp ((σ p : ℤ) * t)
        refine ⟨ball t ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hρ), S,
          hmono _ _ ?_ (hone hr h)⟩
        rintro z ⟨x, hx, t', ht', rfl⟩
        refine ⟨(σ p : ℤ) * (x + t' * I), ?_, rfl⟩
        rw [mem_ball, Real.dist_eq] at ht'
        rcases Int.units_eq_one_or (σ p) with h | h
        · simpa [h] using ⟨hx, ht'⟩
        · rw [abs_sub_comm] at ht'
          simpa [h, sub_eq_add_neg, add_comm] using ⟨hx, ht'⟩
    obtain ⟨S, r, B, hr, hB, hb, hs⟩ := h1
    have h2 := (eventually_nhdsNE_iff (P := fun z => z ∈ ⋃ b ∈ B, b.2.1 '' b.2.2) (σ p)).2
      ⟨S, fun x hx t => by
        obtain ⟨t', ht', h⟩ := Function.Periodic.exists_mem_Ico₀
          (halfCylinder_add_one (v := v) (p := p) (s := σ p) x) one_pos t
        exact hs ⟨x, hx, t', Ico_subset_Icc_self ht', h.symm⟩⟩
    refine ⟨_, eventually_nhdsWithin_iff.1 h2, r, B, hr, hB, hb, fun z hz => hz.1 ?_⟩
    rintro rfl
    exact hz.2 hp
  have hz (z : v.Domain) : ∃ U ∈ 𝓝 z, P (U ∩ v.interior) := by
    by_cases hz : z ∈ v.interior
    · obtain ⟨r, Ω, hr, h, hU⟩ := exists_isNormalBox_chart hα hJ hE hv hz
      exact ⟨_, hU, hmono _ _ inter_subset_left (hone hr h)⟩
    · exact hp z (not_not.1 hz)
  obtain ⟨r, B, hr, hB, hb, hs⟩ : P (univ ∩ v.interior) := by
    refine isCompact_univ.induction_on (p := fun s => P (s ∩ v.interior)) ?_ (fun s t h =>
      hmono _ _ (inter_subset_inter_left _ h)) (fun s t h h' => ?_) fun z _ => ?_
    · simpa using hempty
    · rw [union_inter_distrib_right]
      exact hunion _ _ h h'
    · simpa using hz z
  obtain ⟨n, f, hf⟩ := hB.fin_embedding
  refine ⟨r, n, fun j => (f j).1, fun j => (f j).2.1, fun j => (f j).2.2, hr,
    fun j => hb _ (hf ▸ mem_range_self j), ?_⟩
  rw [univ_inter, ← hf, biUnion_range] at hs
  exact hs

end EmbeddedContact
