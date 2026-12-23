/-
Bounds for almost complex structures changed near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.ChartDeriv
import Canon.Lemmas.EmbeddedContact.Flat.Period
import Canon.Lemmas.EmbeddedContact.Nearby.LinearPart
import Canon.Lemmas.EmbeddedContact.Nearby.NormalInChart

/-!
# Changed structures in charts

An almost complex structure is changed in thin tubes about closed Reeb orbits, with bounded
derivatives in the coordinates of the tubes.  Then it and its derivatives are bounded in every chart
of the manifold, and the changes are small.

## Main results

* `EmbeddedContact.chartStructure_eq_tubeStructure`: the structure of a tube in a chart.
* `EmbeddedContact.exists_chartStructure_bound`: the bounds.
-/

open Complex FarFloer.Taubes Filter Manifold3 Metric Set Topology
open EmbeddedContact.Ends (isInvertible_tubeDeriv tubeDeriv tubeDeriv_apply)
open EmbeddedContact.Flat (IsContactTube hasFDerivAt_gradient)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}

/-- Narrow tubes are local diffeomorphisms. -/
theorem exists_forall_isInvertible_tubeDeriv {τ ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (hα : IsContactForm o α) (hΨ : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ) :
    ∃ r ∈ Ioo 0 ρ, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → (tubeDeriv 1 Ψ p).IsInvertible := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 τ,
      ‖z‖ < ρ ∧ 1 - H (t, z) + ⟪z, gradient (fun w => H (t, w)) z⟫ / 2 ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : ContinuousAt
        (fun p : ℝ × ℂ => 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2) (t, 0) :=
      (continuousAt_const.sub hΨ.contDiff.continuous.continuousAt).add ((continuousAt_snd.inner
        (hasFDerivAt_gradient hΨ.contDiff hΨ.fderiv_zero t).continuousAt).div_const 2)
    have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), ‖p.2‖ < ρ :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (hΨ.norm_axis_lt t)
    exact (continuous_swap.tendsto ((0 : ℂ), t)).eventually
      (h2.and (h1.eventually_ne (y := 0) (by simp [hΨ.apply_zero])))
  obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.eventually_iff.1 h1
  have h3 : ‖((r : ℝ) : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨r, ⟨hr, h3.symm.trans_lt (h2 (mem_closedBall_zero_iff.2 h3.le) 0
    (left_mem_Icc.2 hτ.le)).1⟩, fun p hp => isInvertible_tubeDeriv fun a b hab => ?_⟩
  have h4 := toIcoMod_mem_Ico hτ 0 p.1
  rw [zero_add] at h4
  obtain ⟨h5, h6⟩ := h2 (mem_closedBall_zero_iff.2 hp) _ (Ico_subset_Icc_self h4)
  have h7 : Function.Bijective (Ends.modelDeriv Ψ (toIcoMod hτ 0 p.1, p.2)) :=
    hΨ.bijective_mfderiv (p := (toIcoMod hτ 0 p.1, p.2)) h5 (hα.1.differentiableWithinAt _) h6
  have h8 := toIcoMod_add_toIcoDiv_zsmul hτ 0 p.1
  rw [zsmul_eq_mul] at h8
  rw [← hΨ.modelDeriv_add_mul h5 (toIcoDiv hτ 0 p.1), h8] at h7
  rw [tubeDeriv_apply, tubeDeriv_apply, one_mul, one_mul, Prod.ext_iff] at hab
  exact Prod.ext hab.1 (h7.1 hab.2)

/-- Bounds for derivatives after a change of coordinates `g`. -/
theorem norm_fderiv_le_of_comp_eq {E G K W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : G → W} {g : E → G} {F : E × K → W} {k : E → K}
    {p : E} (hf : DifferentiableAt ℝ f (g p)) (hg : DifferentiableAt ℝ g p)
    (hF : DifferentiableAt ℝ F (p, k p)) (hk : DifferentiableAt ℝ k p)
    (h : ∀ᶠ q in 𝓝 p, f (g q) = F (q, k q)) {A B C : ℝ} (hA : ‖fderiv ℝ k p‖ ≤ A)
    (hB : ‖fderiv ℝ F (p, k p)‖ ≤ B) (hC : 0 ≤ C)
    (hg' : ∀ y, ∃ x, fderiv ℝ g p x = y ∧ ‖x‖ ≤ C * ‖y‖) :
    ‖fderiv ℝ f (g p)‖ ≤ B * (1 + A) * C := by
  have hA0 := (norm_nonneg _).trans hA
  have hB0 := (norm_nonneg _).trans hB
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  obtain ⟨x, rfl, hx⟩ := hg' y
  have h1 := HasFDerivAt.comp (g := F) (f := fun q => (q, k q)) p hF.hasFDerivAt
    ((hasFDerivAt_id p).prodMk hk.hasFDerivAt)
  have h2 := DFunLike.congr_fun ((hf.hasFDerivAt.comp p hg.hasFDerivAt).unique
    (h1.congr_of_eventuallyEq h)) x
  have h3 : ‖(x, fderiv ℝ k p x)‖ ≤ (1 + A) * ‖x‖ :=
    norm_prod_le_iff.2 ⟨le_mul_of_one_le_left (norm_nonneg _) (by linarith),
      (fderiv ℝ k p).le_of_opNorm_le (hA.trans (by linarith)) x⟩
  refine (congrArg norm h2).trans_le (((fderiv ℝ F (p, k p)).le_of_opNorm_le hB _).trans ?_)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hx (by linarith))) hB0

/-- The derivative of the coordinates near a closed curve, in the chart at `x₀`, and the identity of
the line. -/
def chartTubeDeriv (x₀ : M) (Ψ : ℝ × ℂ → M) (q : ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × Space :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (fun q => extChartAt (𝓡 3) x₀ (Ψ q)) q)

section Tube

variable {Ψ : ℝ × ℂ → M} {q : ℝ × ℂ} (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ q)
  (hx : Ψ q ∈ (extChartAt (𝓡 3) x₀).source)
include hΨ hx

theorem chartTubeDeriv_eq :
    chartTubeDeriv x₀ Ψ q = (lineChange (Ψ q) x₀ (Ψ q)).comp (tubeDeriv 1 Ψ q) := by
  refine ContinuousLinearMap.ext fun a => ?_
  rw [chartTubeDeriv, (hasFDerivAt_extChartAt_comp hΨ hx).fderiv, ContinuousLinearMap.comp_apply,
    tubeDeriv_apply, one_mul]
  rfl

theorem isInvertible_chartTubeDeriv_iff :
    (chartTubeDeriv x₀ Ψ q).IsInvertible ↔ (tubeDeriv 1 Ψ q).IsInvertible := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.IsInvertible.of_inverse
    (lineChange_comp hx (mem_extChartAt_source _)) (lineChange_comp (mem_extChartAt_source _) hx)
  rw [chartTubeDeriv_eq hΨ hx, ← hL, ContinuousLinearMap.isInvertible_equiv_comp]

/-- The structure of a tube in a chart. -/
theorem chartStructure_eq_tubeStructure (hi : (tubeDeriv 1 Ψ q).IsInvertible)
    (X : M → ℝ × Space →L[ℝ] ℝ × Space) :
    chartStructure X x₀ (extChartAt (𝓡 3) x₀ (Ψ q)) =
      (chartTubeDeriv x₀ Ψ q).comp
        ((tubeStructure X Ψ q).comp (chartTubeDeriv x₀ Ψ q).inverse) := by
  have h1 := (isInvertible_chartTubeDeriv_iff hΨ hx).2 hi
  refine ContinuousLinearMap.ext fun a => ?_
  obtain ⟨b, rfl⟩ := h1.surjective a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1.inverse_apply_self,
    chartTubeDeriv_eq hΨ hx]
  refine (chartStructure_lineChange hx X (tubeDeriv 1 Ψ q b)).trans ?_
  exact congrArg (lineChange (Ψ q) x₀ (Ψ q)) (hi.self_apply_inverse _).symm

end Tube

/-- Bounds in a tube are bounds in charts. -/
theorem exists_norm_chartStructure_le {Ψ : ℝ × ℂ → M} {ρ : ℝ}
    (hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ {p | ‖p.2‖ < ρ}) {P : Set (ℝ × ℂ)} (hP : IsCompact P)
    (hPρ : ∀ p ∈ P, ‖p.2‖ < ρ ∧ Ψ p ∈ (extChartAt (𝓡 3) x₀).source ∧
      (tubeDeriv 1 Ψ p).IsInvertible) (A : ℝ) : ∃ B, 0 ≤ B ∧ ∀ p ∈ P,
      (∀ X X', ‖chartStructure X' x₀ (extChartAt (𝓡 3) x₀ (Ψ p)) -
        chartStructure X x₀ (extChartAt (𝓡 3) x₀ (Ψ p))‖ ≤
          B * ‖tubeStructure X' Ψ p - tubeStructure X Ψ p‖) ∧
      ∀ X, IsInvariantStructure X → ‖tubeStructure X Ψ p‖ ≤ A →
        ‖fderiv ℝ (tubeStructure X Ψ) p‖ ≤ A →
          ‖chartStructure X x₀ (extChartAt (𝓡 3) x₀ (Ψ p))‖ ≤ B ∧
          ‖fderiv ℝ (chartStructure X x₀) (extChartAt (𝓡 3) x₀ (Ψ p))‖ ≤ B := by
  have hopen : IsOpen {p : ℝ × ℂ | ‖p.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  let g (q : ℝ × ℂ) : Space := extChartAt (𝓡 3) x₀ (Ψ q)
  let D := chartTubeDeriv x₀ Ψ
  let O₁ := {p : ℝ × ℂ | ‖p.2‖ < ρ} ∩ Ψ ⁻¹' (extChartAt (𝓡 3) x₀).source
  have hO₁ : IsOpen O₁ := hΨ.continuousOn.isOpen_inter_preimage hopen (isOpen_extChartAt_source x₀)
  have hg : ContDiffOn ℝ ∞ g O₁ := fun q hq => by
    have h1 : Ψ q ∈ (extChartAt (𝓡 3) x₀).source := hq.2
    rw [extChartAt_source] at h1
    exact ((contMDiffAt_extChartAt' h1).comp q
      (hΨ.contMDiffAt (hopen.mem_nhds hq.1))).contDiffAt.contDiffWithinAt
  have hD : ContDiffOn ℝ ∞ D O₁ :=
    (ContinuousLinearMap.prodMapL ℝ ℝ ℝ (ℝ × ℂ) Space).contDiff.comp_contDiffOn
      (contDiffOn_const.prodMk (hg.fderiv_of_isOpen hO₁ le_rfl))
  let O := O₁ ∩ D ⁻¹' {L | L.IsInvertible}
  have hO : IsOpen O := hD.continuousOn.isOpen_inter_preimage hO₁ isOpen_isInvertible
  have hd (q : ℝ × ℂ) (hq : ‖q.2‖ < ρ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ q :=
    (hΨ.contMDiffAt (hopen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hPO : P ⊆ O := fun p hp => ⟨⟨(hPρ p hp).1, (hPρ p hp).2.1⟩,
    (isInvertible_chartTubeDeriv_iff (hd p (hPρ p hp).1) (hPρ p hp).2.1).2 (hPρ p hp).2.2⟩
  have hI : ContDiffOn ℝ ∞ (fun q => (D q).inverse) O := fun q hq =>
    (hq.2.contDiffAt_map_inverse.comp q (hD.contDiffAt (hO₁.mem_nhds hq.1))).contDiffWithinAt
  let F (y : (ℝ × ℂ) × (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ)) : ℝ × Space →L[ℝ] ℝ × Space :=
    (D y.1).comp (y.2.comp (D y.1).inverse)
  have hF : ContDiffOn ℝ ∞ F (O ×ˢ univ) :=
    ((hD.mono inter_subset_left).comp contDiffOn_fst fun y hy => hy.1).clm_comp
      (contDiffOn_snd.clm_comp (hI.comp contDiffOn_fst fun y hy => hy.1))
  have hb {Z W : Type} [NormedAddCommGroup Z] [NormedAddCommGroup W] {f : Z → W} {S : Set Z}
      (hS : IsCompact S) (hf : ContinuousOn f S) : ∃ B, 0 ≤ B ∧ ∀ z ∈ S, ‖f z‖ ≤ B :=
    let ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
    ⟨max B 0, le_max_right _ _, fun z hz => (hB z hz).trans (le_max_left _ _)⟩
  obtain ⟨B₁, hB₁0, hB₁⟩ := hb hP (hD.continuousOn.mono fun p hp => (hPO hp).1)
  obtain ⟨B₂, hB₂0, hB₂⟩ := hb hP (hI.continuousOn.mono hPO)
  obtain ⟨B₃, hB₃0, hB₃⟩ := hb
    (hP.prod (isCompact_closedBall (0 : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) A))
    ((hF.continuousOn_fderiv_of_isOpen (hO.prod isOpen_univ) (by simp)).mono
      (prod_mono hPO (subset_univ _)))
  have hFX (X : M → ℝ × Space →L[ℝ] ℝ × Space) {q : ℝ × ℂ} (hq : q ∈ O) :
      chartStructure X x₀ (g q) = F (q, tubeStructure X Ψ q) :=
    chartStructure_eq_tubeStructure (hd q hq.1.1) hq.1.2
      ((isInvertible_chartTubeDeriv_iff (hd q hq.1.1) hq.1.2).1 hq.2) X
  have hFle (p : ℝ × ℂ) (hp : p ∈ P) (L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) :
      ‖F (p, L)‖ ≤ B₁ * B₂ * ‖L‖ := by
    refine ((D p).opNorm_comp_le _).trans ((mul_le_mul (hB₁ p hp) ((L.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (hB₂ p hp) (norm_nonneg L))) (norm_nonneg _) hB₁0).trans_eq ?_)
    ring
  refine ⟨B₁ * B₂ * (1 + |A|) + B₃ * (1 + |A|) * B₂, by positivity, fun p hp => ⟨fun X X' => ?_,
    fun X hX hA hA' => ⟨?_, ?_⟩⟩⟩
  · have h1 : F (p, tubeStructure X' Ψ p) - F (p, tubeStructure X Ψ p) =
        F (p, tubeStructure X' Ψ p - tubeStructure X Ψ p) := by
      simp only [F, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    change ‖chartStructure X' x₀ (g p) - chartStructure X x₀ (g p)‖ ≤ _
    rw [hFX X' (hPO hp), hFX X (hPO hp), h1]
    refine (hFle p hp _).trans (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg
      (le_mul_of_one_le_right (by positivity) (by simp)) (by positivity)) (norm_nonneg _))
  · change ‖chartStructure X x₀ (g p)‖ ≤ _
    rw [hFX X (hPO hp)]
    exact (hFle p hp _).trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (hA.trans ((le_abs_self A).trans (by simp))) (by positivity)) (by positivity))
  · refine (norm_fderiv_le_of_comp_eq (k := tubeStructure X Ψ)
      (((hX.contDiffOn x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
        ((extChartAt (𝓡 3) x₀).map_source (hPρ p hp).2.1))).differentiableAt (by simp))
      ((hg.contDiffAt (hO₁.mem_nhds (hPO hp).1)).differentiableAt (by simp))
      ((hF.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hPO hp, mem_univ _⟩)).differentiableAt
        (by simp))
      ((contDiffAt_tubeStructure hX.contDiffOn hΨ (hPρ p hp).1 (hPρ p hp).2.2).differentiableAt
        (by simp)) (eventually_of_mem (hO.mem_nhds (hPO hp)) fun q hq => hFX X hq) hA'
      (hB₃ (p, tubeStructure X Ψ p) ⟨hp, mem_closedBall_zero_iff.2 hA⟩) hB₂0 fun h => ?_).trans ?_
    · set a := (D p).inverse (0, h)
      exact ⟨a.2, congrArg Prod.snd ((hPO hp).2.self_apply_inverse (0, h)), (norm_snd_le a).trans
        (((D p).inverse.le_of_opNorm_le (hB₂ p hp) (0, h)).trans_eq (by simp))⟩
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr
      exact le_abs_self A

/-- The structure `X` is that of the symplectisation on the axis of the tube `Ψ`, and its derivative
is at most `C` in the tube of radius `δ`. -/
structure IsTubeBounded (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (Ψ : ℝ × ℂ → M) (C δ : ℝ)
    (X : M → ℝ × Space →L[ℝ] ℝ × Space) : Prop where
  isInvariantStructure : IsInvariantStructure X
  apply_zero (t : ℝ) : X (Ψ (t, 0)) = complexStructure α J (Ψ (t, 0))
  norm_fderiv_le (p : ℝ × ℂ) : ‖p.2‖ < δ → ‖fderiv ℝ (tubeStructure X Ψ) p‖ ≤ C

section Bounds

variable {τ ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

theorem norm_tubeStructure_sub_le {C r : ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : ∀ x₀, ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target)
    (hΨ : IsContactTube α τ ρ Ψ H) (hr : r < ρ)
    (hi : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → (tubeDeriv 1 Ψ p).IsInvertible) {s : Set (ℝ × ℂ)}
    (hs : Convex ℝ s) (hsr : ∀ p ∈ s, ‖p.2‖ ≤ r)
    (hC : ∀ p ∈ s, ‖fderiv ℝ (tubeStructure X Ψ) p‖ ≤ C) {p : ℝ × ℂ} (hp : p ∈ s)
    (hp0 : (p.1, 0) ∈ s) :
    ‖tubeStructure X Ψ p - tubeStructure X Ψ (p.1, 0)‖ ≤ C * ‖p.2‖ := by
  have h1 : p - (p.1, 0) = (0, p.2) := Prod.ext (sub_self _) (sub_zero _)
  exact (hs.norm_image_sub_le_of_norm_fderiv_le (fun q hq => (contDiffAt_tubeStructure hX
    hΨ.contMDiffOn ((hsr q hq).trans_lt hr) (hi q (hsr q hq))).differentiableAt (by simp)) hC hp0
      hp).trans_eq (by simp [h1])

/-- Bounds in charts for structures which are bounded in a tube. -/
theorem exists_forall_isTubeBounded [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hΨ : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ) (C : ℝ)
    {L : Set Space} (hL : IsCompact L) (hL' : L ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ δ ≤ r, ∀ X, IsTubeBounded α J Ψ C δ X → ∀ p : ℝ × ℂ, ‖p.2‖ < δ →
      ∀ y ∈ L, (extChartAt (𝓡 3) x₀).symm y = Ψ p → ‖chartStructure X x₀ y‖ ≤ K ∧
        ‖fderiv ℝ (chartStructure X x₀) y‖ ≤ K ∧
        ‖chartStructure X x₀ y - chartStructure (complexStructure α J) x₀ y‖ ≤ K * ‖p.2‖ := by
  obtain ⟨r, ⟨hr, hrρ⟩, hi⟩ := exists_forall_isInvertible_tubeDeriv hα hΨ hτ
  have hJc := (isStableStructure_of_isContactForm hα hJ).contDiffOn_chartStructure
  let φ := extChartAt (𝓡 3) x₀
  let Q := Icc 0 τ ×ˢ closedBall (0 : ℂ) r
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall 0 r)
  have hQr (p : ℝ × ℂ) (hp : p ∈ Q) : ‖p.2‖ ≤ r := mem_closedBall_zero_iff.1 hp.2
  have hLM : IsClosed (φ.symm '' L) :=
    (hL.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hL')).isClosed
  let P := Q ∩ Ψ ⁻¹' (φ.symm '' L)
  have hP : IsCompact P := hQ.of_isClosed_subset ((hΨ.contMDiffOn.continuousOn.mono fun p hp =>
    (hQr p hp).trans_lt hrρ).preimage_isClosed_of_isClosed hQ.isClosed hLM) inter_subset_left
  have hPs (p : ℝ × ℂ) (hp : p ∈ P) : Ψ p ∈ φ.source := by
    obtain ⟨y, hy, hyp⟩ := hp.2
    exact hyp ▸ φ.map_target (hL' hy)
  -- the structure of the symplectisation and its derivative
  have hJQ (p : ℝ × ℂ) (hp : p ∈ Q) :=
    contDiffAt_tubeStructure hJc hΨ.contMDiffOn ((hQr p hp).trans_lt hrρ) (hi p (hQr p hp))
  obtain ⟨a, ha⟩ := hQ.exists_bound_of_continuousOn fun p hp =>
    (hJQ p hp).continuousAt.continuousWithinAt
  obtain ⟨b, hb⟩ := hQ.exists_bound_of_continuousOn fun p hp =>
    ((hJQ p hp).fderiv_right (m := ∞) le_rfl).continuousAt.continuousWithinAt
  obtain ⟨K, hK, hKP⟩ := exists_norm_chartStructure_le hΨ.contMDiffOn hP (fun p hp =>
    ⟨(hQr p hp.1).trans_lt hrρ, hPs p hp, hi p (hQr p hp.1)⟩) (a + |C|)
  refine ⟨K * (1 + |C| + |b|), min r 1, by positivity, lt_min hr one_pos,
    fun δ hδ X hX p hp y hy hyp => ?_⟩
  have hδr := hδ.trans (min_le_left r 1)
  obtain ⟨t, ht, htp⟩ := hΨ.exists_mem_Ioc hτ (hp.trans_le (hδr.trans hrρ.le))
  have hQ0 : (t, 0) ∈ Q := ⟨Ioc_subset_Icc_self ht, mem_closedBall_self hr.le⟩
  have hQp : (t, p.2) ∈ Q := ⟨Ioc_subset_Icc_self ht, mem_closedBall_zero_iff.2 (hp.le.trans hδr)⟩
  have hy' : φ (Ψ (t, p.2)) = y := by
    rw [htp, ← hyp]
    exact φ.right_inv (hL' hy)
  have h1 : ‖tubeStructure X Ψ (t, p.2) - tubeStructure (complexStructure α J) Ψ (t, 0)‖ ≤
      |C| * ‖p.2‖ := by
    have h0 : tubeStructure (complexStructure α J) Ψ (t, 0) = tubeStructure X Ψ (t, 0) := by
      rw [tubeStructure, tubeStructure, hX.apply_zero]
    rw [h0]
    exact norm_tubeStructure_sub_le hX.1.contDiffOn hΨ hrρ hi
      (convex_univ.prod (convex_ball (0 : ℂ) δ)) (fun q hq =>
        (mem_ball_zero_iff.1 hq.2).le.trans hδr) (fun q hq => (hX.norm_fderiv_le q
          (mem_ball_zero_iff.1 hq.2)).trans (le_abs_self C)) (p := (t, p.2))
      ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩ ⟨mem_univ _, mem_ball_self ((norm_nonneg _).trans_lt hp)⟩
  have h2 : ‖tubeStructure (complexStructure α J) Ψ (t, p.2) -
      tubeStructure (complexStructure α J) Ψ (t, 0)‖ ≤ |b| * ‖p.2‖ :=
    norm_tubeStructure_sub_le hJc hΨ hrρ hi ((convex_Icc 0 τ).prod (convex_closedBall 0 r)) hQr
      (fun q hq => (hb q hq).trans (le_abs_self b)) hQp hQ0
  have h3 : |C| * ‖p.2‖ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C)
    (hp.le.trans (hδ.trans (min_le_right r 1)))
  obtain ⟨h4, h5⟩ := hKP (t, p.2) ⟨hQp, y, hy, hyp.trans htp.symm⟩
  rw [hy'] at h4 h5
  obtain ⟨h6, h7⟩ := h5 X hX.1 ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add (ha _ hQ0)
    (h1.trans h3))) ((hX.norm_fderiv_le (t, p.2) hp).trans ((le_abs_self C).trans
      (le_add_of_nonneg_left ((norm_nonneg _).trans (ha _ hQ0)))))
  have h8 : K ≤ K * (1 + |C| + |b|) :=
    le_mul_of_one_le_right hK (by linarith [abs_nonneg C, abs_nonneg b])
  refine ⟨h6.trans h8, h7.trans h8, (h4 _ _).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h1 ((norm_sub_rev _ _).trans_le h2)).trans ?_)) hK
  nlinarith [norm_nonneg p.2]

end Bounds

variable {ι : Type*} {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Changed structures in charts**: they and their derivatives are bounded, and the changes are
small.  The first structure is that of the symplectisation or a change of it. -/
theorem exists_chartStructure_bound [Finite ι] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i)) (C : ℝ) (x₀ : M) {L : Set Space}
    (hL : IsCompact L) (hL' : L ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ K δ₀ : ℝ, 0 < δ₀ ∧ ∀ X X' : M → ℝ × Space →L[ℝ] ℝ × Space, IsInvariantStructure X →
      IsInvariantStructure X' → ∀ δ₁ ∈ Ioc 0 δ₀, ∀ δ ∈ Ioc 0 δ₁, ∀ η₀ η : ℝ,
        X = complexStructure α J ∨ IsTubeChange Ψ C η₀ δ₁ (complexStructure α J) X →
        IsTubeChange Ψ C η δ X X' → ∀ y ∈ L,
          ‖chartStructure X' x₀ y‖ ≤ K ∧ ‖fderiv ℝ (chartStructure X' x₀) y‖ ≤ K ∧
          ‖chartStructure X' x₀ y - chartStructure X x₀ y‖ ≤ K * δ ∧
          ∀ i t w, Ψ i (t, w) = (extChartAt (𝓡 3) x₀).symm y →
            ‖chartStructure X' x₀ y - chartStructure X x₀ y‖ ≤ K * ‖w‖ := by
  have hT := isOpen_extChartAt_target (I := 𝓡 3) x₀
  obtain ⟨L₁, hL₁, hLL₁, hL₁'⟩ := exists_compact_between hL hT hL'
  choose K r hK hr hKr using fun i => exists_forall_isTubeBounded hα hJ (hΨ i) (hτ i) C hL₁ hL₁'
  obtain ⟨K₁, hK₁⟩ := (finite_range K).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hK₁
  obtain ⟨δ₀, hδ₀r, hδ₀ : 0 < δ₀⟩ := ((eventually_all.2 fun i =>
    (eventually_le_nhds (hr i)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  have hJc := (isStableStructure_of_isContactForm hα hJ).contDiffOn_chartStructure x₀
  obtain ⟨K₂, hK₂⟩ := hL.exists_bound_of_continuousOn (hJc.continuousOn.mono hL')
  obtain ⟨K₃, hK₃⟩ := hL.exists_bound_of_continuousOn
    ((hJc.continuousOn_fderiv_of_isOpen hT (by simp)).mono hL')
  have heq {X₀ X₁ : M → ℝ × Space →L[ℝ] ℝ × Space} {y : Space}
      (h : X₁ ((extChartAt (𝓡 3) x₀).symm y) = X₀ ((extChartAt (𝓡 3) x₀).symm y)) :
      chartStructure X₁ x₀ y = chartStructure X₀ x₀ y := by
    rw [chartStructure, chartStructure, h]
  -- one change of the structure
  have hstep {X₀ X₁ : M → ℝ × Space →L[ℝ] ℝ × Space} {δ K' : ℝ} (hδ : δ ≤ δ₀)
      (h : ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}) → X₁ x = X₀ x) (hX₁ : IsInvariantStructure X₁)
      (h₁ : ∀ i, IsTubeBounded α J (Ψ i) C δ X₁) (hK' : K₁ ≤ K') {y : Space} (hy : y ∈ L)
      (h₀ : ‖chartStructure X₀ x₀ y‖ ≤ K' ∧ ‖fderiv ℝ (chartStructure X₀ x₀) y‖ ≤ K') :
      ‖chartStructure X₁ x₀ y‖ ≤ K' ∧ ‖fderiv ℝ (chartStructure X₁ x₀) y‖ ≤ K' := by
    have h2 {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < δ) {y' : Space} (hy' : y' ∈ L₁)
        (hpy : Ψ i p = (extChartAt (𝓡 3) x₀).symm y') :=
      hKr i δ (hδ.trans (hδ₀r i)) X₁ (h₁ i) p hp y' hy' hpy.symm
    constructor
    · by_cases hi : ∀ i, (extChartAt (𝓡 3) x₀).symm y ∉ Ψ i '' {p | ‖p.2‖ < δ}
      · rw [heq (h _ hi)]
        exact h₀.1
      · push Not at hi
        obtain ⟨i, p, hp, hpy⟩ := hi
        exact (h2 hp (interior_subset (hLL₁ hy)) hpy).1.trans ((hK₁ i).trans hK')
    · by_cases hi : ∀ᶠ y' in 𝓝 y, ∀ i, (extChartAt (𝓡 3) x₀).symm y' ∉ Ψ i '' {p | ‖p.2‖ < δ}
      · rw [EventuallyEq.fderiv_eq (hi.mono fun y' hy' => heq (h _ hy'))]
        exact h₀.2
      · by_contra hlt
        have h3 := ((hX₁.contDiffOn x₀).continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt
          (hT.mem_nhds (hL' hy))
        obtain ⟨y', h4, h5, h6⟩ := ((not_eventually.1 hi).and_eventually
          ((continuousAt_const.eventually_lt h3.norm (not_le.1 hlt)).and
            (mem_interior_iff_mem_nhds.1 (hLL₁ hy)))).exists
        push Not at h4
        obtain ⟨i, p, hp, hpy⟩ := h4
        exact h5.not_ge ((h2 hp h6 hpy).2.1.trans ((hK₁ i).trans hK'))
  set K₀ := max (2 * K₁) (max K₁ (max K₂ K₃))
  have hK₀ : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨K₀, δ₀, hδ₀, fun X X' hX hX' δ₁ hδ₁ δ hδ η₀ η h h' y hy => ?_⟩
  have hy₁ := interior_subset (hLL₁ hy)
  have hX0 (i : ι) (t : ℝ) : X (Ψ i (t, 0)) = complexStructure α J (Ψ i (t, 0)) := by
    rcases h with rfl | h
    exacts [rfl, h.eq_zero i t]
  have hb' (i : ι) : IsTubeBounded α J (Ψ i) C δ X' :=
    ⟨hX', fun t => (h'.eq_zero i t).trans (hX0 i t), h'.norm_fderiv_le i⟩
  have hJy : ‖chartStructure (complexStructure α J) x₀ y‖ ≤ K₀ ∧
      ‖fderiv ℝ (chartStructure (complexStructure α J) x₀) y‖ ≤ K₀ :=
    ⟨(hK₂ y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (hK₃ y hy).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hXy : ‖chartStructure X x₀ y‖ ≤ K₀ ∧ ‖fderiv ℝ (chartStructure X x₀) y‖ ≤ K₀ := by
    rcases h with rfl | h
    exacts [hJy, hstep hδ₁.2 h.eq_of_notMem hX (fun i => ⟨hX, h.eq_zero i, h.norm_fderiv_le i⟩) hK₀
      hy hJy]
  obtain ⟨h1, h2⟩ := hstep (hδ.2.trans hδ₁.2) h'.eq_of_notMem hX' hb' hK₀ hy hXy
  have h3 {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < δ) (hpy : Ψ i p = (extChartAt (𝓡 3) x₀).symm y) :
      ‖chartStructure X' x₀ y - chartStructure X x₀ y‖ ≤ K₀ * ‖p.2‖ := by
    have h4 := (hKr i δ (hδ.2.trans (hδ₁.2.trans (hδ₀r i))) X' (hb' i) p hp y hy₁ hpy.symm).2.2
    have h5 : ‖chartStructure X x₀ y - chartStructure (complexStructure α J) x₀ y‖ ≤
        K i * ‖p.2‖ := by
      rcases h with rfl | h
      · rw [sub_self, norm_zero]
        exact mul_nonneg (hK i) (norm_nonneg _)
      · exact (hKr i δ₁ (hδ₁.2.trans (hδ₀r i)) X ⟨hX, h.eq_zero i, h.norm_fderiv_le i⟩ p
          (hp.trans_le hδ.2) y hy₁ hpy.symm).2.2
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h4 ((norm_sub_rev _ _).trans_le h5)).trans ?_)
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hK₁ i) zero_le_two).trans
      (le_max_left _ _)) (norm_nonneg _)
  have h4 : ‖chartStructure X' x₀ y - chartStructure X x₀ y‖ ≤ K₀ * δ := by
    have h5 := (norm_nonneg _).trans h1
    by_cases hi : ∀ i, (extChartAt (𝓡 3) x₀).symm y ∉ Ψ i '' {p | ‖p.2‖ < δ}
    · rw [heq (h'.eq_of_notMem _ hi), sub_self, norm_zero]
      exact mul_nonneg h5 hδ.1.le
    · push Not at hi
      obtain ⟨i, p, hp, hpy⟩ := hi
      exact (h3 hp hpy).trans (mul_le_mul_of_nonneg_left (le_of_lt hp) h5)
  refine ⟨h1, h2, h4, fun i t w hy' => ?_⟩
  rcases lt_or_ge ‖w‖ δ with hwδ | hwδ
  · exact h3 (p := (t, w)) hwδ hy'
  · exact h4.trans (mul_le_mul_of_nonneg_left hwδ ((norm_nonneg _).trans h1))

end EmbeddedContact
