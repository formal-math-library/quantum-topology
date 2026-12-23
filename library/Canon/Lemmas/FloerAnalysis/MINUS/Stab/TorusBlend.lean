/-
The blend of the pairs in a long neck, on the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairBlend
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# The blend on the torus of two angles

The torus of two angles, centred at the point opposite to the crossing of the coordinate circles,
is the plane modulo the periods `2 π` and `2 π i`.  The blend commutes with the periods, so it
descends to a map of the plane times the torus, with the same derivative in the charts.

## Main definitions

* `FloerAnalysis.PairBlend.torusPeriods`: the periods.
* `FloerAnalysis.PairBlend.centredProj`: the centred projection of the plane.
* `FloerAnalysis.PairBlend.torusBlend`: the blend on the torus.

## Main results

* `FloerAnalysis.PairBlend.torusBlend_centredProj`: its values at a lift.
* `FloerAnalysis.PairBlend.exists_torusBlend_close`: it is close to the identity.
* `FloerAnalysis.PairBlend.exists_torusBlend_injective`: it is injective.
-/

open Filter Topology Set Complex HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.PairBlend

open FloerAnalysis.Stab

/-- The periods `2 π` and `2 π i` of the torus of two angles. -/
def torusPeriods : PeriodPair where
  ω₁ := (2 * π : ℝ)
  ω₂ := (2 * π : ℝ) * I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨hre, him⟩

/-- The periods are the translations that fix both angles. -/
theorem mem_torusPeriods_iff (z : ℂ) :
    z ∈ torusPeriods.lattice ↔ Circle.exp z.re = 1 ∧ Circle.exp z.im = 1 := by
  simp only [Circle.exp_eq_one, PeriodPair.mem_lattice, torusPeriods]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp⟩, ⟨n, by simp⟩⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩ <;> simp [hm, hn]

/-- The projection of the plane with the centre of the torus at the origin. -/
def centredProj (z : ℂ) : AngleTorus := AngleTorus.proj (z + (π + π * I))

/-- A lift of a point of the torus. -/
def centredLift (y : AngleTorus) : ℂ := AngleTorus.chart torusCenter y

/-- The lift is a lift. -/
theorem centredProj_centredLift (y : AngleTorus) : centredProj (centredLift y) = y := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (AngleTorus.chart torusCenter y + (π + π * I)).re = y.1
    rw [AngleTorus.chart_apply]
    simp only [AngleTorus.angleChart_apply, torusCenter, AngleTorus.mk, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero]
    rw [Circle.exp_add, Circle.exp_arg, div_mul_cancel]
  · show Circle.exp (AngleTorus.chart torusCenter y + (π + π * I)).im = y.2
    rw [AngleTorus.chart_apply]
    simp only [AngleTorus.angleChart_apply, torusCenter, AngleTorus.mk, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add]
    rw [Circle.exp_add, Circle.exp_arg, div_mul_cancel]

/-- Two lifts of one point differ by a period. -/
theorem centredProj_eq_iff (a b : ℂ) :
    centredProj a = centredProj b ↔ b - a ∈ torusPeriods.lattice := by
  rw [mem_torusPeriods_iff, Complex.sub_re, Complex.sub_im, Circle.exp_sub, Circle.exp_sub,
    div_eq_one, div_eq_one]
  simp only [centredProj, AngleTorus.proj, AngleTorus.mk, Complex.add_re, Complex.add_im,
    Circle.exp_add]
  refine ⟨fun h => ⟨(mul_right_cancel (congrArg Prod.fst h)).symm,
    (mul_right_cancel (congrArg Prod.snd h)).symm⟩, fun h => by rw [h.1, h.2]⟩

/-- The blend on the plane times the torus. -/
def torusBlend (l : ℝ) (β : ℂ → ℝ) (q : ℂ × AngleTorus) : ℂ × AngleTorus :=
  ((blend torusPeriods l β (q.1, centredLift q.2)).1,
    centredProj (blend torusPeriods l β (q.1, centredLift q.2)).2)

/-- **The blend on the torus is the blend of any lift.** -/
theorem torusBlend_centredProj (l : ℝ) (β : ℂ → ℝ) (ζ e : ℂ) :
    torusBlend l β (ζ, centredProj e) =
      ((blend torusPeriods l β (ζ, e)).1, centredProj (blend torusPeriods l β (ζ, e)).2) := by
  have hm : centredLift (centredProj e) - e ∈ torusPeriods.lattice :=
    (centredProj_eq_iff _ _).1 (centredProj_centredLift _).symm
  set m : torusPeriods.lattice := ⟨_, hm⟩
  have he : centredLift (centredProj e) = e + m := by simp [m]
  have hb := blend_add_coe (L := torusPeriods) l β (ζ, e) m
  rw [torusBlend, he, hb]
  refine Prod.ext rfl ((centredProj_eq_iff _ _).2 ?_)
  simp

/-- Where the cut-off is zero the blend is the identity. -/
theorem torusBlend_of_eq_zero (l : ℝ) {β : ℂ → ℝ} {q : ℂ × AngleTorus} (h : β q.1 = 0) :
    torusBlend l β q = q := by
  rw [torusBlend, blend_of_eq_zero l h, centredProj_centredLift]

/-- The centred projection has the identity as its derivative in the charts. -/
theorem hasMFDerivAt_centredProj (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) centredProj z (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨(AngleTorus.continuous_proj.comp
    (continuous_id.add continuous_const)).continuousAt, ?_⟩
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj (centredProj z) (z + (π + π * I))
    (mem_chart_source ℂ (centredProj z))
  have h : (fun w => chartAt ℂ (centredProj z) (centredProj w)) =ᶠ[𝓝 z]
      fun w => w + ((π + π * I) + k) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hk] with w hw
    rw [← add_assoc]
    exact hw
  simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  exact (((hasFDerivAt_id (𝕜 := ℝ) z).add_const _).congr_of_eventuallyEq h).hasFDerivWithinAt

/-- The centred projection is smooth. -/
theorem contMDiff_centredProj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ centredProj := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨(AngleTorus.continuous_proj.comp
    (continuous_id.add continuous_const)).continuousAt, ?_⟩
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj (centredProj z) (z + (π + π * I))
    (mem_chart_source ℂ (centredProj z))
  simp [Function.comp_def, chartAt_self_eq]
  refine ContDiffAt.contDiffWithinAt
    ((contDiffAt_id.add (contDiffAt_const (c := (π + π * I) + k))).congr_of_eventuallyEq ?_)
  filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hk] with w hw
  show chartAt ℂ (centredProj z) (centredProj w) = _
  rw [← add_assoc]
  exact hw

/-- Near a lift the chart at a point gives the lift. -/
theorem exists_localLift {e : ℂ} :
    ∃ s : AngleTorus → ℂ, s (centredProj e) = e ∧
      (∀ᶠ y in 𝓝 (centredProj e), centredProj (s y) = y) ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s (centredProj e) (ContinuousLinearMap.id ℝ ℂ) ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s (centredProj e) := by
  set y := centredProj e with hy
  set φ := chartAt ℂ y with hφ
  have hmem : y ∈ φ.source := mem_chart_source ℂ y
  obtain ⟨k, hk⟩ : ∃ k : ℂ, ∀ w, φ.symm w = centredProj (w + k) :=
    ⟨((y.1 : ℂ).arg : ℂ) + ((y.2 : ℂ).arg : ℂ) * I - (π + π * I), fun w => by
      rw [centredProj, add_assoc, sub_add_cancel]
      exact AngleTorus.chart_symm_eq_proj y w⟩
  have hper : e - (φ y + k) ∈ torusPeriods.lattice := (centredProj_eq_iff _ _).1 (by
    rw [← hk, φ.left_inv hmem, hy])
  refine ⟨fun y' => φ y' + (e - φ y), add_sub_cancel _ _, ?_, ?_, ?_⟩
  · filter_upwards [φ.open_source.mem_nhds hmem] with y' hy'
    conv_rhs => rw [← φ.left_inv hy', hk]
    refine (centredProj_eq_iff _ _).2 ?_
    rw [show φ y' + k - (φ y' + (e - φ y)) = -(e - (φ y + k)) by ring]
    exact neg_mem hper
  · refine ⟨(φ.continuousAt hmem).add continuousAt_const, ?_⟩
    have h : (fun w => φ (φ.symm w) + (e - φ y)) =ᶠ[𝓝 (φ y)] fun w => w + (e - φ y) := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hmem)] with w hw
      rw [φ.right_inv hw]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq, ← hφ]
    exact (((hasFDerivAt_id (𝕜 := ℝ) (φ y)).add_const _).congr_of_eventuallyEq h).hasFDerivWithinAt
  · exact ((contMDiffOn_chart (x := y)).contMDiffAt (φ.open_source.mem_nhds hmem)).add
      contMDiffAt_const

/-- Near a point the blend on the torus is that of a local lift. -/
theorem torusBlend_eventuallyEq (l : ℝ) (β : ℂ → ℝ) {ζ e : ℂ} {s : AngleTorus → ℂ}
    (hs : ∀ᶠ y in 𝓝 (centredProj e), centredProj (s y) = y) :
    torusBlend l β =ᶠ[𝓝 (ζ, centredProj e)] fun q =>
      ((blend torusPeriods l β (q.1, s q.2)).1,
        centredProj (blend torusPeriods l β (q.1, s q.2)).2) := by
  filter_upwards [continuousAt_snd.eventually hs] with q hq
  conv_lhs => rw [show q = (q.1, centredProj (s q.2)) from Prod.ext rfl hq.symm]
  exact torusBlend_centredProj l β q.1 (s q.2)

/-- **The blend on the torus is close to the identity with its derivative.** -/
theorem exists_torusBlend_close {δ : ℝ} (hδ : 0 < δ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε > 0, ∃ K ≥ 0, ∀ (l : ℝ) (β : ℂ → ℝ) (ζ e : ℂ), 0 < l → ζ ≠ 0 → l ≤ ε * ‖ζ‖ →
      e ∈ offLattice torusPeriods δ → β ζ ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ β ζ →
      ‖fderiv ℝ β ζ‖ * ‖ζ‖ ≤ B →
      ∃ D : ℂ × ℂ →L[ℝ] ℂ × ℂ,
        HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torusBlend l β)
          (ζ, centredProj e) (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) ∧
        HasFDerivAt (blend torusPeriods l β) (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) (ζ, e) ∧
        ∀ v, scaledNorm ‖ζ‖ (D v) ≤ K * (l / ‖ζ‖) * scaledNorm ‖ζ‖ v := by
  obtain ⟨ε, hε, K, hK, h⟩ := exists_blend_close (L := torusPeriods) hδ hB
  refine ⟨ε, hε, K, hK, fun l β ζ e hl hζ hlζ he hβ hβd hβB => ?_⟩
  obtain ⟨-, -, D, hD, hDle⟩ := h l β (ζ, e) hl hζ hlζ he hβ hβd hβB
  refine ⟨D, ?_, hD, hDle⟩
  obtain ⟨s, hse, hs, hsd, -⟩ := exists_localLift (e := e)
  set A : ℂ × ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.id ℝ (ℂ × ℂ) + D with hA
  have hfst : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (Prod.fst : ℂ × AngleTorus → ℂ) (ζ, centredProj e) (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
    hasMFDerivAt_fst (ζ, centredProj e)
  have hsnd : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (fun q : ℂ × AngleTorus => s q.2) (ζ, centredProj e) (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
    (hsd.comp (ζ, centredProj e) (hasMFDerivAt_snd (ζ, centredProj e))).congr_mfderiv
      (ContinuousLinearMap.id_comp _)
  have hin : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun q : ℂ × AngleTorus => (q.1, s q.2)) (ζ, centredProj e)
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) :=
    ⟨hfst.1.prodMk hsnd.1,
      (hfst.2.prodMk hsnd.2 :).congr_fderiv (ContinuousLinearMap.fst_prod_snd)⟩
  have hmid : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun q : ℂ × AngleTorus => blend torusPeriods l β (q.1, s q.2)) (ζ, centredProj e) A :=
    ((show HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blend torusPeriods l β)
        (ζ, s (centredProj e)) A by rw [hse]; exact hD.hasMFDerivAt).comp
      (ζ, centredProj e) hin).congr_mfderiv (ContinuousLinearMap.comp_id A)
  have h1 := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt).comp (ζ, centredProj e) hmid
  have h2 := (hasMFDerivAt_centredProj
    ((blend torusPeriods l β (ζ, s (centredProj e))).2)).comp (ζ, centredProj e)
    (((ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt).comp (ζ, centredProj e) hmid)
  refine ((h1.prodMk h2).congr_mfderiv ?_).congr_of_eventuallyEq (torusBlend_eventuallyEq l β hs)
  ext v <;> rfl

/-- The blend on the torus is as smooth as the cut-off. -/
theorem contMDiffAt_torusBlend {l : ℝ} {β : ℂ → ℝ} {ζ e : ℂ} (hβ : ContDiffAt ℝ ∞ β ζ)
    (hζ : ζ ≠ 0)
    (hR : AnalyticAt ℂ (fun q : ℂ × ℂ => PairFunction.remainder torusPeriods q.1 q.2)
      (e + β ζ * (l / ζ), l / ζ)) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (torusBlend l β)
      (ζ, centredProj e) := by
  obtain ⟨s, hse, hs, -, hsc⟩ := exists_localLift (e := e)
  have hin : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℂ × AngleTorus => (q.1, s q.2)) (ζ, centredProj e) :=
    contMDiffAt_fst.prodMk_space (hsc.comp (ζ, centredProj e) contMDiffAt_snd)
  have hmid : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℂ × AngleTorus => blend torusPeriods l β (q.1, s q.2)) (ζ, centredProj e) :=
    (show ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (blend torusPeriods l β)
      (ζ, s (centredProj e)) by
        rw [hse]
        exact (contDiffAt_blend (n := ⊤) hβ hζ hR).contMDiffAt).comp (ζ, centredProj e) hin
  exact (((ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiff.contMDiffAt.comp _ hmid).prodMk
    (contMDiff_centredProj.contMDiffAt.comp _
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiff.contMDiffAt.comp _ hmid))).congr_of_eventuallyEq
    (torusBlend_eventuallyEq l β hs)

/-- **The blend on the torus is injective deep in the neck.** -/
theorem exists_torusBlend_injective {δ : ℝ} (hδ : 0 < δ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε > 0, ∀ (l : ℝ) (β : ℂ → ℝ), 0 < l → (∀ z, β z ∈ Icc (0 : ℝ) 1) →
      (∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ β z ∧ ‖fderiv ℝ β z‖ * ‖z‖ ≤ B) →
      InjOn (torusBlend l β) {q | q.1 ≠ 0 ∧ l ≤ ε * ‖q.1‖ ∧
        centredLift q.2 ∈ offLattice torusPeriods δ} := by
  obtain ⟨ε, hε, h⟩ := exists_blend_injective (L := torusPeriods) hδ hB
  refine ⟨ε, hε, fun l β hl hβ hβd p hp q hq he => ?_⟩
  obtain ⟨h1, h2⟩ := h l β hl hβ hβd (q.1, centredLift q.2) (p.1, centredLift p.2) hq.1 hp.1
    hq.2.1 hp.2.1 hq.2.2 hp.2.2 (congrArg (fun x : ℂ × AngleTorus => x.1) he)
    ((centredProj_eq_iff _ _).1 (congrArg (fun x : ℂ × AngleTorus => x.2) he.symm))
  refine Prod.ext h1 ?_
  rw [← centredProj_centredLift p.2, ← centredProj_centredLift q.2]
  exact ((centredProj_eq_iff _ _).2 h2).symm

end FloerAnalysis.PairBlend
