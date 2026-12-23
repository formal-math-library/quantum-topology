/-
Functionals that annihilate the linearised equation and the perturbations vanish.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Prolongation
import Canon.Lemmas.FloerAnalysis.TR.DualDensity
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.PartitionOfUnity

/-!
# Vanishing of the cokernel

A functional on `L^p` of the strip, `p ≥ 2` finite, that annihilates `ξ_s + a ξ_t + B ξ` for `C¹`
maps `ξ` with compact support in the open strip has locally a continuous density; if it kills
everything near one point it vanishes.  It kills everything near a point of an open set on which
it annihilates non-negative bumps of every field.

Near a point the coefficient `a` is conjugate to a constant complex structure by a `C¹` gauge, so
the statements follow from those for `∂_s + i ∂_t + B` on functionals of test maps.

## Main results

* `FloerAnalysis.exists_local_density`: the local density and the spreading of zeros.
* `FloerAnalysis.eq_zero_of_forall_vanishesNear`, `FloerAnalysis.eq_zero_on_continuousTests`,
  `FloerAnalysis.eq_zero_of_cokernel`: vanishing.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal NNReal Topology

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set ℂ}

/-- The functional `l` on test maps kills the maps supported in some disc about `z`. -/
def VanishesNear (l : continuousTests E Ω →ₗ[ℝ] ℝ) (z : ℂ) : Prop :=
  ∃ δ > 0, ∀ f : continuousTests E Ω, tsupport (f : ℂ → E) ⊆ closedBall z δ → l f = 0

/-- A functional that kills the test maps supported near each point kills all test maps, as a
test map is cut into small ones. -/
theorem eq_zero_of_forall_vanishesNear {l : continuousTests E Ω →ₗ[ℝ] ℝ}
    (h : ∀ z ∈ Ω, VanishesNear l z) : l = 0 := by
  refine LinearMap.ext fun f => ?_
  choose δ hδ hδ0 using fun z : tsupport (f : ℂ → E) => h z (f.2.2.2 z.2)
  obtain ⟨t, ht⟩ := f.2.2.1.elim_finite_subcover
    (fun z : tsupport (f : ℂ → E) => ball (z : ℂ) (δ z))
    (fun z => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hδ _)⟩
  set n := t.card
  set e := t.equivFin
  obtain ⟨χ, hχs, hχ1, -, hχc⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i : Fin n => ball ((e.symm i : tsupport (f : ℂ → E)) : ℂ) (δ (e.symm i)))
    (fun i => isOpen_ball) f.2.2.1 fun z hz => by
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨e ⟨x, hx⟩, by simpa using hzx⟩
  have hmem : ∀ i, (fun z => χ i z • (f : ℂ → E) z) ∈ continuousTests E Ω := fun i =>
    ⟨(χ i).continuous.smul f.2.1, f.2.2.1.smul_left,
      (tsupport_smul_subset_right _ _).trans f.2.2.2⟩
  have hf : f = ∑ i, (⟨_, hmem i⟩ : continuousTests E Ω) := by
    refine Subtype.ext (funext fun z => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only
    rw [← Finset.sum_smul]
    by_cases hz : z ∈ tsupport (f : ℂ → E)
    · have : ∑ i, χ i z = 1 := by simpa using hχ1 hz
      rw [this, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]
  rw [hf, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => hδ0 _ _
    ((tsupport_smul_subset_left _ _).trans ((hχs i).trans ball_subset_closedBall))

variable [FiniteDimensional ℝ E] {a B : ℂ → E →L[ℝ] E} {p : ℝ≥0} {C : ℝ}
  {l : continuousTests E Ω →ₗ[ℝ] ℝ}

/-- Near every point a functional killing the range of `∂_s + a ∂_t + B` has a continuous density,
and vanishing near a nearby point implies vanishing near the point. -/
theorem exists_local_density (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ 1 a Ω)
    (ha2 : ∀ z ∈ Ω, ∀ x, a z (a z x) = -x) (hB : ContinuousOn B Ω) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → E) p volume).toReal)
    (hker : ∀ ξ : ℂ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : continuousTests E Ω, (∀ z, (f : ℂ → E) z =
        fderiv ℝ ξ z 1 + a z (fderiv ℝ ξ z Complex.I) + B z (ξ z)) → l f = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    (∃ r > 0, closedBall z₀ r ⊆ Ω ∧ ∃ η : ℂ → E →L[ℝ] ℝ, ContinuousOn η (closedBall z₀ r) ∧
        ∀ f : continuousTests E Ω, tsupport (f : ℂ → E) ⊆ closedBall z₀ r →
          l f = ∫ z, η z ((f : ℂ → E) z)) ∧
      ∃ W ∈ 𝓝 z₀, ∀ b ∈ W, VanishesNear l b → VanishesNear l z₀ := by
  obtain ⟨m, L, hL⟩ := GLUA.exists_complexFrame (a z₀) (ha2 z₀ hz₀)
  set j := a z₀ with hj
  set P : ℂ → E →L[ℝ] E := fun z => (2⁻¹ : ℝ) • (1 - j.comp (a z)) with hPdef
  have hP : ContDiffOn ℝ 1 P Ω :=
    (contDiffOn_const.sub (contDiffOn_const.clm_comp ha)).const_smul _
  have hP0 : P z₀ = ContinuousLinearMap.id ℝ E := by
    ext x
    simp [hPdef, j, ha2 z₀ hz₀]
    module
  have hPinv : ∀ᶠ z in 𝓝 z₀, (P z).IsInvertible := by
    have hn : range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) ∈ 𝓝 (P z₀) := by
      rw [hP0]
      exact (ContinuousLinearEquiv.refl ℝ E).nhds
    filter_upwards [(hP.continuousOn.continuousAt (hΩ.mem_nhds hz₀)).preimage_mem_nhds hn]
      with z ⟨e, he⟩
    exact ⟨e, he⟩
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.eventually_iff.1 (hPinv.and (hΩ.eventually_mem hz₀))
  set O := ball z₀ ρ with hOdef
  have hOΩ : closedBall z₀ ρ ⊆ Ω := fun z hz => (hρs hz).2
  have hOΩ' : O ⊆ Ω := ball_subset_closedBall.trans hOΩ
  set Θ : ℂ → (Fin m → ℂ) →L[ℝ] E := fun z =>
    (P z).inverse.comp (L.symm : (Fin m → ℂ) →L[ℝ] E) with hΘdef
  set Ψ : ℂ → E →L[ℝ] (Fin m → ℂ) := fun z => (L : E →L[ℝ] Fin m → ℂ).comp (P z) with hΨdef
  have hΨc : ContinuousOn Ψ Ω := continuousOn_const.clm_comp hP.continuousOn
  have hΘd : ∀ z ∈ closedBall z₀ ρ, ContDiffAt ℝ 1 Θ z := fun z hz =>
    ((hρs hz).1.contDiffAt_map_inverse.comp z
      (hP.contDiffAt (hΩ.mem_nhds (hρs hz).2))).clm_comp contDiffAt_const
  have hΘΨ : ∀ z ∈ closedBall z₀ ρ, ∀ v, Θ z (Ψ z v) = v := fun z hz v => by
    simp [hΘdef, hΨdef, (hρs hz).1.inverse_apply_self]
  have hΨΘ : ∀ z ∈ closedBall z₀ ρ, ∀ v, Ψ z (Θ z v) = v := fun z hz v => by
    simp [hΘdef, hΨdef, (hρs hz).1.self_apply_inverse]
  have hint : ∀ z ∈ closedBall z₀ ρ, ∀ v, a z (Θ z v) = Θ z (Complex.I • v) := fun z hz v => by
    have h1 : ∀ y, P z (a z y) = j (P z y) := fun y => by
      simp [hPdef, ha2 z₀ hz₀, ha2 z (hρs hz).2, map_sub, map_smul, j]
      module
    apply (hρs hz).1.bijective.1
    rw [h1]
    simp only [hΘdef, comp_apply, (hρs hz).1.self_apply_inverse, ContinuousLinearEquiv.coe_coe]
    exact L.injective (by simp [hL])
  -- the coefficient of order zero in the gauge
  set B' : ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) := fun z => (Ψ z).comp
    (fderiv ℝ Θ z 1 + (a z).comp (fderiv ℝ Θ z Complex.I) + (B z).comp (Θ z)) with hB'def
  have hΘO : ContDiffOn ℝ 1 Θ O := fun z hz => (hΘd z (ball_subset_closedBall hz)).contDiffWithinAt
  have hB' : ContinuousOn B' O := by
    have h := hΘO.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    exact (hΨc.mono hOΩ').clm_comp (((h.clm_apply continuousOn_const).add
      ((ha.continuousOn.mono hOΩ').clm_comp (h.clm_apply continuousOn_const))).add
      ((hB.mono hOΩ').clm_comp hΘO.continuousOn))
  -- the functional in the gauge
  have hmemT : ∀ g : continuousTests (Fin m → ℂ) O,
      (fun z => Θ z ((g : ℂ → Fin m → ℂ) z)) ∈ continuousTests E Ω ∧
      tsupport (fun z => Θ z ((g : ℂ → Fin m → ℂ) z)) ⊆ tsupport (g : ℂ → Fin m → ℂ) := fun g => by
    have hs : tsupport (fun z => Θ z ((g : ℂ → Fin m → ℂ) z)) ⊆ tsupport (g : ℂ → Fin m → ℂ) :=
      closure_mono fun z hz h => hz (by simp [h])
    exact ⟨⟨continuous_apply_of_tsupport_subset isOpen_ball hΘO.continuousOn g.2.1 g.2.2.2,
      HasCompactSupport.intro g.2.2.1 fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz],
      hs.trans (g.2.2.2.trans hOΩ')⟩, hs⟩
  let l' : continuousTests (Fin m → ℂ) O →ₗ[ℝ] ℝ :=
    { toFun := fun g => l ⟨_, (hmemT g).1⟩
      map_add' := fun g g' => by
        rw [← map_add]
        exact congrArg l (Subtype.ext (funext fun z => map_add (Θ z) _ _))
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg l (Subtype.ext (funext fun z => map_smul (Θ z) c _)) }
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn
    fun z hz => (hΘd z hz).continuousAt.continuousWithinAt
  have hl' : ∀ g, |l' g| ≤ C * |M| * (eLpNorm (g : ℂ → Fin m → ℂ) p volume).toReal := by
    intro g
    refine (hl ⟨_, (hmemT g).1⟩).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← ENNReal.toReal_ofReal (abs_nonneg M), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (g.2.1.memLp_of_hasCompactSupport g.2.2.1).2.ne)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun z => ?_) _)
    by_cases hz : z ∈ tsupport (g : ℂ → Fin m → ℂ)
    · exact ((Θ z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hM z (ball_subset_closedBall (g.2.2.2 hz))).trans (le_abs_self M)) (norm_nonneg _))
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hker' : ∀ ξ : ℂ → Fin m → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ O → ∀ g : continuousTests (Fin m → ℂ) O, (∀ z, (g : ℂ → Fin m → ℂ) z =
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B' z (ξ z)) → l' g = 0 := by
    intro ξ hξ hξc hξs g hg
    set ξ' : ℂ → E := fun z => Θ z (ξ z) with hξ'def
    have h0 : ∀ z ∉ tsupport ξ, ξ' =ᶠ[𝓝 z] 0 := fun z hz => by
      filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hz] with y hy
      simp [hξ'def, image_eq_zero_of_notMem_tsupport hy]
    have hξ' : ContDiff ℝ 1 ξ' := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ tsupport ξ
      · exact (hΘd z (ball_subset_closedBall (hξs hz))).clm_apply
          (hξ.of_le (by exact_mod_cast le_top)).contDiffAt
      · exact contDiffAt_const.congr_of_eventuallyEq (h0 z hz)
    have hs' : tsupport ξ' ⊆ tsupport ξ := closure_mono fun z hz h => hz (by simp [hξ'def, h])
    refine hker ξ' hξ' (HasCompactSupport.intro hξc fun z hz => (h0 z hz).eq_of_nhds)
      (hs'.trans (hξs.trans hOΩ')) _ fun z => ?_
    change Θ z ((g : ℂ → Fin m → ℂ) z) = _
    by_cases hz : z ∈ tsupport ξ
    · have hzc := ball_subset_closedBall (hξs hz)
      rw [hg, hξ'def, fderiv_clm_apply ((hΘd z hzc).differentiableAt one_ne_zero)
        ((hξ.differentiable (by simp)) z)]
      simp only [hB'def, add_apply, comp_apply, flip_apply, map_add, hint z hzc, hΘΨ z hzc]
      abel
    · rw [hg, (h0 z hz).fderiv_eq]
      simp [hξ'def, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  -- test maps pulled into the gauge
  have hmemS : ∀ f : continuousTests E Ω, tsupport (f : ℂ → E) ⊆ O →
      ∃ g : continuousTests (Fin m → ℂ) O, (∀ z, (g : ℂ → Fin m → ℂ) z = Ψ z ((f : ℂ → E) z)) ∧
        tsupport (g : ℂ → Fin m → ℂ) ⊆ tsupport (f : ℂ → E) ∧ l' g = l f := fun f hf => by
    have hs : tsupport (fun z => Ψ z ((f : ℂ → E) z)) ⊆ tsupport (f : ℂ → E) :=
      closure_mono fun z hz h => hz (by simp [h])
    refine ⟨⟨fun z => Ψ z ((f : ℂ → E) z),
      continuous_apply_of_tsupport_subset hΩ hΨc f.2.1 f.2.2.2,
      HasCompactSupport.intro f.2.2.1 fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz],
      hs.trans hf⟩, fun z => rfl, hs, congrArg l (Subtype.ext (funext fun z => ?_))⟩
    change Θ z (Ψ z ((f : ℂ → E) z)) = (f : ℂ → E) z
    by_cases hz : z ∈ tsupport (f : ℂ → E)
    · exact hΘΨ z (ball_subset_closedBall (hf hz)) _
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hz₀O : z₀ ∈ O := mem_ball_self hρ
  have hC' : 0 ≤ C * |M| := mul_nonneg hC (abs_nonneg M)
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hrO, η, hη, hrep⟩ :=
      exists_continuous_density isOpen_ball hp hB' hC' hl' hker' hz₀O
    set μ : ℂ → (Fin m → ℂ) →L[ℝ] ℝ := fun z => ∑ i, Complex.reCLM.comp
      ((ContinuousLinearMap.mul ℝ ℂ (η i z)).comp (ContinuousLinearMap.proj i)) with hμdef
    have hμ : Continuous μ := continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      (((ContinuousLinearMap.mul ℝ ℂ).continuous.comp (hη i)).clm_comp continuous_const)
    refine ⟨r, hr, hrO.trans hOΩ', fun z => (μ z).comp (Ψ z),
      hμ.continuousOn.clm_comp (hΨc.mono (hrO.trans hOΩ')), fun f hf => ?_⟩
    obtain ⟨g, hg, hgs, hlg⟩ := hmemS f (hf.trans hrO)
    rw [← hlg, hrep g (hgs.trans hf)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [hμdef, hg]
  · obtain ⟨W, hW, hWs⟩ := exists_nhds_vanishing isOpen_ball hp hB' hC' hl' hker' hz₀O
    refine ⟨W, hW, fun b hb ⟨δ, hδ, hb0⟩ => ?_⟩
    obtain ⟨δ', hδ', h⟩ := hWs b hb ⟨δ, hδ, fun g hg => hb0 _ ((hmemT g).2.trans hg)⟩
    obtain ⟨δ'', hδ'', hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem (closedBall_mem_nhds z₀ hδ') (ball_mem_nhds z₀ hρ))
    refine ⟨δ'', hδ'', fun f hf => ?_⟩
    obtain ⟨g, -, hgs, hlg⟩ := hmemS f (hf.trans (hsub.trans inter_subset_right))
    rw [← hlg]
    exact h g (hgs.trans (hf.trans (hsub.trans inter_subset_left)))

/-- A functional killing the range of `∂_s + a ∂_t + B` on a connected open set, and at each point
of an open subset bumps of every field, vanishes on all test maps. -/
theorem eq_zero_on_continuousTests (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (ha2 : ∀ z ∈ Ω, ∀ x, a z (a z x) = -x) (hB : ContinuousOn B Ω)
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → E) p volume).toReal)
    (hker : ∀ ξ : ℂ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : continuousTests E Ω, (∀ z, (f : ℂ → E) z =
        fderiv ℝ ξ z 1 + a z (fderiv ℝ ξ z Complex.I) + B z (ξ z)) → l f = 0)
    (hpert : ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ ∀ z ∈ U, ∀ v : E, ∃ w : ℂ → E,
      ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z, ∃ β : ℂ → ℝ, (∀ y, 0 ≤ β y) ∧ 0 < β z ∧
        Continuous (fun y => β y • w y) ∧ HasCompactSupport (fun y => β y • w y) ∧
        tsupport (fun y => β y • w y) ⊆ W ∧
        ∀ f : continuousTests E Ω, (f : ℂ → E) = (fun y => β y • w y) → l f = 0) :
    l = 0 := by
  obtain ⟨U, hU, ⟨z₁, hz₁⟩, hUΩ, hbump⟩ := hpert
  -- the functional vanishes near a point of `U`
  have hstart : VanishesNear l z₁ := by
    obtain ⟨⟨r, hr, hrΩ, η, hη, hrep⟩, -⟩ :=
      exists_local_density hΩ ha ha2 hB hp hC hl hker (hUΩ hz₁)
    obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hz₁) (ball_mem_nhds z₁ hr))
    have hη0 : ∀ z ∈ closedBall z₁ δ, η z = 0 := by
      intro z hz
      by_contra hne
      obtain ⟨hzU, hzr⟩ := hδs hz
      obtain ⟨v, hv⟩ : ∃ v, 0 < η z v := by
        obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hne
        rcases lt_or_gt_of_ne hv with h | h
        · exact ⟨-v, by simpa using h⟩
        · exact ⟨v, h⟩
      obtain ⟨w, hwc, hwz, hw⟩ := hbump z hzU v
      have hηw : ContinuousAt (fun y => η y (w y)) z :=
        (hη.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hzr)
          ball_subset_closedBall)).clm_apply hwc
      obtain ⟨W, hWsub, hWo, hzW⟩ := _root_.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds hzr)
        (hηw.preimage_mem_nhds (Ioi_mem_nhds (by simpa [hwz] using hv))))
      obtain ⟨β, hβ, hβz, hc, hcs, hts, h0⟩ := hw W (hWo.mem_nhds hzW)
      set f : ℂ → E := fun y => β y • w y with hfdef
      have hfr : tsupport f ⊆ closedBall z₁ r :=
        hts.trans (hWsub.trans (inter_subset_left.trans ball_subset_closedBall))
      have hmem : f ∈ continuousTests E Ω := ⟨hc, hcs, hfr.trans hrΩ⟩
      have hzero := h0 ⟨f, hmem⟩ rfl
      rw [hrep ⟨f, hmem⟩ hfr] at hzero
      have hFc : Continuous fun y => η y (f y) := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ ball z₁ r
        · exact (hη.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hy)
            ball_subset_closedBall)).clm_apply hc.continuousAt
        · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
            fun h => hy (hWsub (hts h)).1] with x hx
          simp [image_eq_zero_of_notMem_tsupport hx]
      have hpos : 0 < ∫ y, η y (f y) := by
        refine hFc.integral_pos_of_hasCompactSupport_nonneg_nonzero
          (HasCompactSupport.intro hcs fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
          (fun y => ?_) (x := z) ?_
        · by_cases hy : y ∈ tsupport f
          · simp only [hfdef, map_smul, smul_eq_mul, Pi.zero_apply]
            exact mul_nonneg (hβ y) (le_of_lt (hWsub (hts hy)).2)
          · simp [image_eq_zero_of_notMem_tsupport hy]
        · simp only [hfdef, map_smul, smul_eq_mul, hwz]
          exact (mul_pos hβz hv).ne'
      linarith
    refine ⟨δ, hδ, fun f hf => ?_⟩
    rw [hrep f (hf.trans (hδs.trans (inter_subset_right.trans ball_subset_closedBall)))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (f : ℂ → E)
    · simp [hη0 z (hf hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  -- hence near every point
  set Z := {z | VanishesNear l z}
  have hZ : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨δ, hδ, h⟩
    filter_upwards [ball_mem_nhds z (half_pos hδ)] with y hy
    exact ⟨δ / 2, half_pos hδ, fun f hf => h f (hf.trans
      (closedBall_subset_closedBall' (by linarith [mem_ball.1 hy])))⟩
  have hall : Ω ⊆ Z := by
    refine hconn.subset_of_closure_inter_subset hZ ⟨z₁, hUΩ hz₁, hstart⟩ ?_
    rintro z ⟨hzc, hzΩ⟩
    obtain ⟨-, W, hW, hWs⟩ := exists_local_density hΩ ha ha2 hB hp hC hl hker hzΩ
    obtain ⟨b, hbW, hbZ⟩ := mem_closure_iff_nhds.1 hzc W hW
    exact hWs b hbW hbZ
  exact eq_zero_of_forall_vanishesNear fun z hz => hall hz

/-- The continuous maps with compact support in the open strip are dense in `L^p` of the strip. -/
theorem eq_zero_of_openStrip_tests {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Λ : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ}
    (h : ∀ f : ℝ × ℝ → E, Continuous f → HasCompactSupport f → tsupport f ⊆ openStrip →
      ∀ hf : MemLp f p (volume.restrict HeegaardFloer.strip), Λ (hf.toLp f) = 0) : Λ = 0 := by
  have hmeas : (volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip =
      volume.restrict openStrip := by
    rw [HeegaardFloer.strip, ← LP.restrict_interior_strip, interior_prod_eq, interior_Icc,
      interior_univ]
    rfl
  refine ContinuousLinearMap.ext fun F => ?_
  refine Lp.induction hp (fun F => Λ F = (0 : Lp E p _ →L[ℝ] ℝ) F) (fun c s hs hμs => ?_)
    (fun f g hf hg _ h1 h2 => by
      rw [map_add, map_add, h1, h2]) (isClosed_eq Λ.continuous continuous_const) F
  simp only [zero_apply, Lp.simpleFunc.coe_indicatorConst]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hfin : volume (s ∩ openStrip) ≠ ∞ := by
    rw [← Measure.restrict_apply hs, ← hmeas]
    exact hμs.ne
  set ε' : ℝ≥0∞ := ENNReal.ofReal (ε / (2 * (‖Λ‖ + 1))) with hε'
  have hε'0 : ε' ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨η, hη0, hη⟩ := exists_eLpNorm_indicator_le 
    (μ := (volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip) hp c hε'0
  obtain ⟨K, hKs, hK, hKd⟩ := (hs.inter isOpen_openStrip.measurableSet).exists_isCompact_sdiff_lt
    hfin (ε := η) (by exact_mod_cast hη0.ne')
  obtain ⟨O', hO', hKO', hclO', hO'c⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_openStrip (hKs.trans inter_subset_right)
  obtain ⟨f, hfc, hfK, -, hfs, -⟩ := exists_continuous_eLpNorm_sub_le_of_closed (μ := volume) hp
    hK.isClosed hO' hKO' hK.measure_ne_top c hε'0
  have hfts : tsupport f ⊆ closure O' := closure_mono hfs
  have hfcs : HasCompactSupport f := hO'c.of_isClosed_subset (isClosed_tsupport f) hfts
  have hfm : MemLp f p ((volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip) :=
    (hfc.memLp_of_hasCompactSupport hfcs).restrict _
  have hzero := h f hfc hfcs (hfts.trans hclO') hfm
  set F₀ := indicatorConstLp p hs hμs.ne c
  have hd : eLpNorm (⇑F₀ - f) p
      ((volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip) ≤ ε' + ε' := by
    have e : (⇑F₀ - f) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip]
        ((s ∩ openStrip) \ K).indicator (fun _ => c) +
        (K.indicator (fun _ => c) - f) := by
      filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne) (c := c),
        (ae_restrict_mem isOpen_openStrip.measurableSet).filter_mono
          (le_of_eq (congrArg ae hmeas))] with x hx hxS
      simp only [Pi.sub_apply, Pi.add_apply, show F₀ x = _ from hx]
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem (hKs hxK).1, indicator_of_mem hxK,
          indicator_of_notMem fun h => h.2 hxK]
        abel
      · rw [indicator_of_notMem hxK]
        by_cases hxs : x ∈ s
        · rw [indicator_of_mem hxs, indicator_of_mem (show x ∈ (s ∩ openStrip) \ K from
            ⟨⟨hxs, hxS⟩, hxK⟩)]
          abel
        · rw [indicator_of_notMem hxs, indicator_of_notMem fun h => hxs h.1.1]
          abel
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_add_le ?_ ?_ Fact.out).trans (add_le_add ?_ ?_)
    · exact (stronglyMeasurable_const.indicator ((hs.inter isOpen_openStrip.measurableSet).diff
        hK.measurableSet)).aestronglyMeasurable
    · exact ((stronglyMeasurable_const.indicator hK.measurableSet).aestronglyMeasurable).sub
        hfc.aestronglyMeasurable
    · exact hη _ ((Measure.restrict_apply_le _ _).trans hKd.le)
    · rw [eLpNorm_sub_comm]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hfK
  have hnorm : ‖F₀ - hfm.toLp f‖ ≤ ε / (‖Λ‖ + 1) := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (le_of_eq (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      ((EventuallyEq.refl _ _).sub hfm.coeFn_toLp)))).trans (hd.trans (le_of_eq ?_))
    rw [hε', ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  calc ‖Λ F₀‖ = ‖Λ (F₀ - hfm.toLp f)‖ := by rw [map_sub, hzero, sub_zero]
    _ ≤ ‖Λ‖ * ‖F₀ - hfm.toLp f‖ := Λ.le_opNorm _
    _ ≤ (‖Λ‖ + 1) * (ε / (‖Λ‖ + 1)) :=
        mul_le_mul (by linarith) hnorm (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

/-- A functional on `L^p` of the strip that annihilates `ξ_s + a ξ_t + B ξ` for the compactly
supported `C¹` maps of the open strip, and at each point of an open set bumps of every field
supported as near to it as wished, is zero. -/
theorem eq_zero_of_cokernel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp' : p ≠ ∞)
    {a B : ℝ × ℝ → E →L[ℝ] E} (ha : ContDiffOn ℝ 1 a openStrip)
    (ha2 : ∀ z ∈ openStrip, ∀ x, a z (a z x) = -x) (hB : ContinuousOn B openStrip)
    {l : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ}
    (hker : ∀ ξ : ℝ × ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ openStrip →
      ∀ h : MemLp (fun z => fderiv ℝ ξ z (1, 0) + a z (fderiv ℝ ξ z (0, 1)) + B z (ξ z)) p
          (volume.restrict HeegaardFloer.strip), l (h.toLp _) = 0)
    (hpert : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ z ∈ U, ∀ v : E,
      ∃ w : ℝ × ℝ → E, ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z, ∃ ρ : ℝ × ℝ → ℝ,
        (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous (fun q => ρ q • w q) ∧
        HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
        ∀ hm : MemLp (fun q => ρ q • w q) p (volume.restrict HeegaardFloer.strip),
          l (hm.toLp _) = 0) :
    l = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℝ≥0, (q : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM with he
  set Ω : Set ℂ := e ⁻¹' openStrip with hΩdef
  have hΩ : IsOpen Ω := isOpen_openStrip.preimage e.continuous
  have hconn : IsPreconnected Ω :=
    e.toHomeomorph.isPreconnected_preimage.2 isPreconnected_openStrip
  have hmp : MeasurePreserving e.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hmem : ∀ f : continuousTests E Ω, MemLp (fun z => (f : ℂ → E) (e.symm z)) q
      (volume.restrict HeegaardFloer.strip) := fun f =>
    ((f.2.1.memLp_of_hasCompactSupport f.2.2.1).comp_measurePreserving hmp).restrict _
  let l' : continuousTests E Ω →ₗ[ℝ] ℝ :=
    { toFun := fun f => l ((hmem f).toLp _)
      map_add' := fun f g => by rw [← map_add, ← MemLp.toLp_add]; rfl
      map_smul' := fun c f => by rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]; rfl }
  have hl' : ∀ f, |l' f| ≤ ‖l‖ * (eLpNorm (f : ℂ → E) q volume).toReal := fun f => by
    refine (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (f.2.1.memLp_of_hasCompactSupport f.2.2.1).2.ne ?_
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (le_of_eq (eLpNorm_comp_measurePreserving f.2.1.aestronglyMeasurable hmp))
  have hsupp : ∀ {g : ℝ × ℝ → E} {S : Set (ℝ × ℝ)}, tsupport g ⊆ S →
      tsupport (fun y => g (e y)) ⊆ e ⁻¹' S := fun {g S} hg => by
    refine (closure_minimal (t := e ⁻¹' tsupport g) (fun y hy => subset_tsupport g hy)
      ((isClosed_tsupport g).preimage e.continuous)).trans (preimage_mono hg)
  have hzero : l' = 0 := by
    refine eq_zero_on_continuousTests (a := fun z => a (e z)) (B := fun z => B (e z)) hΩ hconn
      (ha.comp e.contDiff.contDiffOn fun z hz => hz) (fun z hz => ha2 _ hz)
      (hB.comp e.continuous.continuousOn fun z hz => hz) (by exact_mod_cast hp) (norm_nonneg l)
      hl' (fun ξ hξ hξc hξs f hf => ?_) ?_
    · set ξ' : ℝ × ℝ → E := fun z => ξ (e.symm z) with hξ'
      have hd : ∀ z v, fderiv ℝ ξ' z v = fderiv ℝ ξ (e.symm z) (e.symm v) := fun z v => by
        have h : HasFDerivAt ξ' ((fderiv ℝ ξ (e.symm z)).comp (e.symm : ℝ × ℝ →L[ℝ] ℂ)) z :=
          ((hξ.differentiable one_ne_zero) _).hasFDerivAt.comp z e.symm.hasFDerivAt
        simp [h.fderiv]
      have hs : tsupport ξ' ⊆ openStrip := fun z hz => by
        have hz' : e.symm z ∈ tsupport ξ := closure_minimal (t := e.symm ⁻¹' tsupport ξ)
          (fun y hy => subset_tsupport ξ hy) ((isClosed_tsupport ξ).preimage e.symm.continuous) hz
        simpa [hΩdef] using hξs hz'
      have hfe : (fun z => (f : ℂ → E) (e.symm z)) = fun z => fderiv ℝ ξ' z (1, 0) +
          a z (fderiv ℝ ξ' z (0, 1)) + B z (ξ' z) := funext fun z => by
        have h1 : e.symm ((1, 0) : ℝ × ℝ) = 1 := by
          simp [he, Complex.equivRealProdCLM_symm_apply]
        have h2 : e.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
          simp [he, Complex.equivRealProdCLM_symm_apply]
        rw [hd, hd, h1, h2, hf]
        simp [hξ']
      change l ((hmem f).toLp _) = 0
      rw [MemLp.toLp_congr (hmem f) (hfe ▸ hmem f) (Eventually.of_forall fun z => congrFun hfe z)]
      exact hker ξ' (hξ.comp e.symm.contDiff) (hξc.comp_homeomorph e.symm.toHomeomorph) hs _
    · obtain ⟨U, hU, hUne, hUs, hUb⟩ := hpert
      refine ⟨e ⁻¹' U, hU.preimage e.continuous, hUne.preimage e.surjective, preimage_mono hUs,
        fun z hz v => ?_⟩
      obtain ⟨w, hw, hwz, hW⟩ := hUb (e z) hz v
      refine ⟨fun y => w (e y), hw.comp e.continuous.continuousAt, hwz, fun W hWn => ?_⟩
      obtain ⟨ρ, hρ, hρz, hc, hcs, hts, h0⟩ := hW (e.symm ⁻¹' W)
        (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hWn))
      refine ⟨fun y => ρ (e y), fun y => hρ _, hρz, hc.comp e.continuous,
        hcs.comp_homeomorph e.toHomeomorph, (hsupp hts).trans fun y hy => by simpa using hy,
        fun f hf => ?_⟩
      have hfe : (fun z => (f : ℂ → E) (e.symm z)) = fun z => ρ z • w z := funext fun z => by
        simp [hf]
      change l ((hmem f).toLp _) = 0
      rw [MemLp.toLp_congr (hmem f) (hfe ▸ hmem f) (Eventually.of_forall fun z => congrFun hfe z)]
      exact h0 _
  refine eq_zero_of_openStrip_tests hp' fun g hg hgc hgs hgm => ?_
  have hmemg : (fun y => g (e y)) ∈ continuousTests E Ω :=
    ⟨hg.comp e.continuous, hgc.comp_homeomorph e.toHomeomorph, hsupp hgs⟩
  have h := LinearMap.congr_fun hzero ⟨_, hmemg⟩
  rw [MemLp.toLp_congr hgm (hmem ⟨_, hmemg⟩) (Eventually.of_forall fun z => by simp)]
  exact h

end FloerAnalysis
