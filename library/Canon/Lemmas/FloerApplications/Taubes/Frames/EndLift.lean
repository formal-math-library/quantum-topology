/-
Holomorphic curves near their punctures, in coordinates near the orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Convergence
import Canon.Lemmas.EmbeddedContact.Ends.CurveEnds
import Canon.Lemmas.EmbeddedContact.Ends.Nondegenerate
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.EmbeddedContact.Ends.TubeTurned
import Canon.Lemmas.EmbeddedContact.Stable.Contact
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalCoefficient
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates

/-!
# Curves near their punctures

A holomorphic curve in the symplectisation is close to the cylinder over a closed orbit near each
of its punctures, with its derivatives.

## Main definitions

* `FarFloer.Taubes.IsEndLift v p s θ T Ψ K U R`: the map `U` is the curve in the coordinates of the
  end and of the orbit.

## Main results

* `FarFloer.Taubes.exists_isEndLift`: these maps exist.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u}

/-- Near the puncture `p` the curve `v` is the map `U` in the coordinate `S + i t` of the end and
the coordinates `(a, q) ↦ (T a, Ψ q)` near an orbit, in which the almost complex structure is `K`.
It converges to a translate of `(S, t + θ, 0)`. -/
structure IsEndLift (v : Parametrisation M) (p : v.Domain) (s : ℤˣ) (θ T : ℝ) (Ψ : ℝ × ℂ → M)
    (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (U : ℂ → ℝ × ℝ × ℂ) (R : ℝ) : Prop where
  map_endMap {ζ : ℂ} : R < s * ζ.re → v.map (endMap v p s ζ) = (T * (U ζ).1, Ψ (U ζ).2)
  contDiffOn : ContDiffOn ℝ ∞ U {ζ | R < s * ζ.re}
  holomorphic {ζ : ℂ} : R < s * ζ.re → fderiv ℝ U ζ 1 + K (U ζ).2 (fderiv ℝ U ζ I) = 0
  exists_tendsto : ∃ a₀ : ℝ, Tendsto (fun ζ : ℂ => U ζ - (ζ.re + a₀, ζ.im + θ, 0))
    (comap (fun ζ : ℂ => (s : ℤ) * ζ.re) atTop) (𝓝 0)
  tendsto_fderiv : Tendsto (fderiv ℝ U) (comap (fun ζ : ℂ => (s : ℤ) * ζ.re) atTop)
    (𝓝 cylinderMap)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {p : v.Domain} {s : ℤˣ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the curve near a puncture. -/
theorem IsEndLift.curveDeriv_endMap {θ T R : ℝ} {Ψ : ℝ × ℂ → M}
    {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {U : ℂ → ℝ × ℝ × ℂ} {ζ d : ℂ}
    (hU : IsEndLift v p s θ T Ψ K U R)
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map (endMap v p s ζ))
    (hE : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (endMap v p s) ζ (d • ContinuousLinearMap.id ℝ ℂ))
    (hR : R < s * ζ.re) (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (w : ℂ) :
    curveDeriv v (endMap v p s ζ) (d * w) = Ends.tubeDeriv T Ψ (U ζ).2 (fderiv ℝ U ζ w) := by
  have hΩ : IsOpen {ζ : ℂ | R < s * ζ.re} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_re)
  have hUd : HasFDerivAt U (fderiv ℝ U ζ) ζ :=
    ((hU.contDiffOn.contDiffAt (hΩ.mem_nhds hR)).differentiableAt (by simp)).hasFDerivAt
  have h0 : ∀ᶠ ζ' in 𝓝 ζ, v.map (endMap v p s ζ') = (T * (U ζ').1, Ψ (U ζ').2) := by
    filter_upwards [hΩ.mem_nhds hR] with ζ' h1
    exact hU.map_endMap h1
  have h1 := hv.fst.hasMFDerivAt.comp ζ hE
  have h2 := hv.snd.hasMFDerivAt.comp ζ hE
  have h3 := (hUd.fst.const_mul T).hasMFDerivAt.congr_of_eventuallyEq
    (h0.mono fun ζ' h => congrArg Prod.fst h)
  have h4 := (HasMFDerivAt.comp ζ (g := Ψ) (f := fun ζ' => (U ζ').2)
    (hΨ.mdifferentiable (by simp) (U ζ).2).hasMFDerivAt hUd.snd.hasMFDerivAt).congr_of_eventuallyEq
      (h0.mono fun ζ' h => congrArg Prod.snd h)
  exact Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (hasMFDerivAt_unique h1 h3))
    (congrArg (fun L : ℂ →L[ℝ] Space => L w) (hasMFDerivAt_unique h2 h4))

/-- **Curves near their punctures** in the coordinates near an orbit. -/
theorem exists_isEndLift [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J) {γ : ℝ → M} {T θ : ℝ} (hT : 0 < T)
    (hγ : IsReebTrajectory α γ) {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hK : Ends.IsTube (complexStructure α J) γ T Ψ K)
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v.map (v.endPoint p s (r, t))).2, γ (T * (t + θ))) ∈ W) :
    ∃ U R, IsEndLift v p s θ T Ψ K U R := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have hs : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  obtain ⟨s₀, h0⟩ := Ends.exists_isEndMap_of_tendsto hα hJ hv.2.2.2.2.1 hv.2.2.2.2.2.1
    (p := p) (σ := s) (γ := γ) (T := T) (t₀ := -((s : ℤ) * θ)) fun W hWd =>
      (hW W hWd).mono fun r hr t => by
        have h := hr ((s : ℤ) * (t + -((s : ℤ) * θ)))
        have h1 : (s : ℤ) * (t + -((s : ℤ) * θ)) + θ = (s : ℤ) * t := by
          linear_combination -θ * hs
        rwa [h1, mul_left_comm] at h
  obtain ⟨s₁, w, hw, hwv⟩ := (hK.turned s).exists_isHalfCylinder hT h0
  have hK' := Ends.isTubeStructure_pulledBack hK.isTubeStructure s.ne_zero
  obtain ⟨δ, hδ, a₀, hd⟩ := hw.exists_hasDecay hK' (Ends.injective_loopOperator_turned s
    (fun t => Ends.normalTerm_pulledBack hK.isTubeStructure s t)
    hK.isTubeStructure.isSymmetricLoop _ (Ends.injective_loopOperator hα hn hT hγ hK))
  -- the coordinates of the end
  let L : ℂ →L[ℝ] ℝ × ℝ := (((s : ℤ) : ℝ) • reCLM).prod (((s : ℤ) : ℝ) • imCLM)
  let A (ζ : ℂ) : ℝ × ℝ := L ζ + (0, (s : ℤ) * θ)
  have hA (ζ : ℂ) : A ζ = ((s : ℤ) * ζ.re, (s : ℤ) * (ζ.im + θ)) := by
    simp [A, L, mul_add]
  have hAd (ζ : ℂ) : HasFDerivAt A L ζ := L.hasFDerivAt.add_const _
  have hAt : Tendsto A (comap (fun ζ : ℂ => (s : ℤ) * ζ.re) atTop) (comap Prod.fst atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun ζ => by simp [hA])
  let U (ζ : ℂ) : ℝ × ℝ × ℂ := Ends.stretch (s : ℤ) (w (A ζ))
  have hUd {ζ : ℂ} (hζ : s₁ < (A ζ).1) :
      HasFDerivAt U ((Ends.stretch (s : ℤ)).comp ((fderiv ℝ w (A ζ)).comp L)) ζ :=
    (Ends.stretch (s : ℤ)).hasFDerivAt.comp ζ (((hw.contDiffOn.contDiffAt
      ((Ends.isOpen_lt_fst s₁).mem_nhds hζ)).differentiableAt (by simp)).hasFDerivAt.comp ζ (hAd ζ))
  have hsi : (((s : ℤ) : ℝ))⁻¹ = (s : ℤ) := inv_eq_of_mul_eq_one_left hs
  refine ⟨U, s₁, ⟨fun {ζ} hζ => ?_, ?_, fun {ζ} hζ => ?_, ⟨(s : ℤ) * a₀, ?_⟩, ?_⟩⟩
  · have h1 : v.endPoint p 1 (Real.exp (-(2 * Real.pi * (A ζ).1)), (A ζ).2 + -((s : ℤ) * θ)) =
        endMap v p s ζ := by
      have h2 : (A ζ).2 + -((s : ℤ) * θ) = (s : ℤ) * ζ.im := by
        rw [hA]
        ring
      rw [h2, hA, endMap]
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp
      · rw [Parametrisation.endPoint_neg]
        simp
    have h2 := hwv (A ζ) (by simpa [hA] using hζ)
    dsimp only at h2
    rw [h1] at h2
    have h3 : (s : ℤ) * ((s : ℤ) * (v.map (endMap v p s ζ)).1) = (s : ℤ) * (T * (w (A ζ)).1) :=
      congrArg (fun q : ℝ × M => (s : ℤ) * q.1) h2
    rw [← mul_assoc, hs, one_mul, mul_left_comm] at h3
    exact Prod.ext h3 (show _ = Ψ ((s : ℤ) * (w (A ζ)).2.1, (w (A ζ)).2.2) from
      congrArg Prod.snd h2)
  · exact (Ends.stretch (s : ℤ)).contDiff.comp_contDiffOn (hw.contDiffOn.comp
      (L.contDiff.add contDiff_const).contDiffOn fun ζ hζ => by
        change s₁ < (A ζ).1
        simpa [hA] using hζ)
  · have hζ' : s₁ < (A ζ).1 := by simpa [hA] using hζ
    have h1 := hw.holomorphic (A ζ) hζ'
    rw [Ends.pulledBack_apply, hsi] at h1
    have h2 : L 1 = ((s : ℤ) : ℝ) • (1, 0) := by simp [L]
    have h3 : L I = ((s : ℤ) : ℝ) • (0, 1) := by simp [L]
    rw [(hUd hζ').fderiv]
    have h4 := congrArg (fun x => ((s : ℤ) : ℝ) • Ends.stretch (s : ℤ) x) h1
    have h5 (x : ℝ × ℝ × ℂ) : Ends.stretch (s : ℤ) (Ends.stretch (s : ℤ) x) = x := by
      simpa [hsi] using Ends.stretch_stretch_inv (c := ((s : ℤ) : ℝ)) (by simp) x
    simp only [map_add, h5, smul_add, map_zero, smul_zero] at h4
    simp only [ContinuousLinearMap.comp_apply, h2, h3, map_smul]
    exact h4
  · refine (((Ends.stretch (s : ℤ)).continuous.tendsto' 0 0 (map_zero _)).comp
      ((hd.tendsto hδ).comp hAt)).congr fun ζ => ?_
    have h1 : Ends.stretch (s : ℤ) ((A ζ).1 + a₀, (A ζ).2, 0) =
        (ζ.re + (s : ℤ) * a₀, ζ.im + θ, 0) := by
      rw [Ends.stretch_apply, hA]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · linear_combination ζ.re * hs
      · linear_combination (ζ.im + θ) * hs
    rw [← h1]
    exact map_sub _ _ _
  · let D : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
    have h1 : Tendsto (fderiv ℝ w) (comap Prod.fst atTop) (𝓝 D) := by
      have h2 := (hd.fderiv.tendsto hδ).add_const D
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [Ends.eventually_lt_fst s₁] with z hz
      have h3 := ((hw.contDiffOn.contDiffAt ((Ends.isOpen_lt_fst s₁).mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
      have h4 : HasFDerivAt (fun z : ℝ × ℝ => ((z.1 + a₀, z.2, 0) : ℝ × ℝ × ℂ)) D z :=
        (hasFDerivAt_fst.add_const a₀).prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const 0 z))
      rw [(h3.fun_sub h4).fderiv, sub_add_cancel]
    have h2 : (Ends.stretch (s : ℤ)).comp (D.comp L) = cylinderMap := by
      ext ζ <;> simp [Ends.stretch_apply, D, L, cylinderMap, ← mul_assoc, hs]
    have h3 : Continuous fun E : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ => (Ends.stretch (s : ℤ)).comp (E.comp L) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    refine ((h3.tendsto' D _ h2).comp (h1.comp hAt)).congr' ?_
    filter_upwards [hAt.eventually (Ends.eventually_lt_fst s₁)] with ζ hζ
    exact (hUd hζ).fderiv.symm

/-- **Curves near their ends** in coordinates near the orbit. -/
theorem exists_isTube_isEndLift [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J) {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {C : Set M} {m : ℕ} (hp : v.IsEnd α p s C m)
    (hC : IsFrameOn α ψ C) : ∃ (γ : ℝ → M) (T θ : ℝ) (Ψ : ℝ × ℂ → M)
      (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (U : ℂ → ℝ × ℝ × ℂ) (R : ℝ), range γ = C ∧
      0 < T ∧ Ends.IsTube (complexStructure α J) γ T Ψ K ∧ IsEndLift v p s θ T Ψ K U R := by
  obtain ⟨hm, γ, T, c, hγ, rfl, -, hW⟩ := hp
  have hT : 0 < m * T := mul_pos (Nat.cast_pos.2 hm) hγ.1
  have hγR : IsMIntegralCurve (I := 𝓡 3) γ (reebVector α) := by
    have h1 : reebVector α = Reeb.field hα :=
      funext fun x => Reeb.eq_field hα (isReebVector_reebVector hα x)
    exact h1 ▸ Reeb.isMIntegralCurve_field hα hγ.2.1
  obtain ⟨Ψ, K, hK, -⟩ := Ends.exists_isTube (isStableStructure_of_isContactForm hα hJ) hT hγR
    (hγ.2.2.1.nat_mul m) hψ hψα fun t => (hC _ (mem_range_self t)).2
  obtain ⟨U, R, hU⟩ := exists_isEndLift hα hn hJ hv (p := p) (s := s) (θ := c / (m * T)) hT hγ.2.1
    hK fun W hWd => (hW W hWd).mono fun r hr t => by
      have h1 : m * T * (t + c / (m * T)) = c + m * T * t := by
        rw [mul_add, mul_div_cancel₀ _ hT.ne', add_comm]
      rw [h1]
      exact hr t
  exact ⟨γ, m * T, _, Ψ, K, U, R, rfl, hT, hK, hU⟩

end FarFloer.Taubes
