/-
A section of the contact planes that fits a fibred chart.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.TubeFrame
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartFlow
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartOrbit

/-!
# Sections of the contact planes for fibred charts

In coordinates near a closed orbit in which the planes across it are complex lines, the first normal
direction has a part in the contact planes. There is a section of the contact planes that is this
part along the orbit.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_contactField`: the section.
* `EmbeddedContact.Ends.IsFibredChart.isNormalPart`: it reads the part of vectors across the orbit.
-/

open Complex Filter Function Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ)
include hΦ

/-- Points of the manifold near the orbit have one pair of coordinates up to an integer. -/
theorem IsFibredChart.exists_eq_add_intCast {p p' : ℝ × ℂ} (hp : ‖p.2‖ < 1) (hp' : ‖p'.2‖ < 1)
    (h : (Φ (0, p)).2 = (Φ (0, p')).2) : ∃ k : ℤ, p' = p + ((k : ℝ), 0) := by
  obtain ⟨s, hs⟩ := hΦ.exists_translate (0, p) (Φ (0, p')).1
  obtain ⟨k, hk⟩ := hΦ.exists_eq_add (s, p) (0, p') hp hp' (hs.trans (Prod.ext rfl h))
  exact ⟨k, congrArg Prod.snd hk⟩

/-- The first normal direction along the orbit extends to a vector field. -/
theorem IsFibredChart.exists_vectorField [T2Space M] [SigmaCompactSpace M] (hC : IsClosed C) :
    ∃ V : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) ∧
        ∀ θ : ℝ, (show EuclideanSpace ℝ (Fin 3) from V (Φ (0, θ, 0)).2) =
          modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) (0, 1) := by
  obtain ⟨γ, T, hγ, rfl, h0, hr⟩ := hΦ.exists_isReebOrbit
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hγ.1.ne'
  set Ψ : ℝ × ℂ → M := fun q => (Φ (0, q)).2 with hΨ'
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ :=
    contMDiff_snd.comp (hΦ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff)
  have hΨγ (θ : ℝ) : Ψ (θ, 0) = γ ((σ : ℤ) * T * θ) := congrArg Prod.snd (h0 0 θ)
  let t (x : M) : Set (TangentSpace (𝓡 3) x) :=
    {v | ∀ θ : ℝ, Ψ (θ, 0) = x →
      (show EuclideanSpace ℝ (Fin 3) from v) = modelDeriv Ψ (θ, 0) (0, 1)}
  have ht (x : M) : Convex ℝ (t x) := fun v hv w hw a b _ _ hab θ hθ => by
    refine (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) => a • v + b • w) (hv θ hθ)
      (hw θ hθ)).trans ?_
    rw [← add_smul, hab, one_smul]
  suffices h : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ V : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) U ∧
        ∀ y ∈ U, V y ∈ t y by
    obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
      (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _) t ht h
    exact ⟨V, V.contMDiff, fun θ => hV _ θ rfl⟩
  intro x₀
  by_cases hx : x₀ ∈ range γ
  · obtain ⟨τ, rfl⟩ := hx
    have hτ : Ψ (τ / ((σ : ℤ) * T), 0) = γ τ := by rw [hΨγ, mul_div_cancel₀ _ hc]
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ (τ / ((σ : ℤ) * T), 0) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hΨ.contMDiffAt)
        (hΦ.bijective_modelDeriv hr hc (by simp))
    set E := hloc.localInverse
    have h1 : E (γ τ) = (τ / ((σ : ℤ) * T), 0) := by
      rw [← hτ]
      exact hloc.localInverse_left_inv hloc.localInverse_mem_target
    have h2 : E.source ∈ 𝓝 (γ τ) := hτ ▸ E.open_source.mem_nhds hloc.localInverse_mem_source
    refine ⟨E.source ∩ {y | ‖(E y).2‖ < 1}, Filter.inter_mem h2 ?_,
      fun y => modelDeriv Ψ (E y) (0, 1), ?_, fun y hy θ hθ => ?_⟩
    · refine (hloc.localInverse_contMDiffOn.continuousOn.continuousAt h2).snd.norm.eventually_lt
        continuousAt_const ?_
      rw [h1]
      simp
    · have h3 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent ∞ fun p : ℝ × ℂ =>
          (⟨p, (0, 1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      refine (((hΨ.contMDiff_tangentMap (m := ∞) (by simp)).comp h3).comp_contMDiffOn
        (hloc.localInverse_contMDiffOn.mono inter_subset_left)).congr fun y hy => ?_
      exact congrArg (fun x => (⟨x, modelDeriv Ψ (E y) (0, 1)⟩ : TangentBundle (𝓡 3) M))
        (hloc.localInverse_right_inv hy.1).symm
    · obtain ⟨k, hk⟩ := hΦ.exists_eq_add_intCast (p := (θ, 0)) (p' := E y) (by simp) hy.2
        (hθ.trans (hloc.localInverse_right_inv hy.1).symm)
      change modelDeriv Ψ (E y) (0, 1) = _
      rw [hk, hΦ.modelDeriv_add_intCast]
  · refine ⟨(range γ)ᶜ, hC.isOpen_compl.mem_nhds hx, fun _ => 0,
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))).contMDiffOn, fun y hy θ hθ => ?_⟩
    exact absurd ⟨_, (hΨγ θ).symm.trans hθ⟩ hy

/-- **A section of the contact planes** that is the contact part of the first normal direction along
the orbit. -/
theorem IsFibredChart.exists_contactField [T2Space M] [SigmaCompactSpace M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hC : IsClosed C) :
    ∃ ψ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, α x (fun _ => ψ x) = 0) ∧ ∀ θ : ℝ, ∃ a : ℝ,
          modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) (0, 1) =
            (show EuclideanSpace ℝ (Fin 3) from ψ (Φ (0, θ, 0)).2) +
              a • reebVector α (Φ (0, θ, 0)).2 := by
  obtain ⟨V, hV, hVΨ⟩ := hΦ.exists_vectorField hC
  have hS := isStableStructure_of_isContactForm hα hJ
  refine ⟨fun x => -J x (J x (V x)), (hS.contMDiff_complex (hS.contMDiff_complex hV)).neg_section,
    fun x => ?_, fun θ => ?_⟩
  · let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := contactCovector α x
    refine (contactCovector_apply x _).symm.trans ((A.map_neg _).trans ?_)
    rw [neg_eq_zero]
    exact (contactCovector_apply x _).trans (hS.form_complex x _)
  · rw [← hVΨ]
    set y := (Φ (0, θ, 0)).2
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := contactCovector α y
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J y
    let v : EuclideanSpace ℝ (Fin 3) := V y
    have h1 : L (reebVector α y) = 0 := hS.complex_field y
    have h2 : A (v - A v • reebVector α y) = 0 := by
      rw [map_sub, map_smul, (contactCovector_apply y _).trans (hS.form_field y)]
      simp
    have h3 : L (L (v - A v • reebVector α y)) = -(v - A v • reebVector α y) :=
      hS.complex_complex y _ ((contactCovector_apply y _).symm.trans h2)
    rw [map_sub, map_smul, h1, smul_zero, sub_zero] at h3
    refine ⟨A v, ?_⟩
    change v = -L (L v) + A v • reebVector α y
    rw [h3]
    abel

/-- **The section reads the part of vectors across the orbit.** -/
theorem IsFibredChart.isNormalPart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hΨψ : ∀ θ : ℝ, ∃ a : ℝ, modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) (0, 1) =
      (show EuclideanSpace ℝ (Fin 3) from ψ (Φ (0, θ, 0)).2) +
        a • reebVector α (Φ (0, θ, 0)).2) :
    IsNormalPart K (tubeCoord α J ψ fun q => (Φ (0, q)).2) := by
  obtain ⟨γ, T, hγ, -, -, hr⟩ := hΦ.exists_isReebOrbit
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hγ.1.ne'
  refine isNormalPart_tubeCoord hα hJ hψ hψα hΦ.toIsTubeStructure
    (contMDiff_snd.comp (hΦ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff))
    (fun θ w => ⟨?_, ?_⟩) (fun θ => (hΦ.bijective_modelDeriv hr hc (by simp)).1) ?_ fun θ => ?_
  · simpa using congrArg Prod.snd (hΦ.map_add_one (0, θ, w))
  · simpa using hΦ.modelDeriv_add_intCast (θ, w) 1
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw θ v
    have h1 := DFunLike.congr_fun (hΦ.chartDeriv_comp (0, θ, w) (mem_ball_zero_iff.1 hw)) v
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [chartDeriv_apply hΦ.contMDiff hr, chartDeriv_apply hΦ.contMDiff hr] at h1
    exact ⟨_, congrArg Prod.snd h1⟩
  · obtain ⟨a, ha⟩ := hΨψ θ
    exact ⟨1, a, one_pos, by rw [one_smul, ha]⟩

end EmbeddedContact.Ends
