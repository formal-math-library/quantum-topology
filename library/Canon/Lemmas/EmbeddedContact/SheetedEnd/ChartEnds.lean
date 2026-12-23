/-
The ends of holomorphic curves in fibred charts.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.EndWinding
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartIndex
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The ends of curves in fibred charts

Near a puncture a holomorphic curve is a half-cylinder in the coordinates of a fibred chart, so that
it is a graph over a cover of the orbit. In a section of the contact planes that is the contact part
of the first normal direction along the orbit the curve turns round the puncture as often as the
graph turns round the orbit.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_isHalfCylinder`: ends are half-cylinders.
* `EmbeddedContact.Ends.IsFibredChart.exists_end`: their windings.
-/

open Complex Filter Function Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M} {θ : ℝ}

/-- **Half-cylinders that tend to the orbit** in a fibred chart. -/
theorem IsFibredChart.exists_isHalfCylinder
    (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) {T : ℝ} (hT : T ≠ 0)
    (hr : ∀ (b : ℝ) p, Φ (p + (b, 0, 0)) = raise ((σ : ℤ) * T * b) (Φ p)) {a : ℕ} (ha : 0 < a)
    {γ : ℝ → M} {T' s₀ : ℝ} (hγ : ∀ t : ℝ, γ (T' * t) = (Φ (0, a * t, 0)).2) {v : ℝ × ℝ → ℝ × M}
    (hv : IsEndMap (turned σ (complexStructure α J)) γ T' s₀
      fun z => ((σ : ℤ) * (v z).1, (v z).2)) :
    ∃ s₁ w, IsHalfCylinder (pulledBack a K) s₁ w ∧
      ∀ z, s₁ < z.1 → v z = Φ (a * (w z).1, a * (w z).2.1, (w z).2.2) := by
  have hσ (x : ℝ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) * x) = x := unit_mul_unit_mul σ x
  have hv' (z : ℝ × ℝ) (hz : s₀ < z.1) :
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z => (v z).1) {z | s₀ < z.1} z ∧
        ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun z => (v z).2) {z | s₀ < z.1} z := by
    have h1 := hv.contMDiffOn z hz
    refine ⟨?_, h1.snd⟩
    have h2 := contDiffWithinAt_const (c := ((σ : ℤ) : ℝ)) |>.mul h1.fst.contDiffWithinAt
    exact (h2.congr (fun y _ => (hσ _).symm) (hσ _).symm).contMDiffWithinAt
  have hvX (z : ℝ × ℝ) (hz : s₀ < z.1) :
      planeDeriv v z (1, 0) + complexStructure α J (v z).2 (planeDeriv v z (0, 1)) = 0 := by
    let F : ℝ × Space →L[ℝ] ℝ × Space :=
      (((σ : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ Space)
    have hF (u : ℝ × Space) : F (F u) = u := Prod.ext (hσ u.1) rfl
    have h1 := (((hv' z hz).1.contDiffWithinAt.contDiffAt ((isOpen_lt continuous_const
      continuous_fst).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_mul ((σ : ℤ) : ℝ)
    have h2 (e : ℝ × ℝ) : planeDeriv (fun z => ((σ : ℤ) * (v z).1, (v z).2)) z e =
        F (planeDeriv v z e) := Prod.ext (DFunLike.congr_fun h1.fderiv e) rfl
    have h3 := congrArg F (hv.holomorphic z hz)
    rw [h2, h2, map_add, map_zero, hF] at h3
    have h4 (u : ℝ × Space) (x : M) : F (turned σ (complexStructure α J) x (F u)) =
        complexStructure α J x u := (hF _).trans (congrArg (complexStructure α J x) (hF u))
    rwa [h4] at h3
  have hv1 (s t : ℝ) (hs : s₀ < s) : v (s, t + 1) = v (s, t) := by
    have h1 := Prod.ext_iff.1 (hv.map_add_one s t hs)
    exact Prod.ext ((hσ _).symm.trans ((congrArg (((σ : ℤ) : ℝ) * ·) h1.1).trans (hσ _))) h1.2
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hT
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q => (Φ (0, q)).2 :=
    contMDiff_snd.comp (hΦ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff)
  have hper (p : ℝ × ℂ) : Φ (0, a * (p.1 + 1), p.2) = Φ (0, a * p.1, p.2) := by
    have h1 := Periodic.zsmul hΦ.map_add_one (a : ℤ) (0, a * p.1, p.2)
    simpa [mul_add] using h1
  have hb (θ : ℝ) : Bijective (modelDeriv (fun q : ℝ × ℂ => (Φ (0, a * q.1, q.2)).2) (θ, 0)) := by
    have h1 : ⇑(modelDeriv (fun q : ℝ × ℂ => (Φ (0, a * q.1, q.2)).2) (θ, 0)) =
        modelDeriv (fun q => (Φ (0, q)).2) (a * θ, 0) ∘ Prod.map (a * ·) id :=
      funext fun v => mfderiv_comp_stretch hΨ a (θ, 0) v
    rw [h1]
    exact (hΦ.bijective_modelDeriv hr hc (by simp)).comp
      ((mulLeft_bijective₀ _ ha0).prodMap bijective_id)
  have hW (W : Set (M × M)) (hW : W ∈ 𝓝ˢ (diagonal M)) :
      ∀ᶠ s in atTop, ∀ t : ℝ, ((v (s, t)).2, (Φ (0, a * t, 0)).2) ∈ W :=
    (hv.tendsto W hW).mono fun s hs t => by
      have h1 := hs t
      rwa [hγ] at h1
  obtain ⟨s₁, hs₁, p, hp, hpv, hp1, hp0⟩ := exists_tubeLift
    (hΨ.comp (f := fun q : ℝ × ℂ => (a * q.1, q.2)) (ContDiff.contMDiff (by fun_prop)))
    (fun θ w => congrArg Prod.snd (hper (θ, w))) hb (P := fun w => ‖w‖ < 1)
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun w hw =>
      mem_ball_zero_iff.1 hw) (v := fun z => (v z).2) (fun z hz => (hv' z hz).2)
    (fun s t hs => congrArg Prod.snd (hv1 s t hs)) hW
  have hU : IsOpen {z : ℝ × ℝ | s₁ < z.1} := isOpen_lt continuous_const continuous_fst
  let w (z : ℝ × ℝ) : ℝ × ℝ × ℂ :=
    ((a * ((σ : ℤ) * T))⁻¹ * ((v z).1 - (Φ (0, a * (p z).1, (p z).2)).1), p z)
  have hvw (z : ℝ × ℝ) (hz : s₁ < z.1) : v z = Φ (stretch a (w z)) := by
    have h1 := hr (a * (w z).1) (0, a * (p z).1, (p z).2)
    have h2 : (0, a * (p z).1, (p z).2) + (a * (w z).1, 0, 0) = stretch a (w z) := by
      simp [stretch_apply, w]
    rw [← h2, h1]
    refine Prod.ext ?_ (hpv z hz).2.symm
    simp only [raise, w]
    field_simp
    exact le_antisymm (sub_le_iff_le_add'.1 le_rfl) (le_sub_iff_add_le'.1 le_rfl)
  have hw : ContDiffOn ℝ ∞ w {z | s₁ < z.1} := by
    have h1 : ContDiffOn ℝ ∞ (fun z => (v z).1) {z | s₁ < z.1} :=
      contMDiffOn_iff_contDiffOn.1 fun z hz => (hv' z (hs₁.trans hz)).1.mono
        fun y hy => hs₁.trans hy
    have h2 : ContDiff ℝ ∞ fun q => (Φ (0, q)).1 :=
      (contMDiff_fst.comp (hΦ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff)).contDiff
    exact (contDiffOn_const.mul (h1.sub (h2.comp_contDiffOn
      ((contDiffOn_const.mul hp.fst).prodMk hp.snd)))).prodMk hp
  refine ⟨s₁, w, ⟨hw, fun z hz => ?_, fun s t hs => ?_, ?_⟩, hvw⟩
  · have h1 := ((hw.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 (e : ℝ × ℝ) : planeDeriv v z e =
        chartDeriv Φ (stretch a (w z)) (stretch a (fderiv ℝ w z e)) := by
      have h3 : v =ᶠ[𝓝 z] fun y => Φ (stretch a (w y)) := eventually_of_mem (hU.mem_nhds hz) hvw
      have h4 := (stretch a).hasFDerivAt.comp z h1
      have h5 : Differentiable ℝ fun p => (Φ p).1 :=
        (contMDiff_fst.comp hΦ.contMDiff).contDiff.differentiable (by simp)
      have h6 := ((h5 _).hasFDerivAt.comp z h4).congr_of_eventuallyEq (h3.fun_comp Prod.fst)
      have h7 := ((((contMDiff_snd.comp hΦ.contMDiff).mdifferentiable (by simp) _).hasMFDerivAt.comp
        z h4.hasMFDerivAt)).congr_of_eventuallyEq (h3.fun_comp Prod.snd)
      exact Prod.ext (DFunLike.congr_fun h6.fderiv e) (DFunLike.congr_fun h7.mfderiv e)
    have h3 := DFunLike.congr_fun (hΦ.chartDeriv_comp (stretch a (w z)) (hpv z hz).1)
      (stretch a (fderiv ℝ w z (0, 1)))
    have h4 := hvX z (hs₁.trans hz)
    rw [h2, h2, hvw z hz] at h4
    have h5 := hΦ.injective_chartDeriv (stretch a (w z)) (hpv z hz).1
      (((map_add _ _ _).trans ((congrArg (_ + ·) h3).trans h4)).trans (map_zero _).symm)
    have h6 := congrArg (stretch (a : ℝ)⁻¹) h5
    rw [map_add, map_zero, stretch_inv_stretch ha0] at h6
    rw [pulledBack_apply, Int.cast_natCast]
    exact h6
  · refine Prod.ext ?_ (hp1 s t hs)
    have h1 : Φ (0, a * (p (s, t + 1)).1, (p (s, t + 1)).2) =
        Φ (0, a * (p (s, t)).1, (p (s, t)).2) := by
      rw [hp1 s t hs, ← hper (p (s, t))]
      simp
    simp only [w, h1, hv1 s t (hs₁.trans hs), Prod.fst_add, add_zero]
  · exact hp0.congr fun z => Prod.ext (by rfl) (sub_zero (p z).2)

/-- **An end of a curve** in a fibred chart, and its winding in a section of the contact planes that
is the contact part of the first normal direction along the orbit. -/
theorem IsFibredChart.exists_end [CompactSpace M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ) {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hΨψ : ∀ θ : ℝ, ∃ a : ℝ, modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) (0, 1) =
      (show EuclideanSpace ℝ (Fin 3) from ψ (Φ (0, θ, 0)).2) + a • reebVector α (Φ (0, θ, 0)).2)
    {u : Parametrisation M} (hu : u.IsCurve α J) {z : u.Domain} {a : ℕ} (he : u.IsEnd α z σ C a) :
    ∃ (g : ℝ × ℝ → ℂ) (s₁ t₀ : ℝ) (w : ℝ × ℝ → ℝ × ℝ × ℂ),
      IsHalfCylinder (pulledBack a K) s₁ w ∧ IsSheet w g ∧
      (∀ x : ℝ × ℝ, s₁ < x.1 →
        u.map (u.endPoint z 1 (Real.exp (-(2 * Real.pi * x.1)), x.2 + t₀)) =
          Φ (a * (w x).1, a * (w x).2.1, (w x).2.2)) ∧
      ∀ k : ℤ, (∀ᶠ s in atTop, HasWinding (fun t => g (s, t)) 1 k) →
        HasEndWinding α J ψ u z k := by
  obtain ⟨γ, T, hγ, hC, h0, hr⟩ := hΦ.exists_isReebOrbit
  obtain ⟨-, hu1, -, hu2, hu3, hu4, -⟩ := id hu
  obtain ⟨s₀, t₀, hv⟩ := exists_isEndMap hα hJ hu3 hu4 he hγ hC
  obtain ⟨s₁, w, hw, hvw⟩ := hΦ.exists_isHalfCylinder hγ.1.ne' hr he.1 (fun t => by
    rw [h0]
    congr 1
    ring) hv
  have hK := isTubeStructure_pulledBack hΦ.toIsTubeStructure
    (Nat.cast_ne_zero.2 he.1.ne' : (a : ℤ) ≠ 0)
  have hi := hΦ.isNondegenerateTube hα hn a a he.1 le_rfl hK.isSymmetricLoop
  obtain ⟨g, hg, -⟩ := hw.exists_isSheet hK hi
  refine ⟨g, s₁, t₀, w, hw, hg, hvw, fun k hk => ?_⟩
  have hg0 : ¬ g =ᶠ[comap Prod.fst atTop] 0 := fun h => by
    obtain ⟨s, h1, h2⟩ := (hk.and (eventually_comap.1 h)).exists
    exact h1.1 0 (h2 (s, 0) rfl)
  have hΨu (x : ℝ × ℝ) (hx : s₁ < x.1) :
      (u.map (u.endPoint z 1 (Real.exp (-(2 * Real.pi * x.1)), x.2 + t₀))).2 =
        (Φ (0, (a : ℤ) * (w x).2.1, (w x).2.2)).2 := by
    have h1 := congrArg Prod.snd (hr (a * (w x).1) (0, a * (w x).2.1, (w x).2.2))
    rw [hvw x hx, Int.cast_natCast]
    simpa [raise] using h1
  obtain ⟨-, -, n, -, -, -, -, h1, h2⟩ := (hΦ.isNormalPart hα hJ hψ hψα hΨψ).exists_eigenvector
    hΦ.toIsTubeStructure (contMDiff_snd.comp (hΦ.contMDiff.comp
      (contDiff_prodMk_right (0 : ℝ)).contMDiff)) hK hi hw hg hΨu hg0
  obtain ⟨s, h3, h4⟩ := (hk.and h2).exists
  rwa [h3.unique h4]

end EmbeddedContact.Ends
