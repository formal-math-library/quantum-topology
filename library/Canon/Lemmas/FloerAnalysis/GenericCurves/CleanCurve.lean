/-
The curves of clean discs in the symmetric product are immersed.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LocalPoly
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Clean curves

The curve of a disc in the symmetric product consists of the points of its tuples. Locally it is the
zero set of a holomorphic function, so it is immersed where the derivative of this function is not
zero.

## Main results

* `FloerAnalysis.GenericCurves.IsCleanAt.exists_immersion`: the curve is a small immersed disc near
  each of its points.
-/

open Complex Filter Metric Set Topology HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The zeros of a holomorphic function of two variables are a smooth curve near points where its
derivative is not zero. -/
theorem exists_zero_curve {F : ℂ × ℂ → ℂ} {a : ℂ × ℂ} (hF : ContDiffAt ℂ ω F a) (h₀ : F a = 0)
    (h : fderiv ℂ F a ≠ 0) : ∃ γ : ℂ → ℂ × ℂ, γ 0 = a ∧ ContDiffAt ℂ ω γ 0 ∧ deriv γ 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, F (γ t) = 0) ∧ ∀ r > 0, ∀ᶠ q in 𝓝 a, F q = 0 → ∃ t, ‖t‖ < r ∧ γ t = q := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ × ℂ →L[ℂ] ℂ, ∀ v, fderiv ℂ F a v = 0 → ℓ v = 0 → v = 0 := by
    by_cases h₁ : fderiv ℂ F a (1, 0) = 0
    · refine ⟨.fst ℂ ℂ ℂ, fun v hv hv₁ => Prod.ext hv₁ (by_contra fun hv₂ => h ?_)⟩
      have h₂ : fderiv ℂ F a (0, 1) = 0 := by
        have : v = v.2 • ((0 : ℂ), (1 : ℂ)) := Prod.ext (by simpa using hv₁) (by simp)
        rw [this, map_smul, smul_eq_zero] at hv
        exact hv.resolve_left hv₂
      refine ContinuousLinearMap.ext fun w => ?_
      have : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := Prod.ext (by simp) (by simp)
      rw [this, map_add, map_smul, map_smul, h₁, h₂]
      simp
    · refine ⟨.snd ℂ ℂ ℂ, fun v hv hv₂ => Prod.ext (by_contra fun hv₁ => h₁ ?_) hv₂⟩
      have : v = v.1 • ((1 : ℂ), (0 : ℂ)) := Prod.ext (by simp) (by simpa using hv₂)
      rw [this, map_smul, smul_eq_zero] at hv
      exact hv.resolve_left hv₁
  let L : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ := (LinearEquiv.ofInjectiveEndo ((fderiv ℂ F a).prod ℓ : _ →L[ℂ] _)
    ((injective_iff_map_eq_zero _).2 fun v hv => hℓ v (congrArg Prod.fst hv)
      (congrArg Prod.snd hv))).toContinuousLinearEquiv
  have hG : ContDiffAt ℂ ω (fun q => (F q, ℓ q)) a := hF.prodMk ℓ.contDiff.contDiffAt
  have hL : HasFDerivAt (fun q => (F q, ℓ q)) (L : ℂ × ℂ →L[ℂ] ℂ × ℂ) a :=
    ((hF.differentiableAt (by simp)).hasFDerivAt.prodMk ℓ.hasFDerivAt)
  let e := ContDiffAt.toOpenPartialHomeomorph _ hG hL (by simp)
  have hea : a ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hG hL (by simp)
  have hea' : e a = (0, ℓ a) := Prod.ext h₀ rfl
  have hg : ContDiffAt ℂ ω (fun t : ℂ => ((0 : ℂ), ℓ a + t)) 0 :=
    contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id)
  have hg₀ : ((0 : ℂ), ℓ a + 0) = e a := by rw [add_zero, hea']
  have he : ContDiffAt ℂ ω e.symm (e a) :=
    e.contDiffAt_symm (e.map_source hea) (by rwa [e.left_inv hea]) (by rwa [e.left_inv hea])
  have hγ : ContDiffAt ℂ ω (fun t => e.symm (0, ℓ a + t)) 0 := (hg₀ ▸ he).comp (0 : ℂ) hg
  have ht : ∀ᶠ t : ℂ in 𝓝 0, ((0 : ℂ), ℓ a + t) ∈ e.target := hg.continuousAt.eventually_mem
    (e.open_target.mem_nhds (by rw [hg₀]; exact e.map_source hea))
  have hr : ∀ᶠ t : ℂ in 𝓝 0, e (e.symm (0, ℓ a + t)) = (0, ℓ a + t) :=
    ht.mono fun t ht => e.right_inv ht
  refine ⟨fun t => e.symm (0, ℓ a + t), by simp only [hg₀, e.left_inv hea], hγ, fun hd => ?_,
    hr.mono fun t ht => congrArg Prod.fst ht, fun r hr => ?_⟩
  · have h₁ := (ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hγ.differentiableAt (by simp)).hasDerivAt)
    rw [hd, map_zero] at h₁
    have h₂ : HasDerivAt (fun t : ℂ => ℓ a + t) 1 0 := (hasDerivAt_id _).const_add _
    exact one_ne_zero (h₂.unique (h₁.congr_of_eventuallyEq (hr.mono fun t ht =>
      (congrArg Prod.snd ht).symm)))
  · filter_upwards [e.open_source.mem_nhds hea,
      ℓ.continuous.continuousAt.eventually_mem (ball_mem_nhds (ℓ a) hr)] with q hq hqr hq₀
    refine ⟨ℓ q - ℓ a, by rwa [← dist_eq_norm], ?_⟩
    have : ((0 : ℂ), ℓ a + (ℓ q - ℓ a)) = e q := Prod.ext hq₀.symm (add_sub_cancel _ _)
    rw [this, e.left_inv hq]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **Clean curves** are small immersed discs near each of their points. -/
theorem IsCleanAt.exists_immersion {z : S} {v : ℂ → SymmetricProductSpace S d} {ζ₀ : ℂ}
    (h : IsCleanAt z v ζ₀) (hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω v ζ₀) {p : S}
    (hp : p ∈ points (v ζ₀)) {O : Set (ℂ × S)} (hO : O ∈ 𝓝 (ζ₀, p)) :
    ∃ γ : ℂ → ℂ × S, γ 0 = (ζ₀, p) ∧ ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω γ 0 ∧
      Function.Injective (mfderiv 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) γ 0) ∧
      (∀ t, γ t ∈ O ∧ (γ t).2 ∈ points (v (γ t).1)) ∧
      ∀ r > 0, ∀ᶠ q in 𝓝 (ζ₀, p), q.2 ∈ points (v q.1) → ∃ t, ‖t‖ < r ∧ γ t = q := by
  obtain ⟨φ, hφ, c, r, hc, hpφ, hpr, hs, F, hF, hF₀, -⟩ := h p hp
  have hpc : φ p ∈ ball c r := by rwa [mem_ball, dist_eq_norm]
  have hG : ContDiffAt ℂ ω (fun a : ℂ × ℂ => localPoly φ c r (v a.1) a.2) (ζ₀, φ p) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (ζ₀, φ p)
      (g := fun a : SymmetricProductSpace S d × ℂ => localPoly φ c r a.1 a.2)
      (f := fun a : ℂ × ℂ => (v a.1, a.2)) (contMDiffAt_localPoly hφ hc hs (φ p))
      ((hv.comp (ζ₀, φ p) contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt))
  obtain ⟨γ, hγ₀, hγ, hγd, hγF, hγr⟩ := exists_zero_curve hG
    ((localPoly_eq_zero_iff hc hpc).2 (by rwa [φ.left_inv hpφ])) (by rwa [hF.fderiv])
  have hγs : ∀ᶠ t in 𝓝 0, (γ t).2 ∈ ball c r := (continuous_snd.continuousAt.comp
    hγ.continuousAt).eventually_mem (isOpen_ball.mem_nhds (by simpa [hγ₀] using hpc))
  have hφs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm (γ 0).2 := by
    rw [hγ₀]
    exact contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hpφ)
  have hΓs : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun t => ((γ t).1, φ.symm (γ t).2)) 0 :=
    (contDiffAt_fst.comp (0 : ℂ) hγ).contMDiffAt.prodMk
      (hφs.comp (0 : ℂ) (contDiffAt_snd.comp (0 : ℂ) hγ).contMDiffAt)
  have hΓO : ∀ᶠ t in 𝓝 0, ((γ t).1, φ.symm (γ t).2) ∈ O :=
    hΓs.continuousAt.eventually_mem (by simpa only [hγ₀, φ.left_inv hpφ] using hO)
  obtain ⟨δ, hδ, hδγ⟩ := Metric.eventually_nhds_iff_ball.1 (hγF.and (hγs.and hΓO))
  classical
  let Γ : ℂ → ℂ × S := fun t => if t ∈ ball 0 δ then ((γ t).1, φ.symm (γ t).2) else (ζ₀, p)
  have hΓ : ∀ t ∈ ball 0 δ, Γ t = ((γ t).1, φ.symm (γ t).2) := fun t ht => if_pos ht
  have hΓ₀ : Γ 0 = (ζ₀, p) := by rw [hΓ 0 (mem_ball_self hδ), hγ₀, φ.left_inv hpφ]
  replace hΓs := hΓs.congr_of_eventuallyEq (eventually_of_mem (ball_mem_nhds 0 hδ) hΓ)
  refine ⟨Γ, hΓ₀, hΓs, ?_, fun t => ?_, fun r' hr' => ?_⟩
  · have hφd : MDifferentiableAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) (fun q : ℂ × S => (q.1, φ q.2))
        (Γ 0) := by
      rw [hΓ₀]
      exact mdifferentiableAt_fst.prodMk_space
        (((contMDiffAt_of_mem_maximalAtlas hφ hpφ).mdifferentiableAt (by simp)).comp (ζ₀, p)
          mdifferentiableAt_snd)
    have he : (fun q : ℂ × S => (q.1, φ q.2)) ∘ Γ =ᶠ[𝓝 0] γ := by
      filter_upwards [ball_mem_nhds 0 hδ] with t ht
      rw [Function.comp_apply, hΓ t ht, φ.right_inv (hc (ball_subset_closedBall (hδγ t ht).2.1))]
    have hd := mfderiv_comp 0 hφd (hΓs.mdifferentiableAt (by simp))
    rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hd
    intro (a : ℂ) (b : ℂ) hab
    have hab' : fderiv ℂ γ 0 a = fderiv ℂ γ 0 b := by
      rw [hd]
      exact congrArg (mfderiv (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) (fun q : ℂ × S => (q.1, φ q.2)) (Γ 0))
        hab
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hab'
    exact smul_left_injective ℂ hγd hab'
  · by_cases ht : t ∈ ball 0 δ
    · rw [hΓ t ht, ← localPoly_eq_zero_iff hc (hδγ t ht).2.1]
      exact ⟨(hδγ t ht).2.2, (hδγ t ht).1⟩
    · rw [show Γ t = (ζ₀, p) from if_neg ht]
      exact ⟨mem_of_mem_nhds hO, hp⟩
  · have hc' : ContinuousAt (fun q : ℂ × S => (q.1, φ q.2)) (ζ₀, p) :=
      continuousAt_fst.prodMk ((φ.continuousAt hpφ).comp continuousAt_snd)
    filter_upwards [hc'.eventually (hγr _ (lt_min hr' hδ)),
      (continuousAt_snd (p := (ζ₀, p))).eventually_mem (φ.open_source.mem_nhds hpφ),
      hc'.snd.eventually_mem (isOpen_ball.mem_nhds hpc)] with q hq hqφ hqc hqv
    obtain ⟨t, ht, htq⟩ := hq ((localPoly_eq_zero_iff hc hqc).2 (by rwa [φ.left_inv hqφ]))
    refine ⟨t, ht.trans_le (min_le_left _ _), ?_⟩
    rw [hΓ t (by simpa using ht.trans_le (min_le_right _ _)), htq, φ.left_inv hqφ]

end FloerAnalysis.GenericCurves
