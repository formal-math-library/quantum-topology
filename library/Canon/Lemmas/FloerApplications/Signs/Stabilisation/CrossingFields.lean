/-
Direction fields along two smooth circles that cross at the centre of a coordinate.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CircleDirection
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Fields along crossing circles

Along a smooth circle a real multiple of the velocity is a field of directions that real
coordinates straighten to the unit.  For two circles that cross at the centre of a crossing
coordinate the real numbers can be chosen so that at the crossing the fields are the derivative
of the inverse coordinate and `i` times it.

## Main results

* `FarFloer.Signs.exists_crossingFields`: the fields at a crossing.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Signs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- The derivative of a holomorphic coordinate change, as a map of real manifolds, is a
multiplication by a number that is not zero. -/
theorem exists_mfderiv_eq_mul {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] {f : OpenPartialHomeomorph X Y}
    (hf : f.MDifferentiable 𝓘(ℂ) 𝓘(ℂ))
    {x : X} (hx : x ∈ f.source) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v = (a * v : ℂ) := by
  have hc := (hf.mdifferentiableAt hx).hasMFDerivAt
  set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
  have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (D.restrictScalars ℝ) :=
    ⟨hc.1, (show HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f) D (range 𝓘(ℂ))
      (extChartAt 𝓘(ℂ) x x) from hc.2).restrictScalars ℝ⟩
  refine ⟨D 1, fun h => one_ne_zero (α := ℂ) ((hf.mfderiv_injective hx)
    (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ)) (show D 1 = D 0 by rw [h, map_zero])), fun v => ?_⟩
  rw [hr.mfderiv]
  show D v = D 1 * v
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- A function of the surface changes along a closed curve by its derivative at the velocity. -/
theorem hasDerivAt_comp_velocity {c : Circle → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {f : X → ℂ} {θ : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c (Circle.exp θ))) :
    HasDerivAt (fun φ : ℝ => f (c (Circle.exp φ)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c (Circle.exp θ)) (velocity c (Circle.exp θ)) : ℂ) θ := by
  set p := c (Circle.exp θ) with hp
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p
  have hd : HasFDerivAt (f ∘ (chartAt ℂ p).symm) D (chartAt ℂ p p) := by
    have h := hf.hasMFDerivAt.2
    simp only [writtenInExtChartAt, chartAt_self_eq, mfld_simps] at h
    exact h.hasFDerivAt_of_univ
  refine (hd.comp_hasDerivAt θ (hasDerivAt_velocity hc θ)).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
    ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with φ hφ
  simp only [Function.comp_apply]
  rw [(chartAt ℂ p).left_inv hφ]

/-- At the centre of a coordinate in which a closed curve through it lies on the zero set of a
real part, that part of the velocity's image is zero. -/
theorem part_mfderiv_velocity_eq_zero {c : Circle → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ q ∈ φ.source, q ∈ range c → L (φ q) = 0) {s : Circle} (hs : c s ∈ φ.source) :
    L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s) (velocity c s) : ℂ) = 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  refine HasDerivAt.unique (L.hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_comp_velocity hc (hφ.mdifferentiableAt hs)))
    ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hs)]
    with t ht
  exact hL _ ht (mem_range_self _)

variable {φ : OpenPartialHomeomorph X ℂ} {W : Set X} {α β : Circle → X} {c : X}

/-- **Fields along two crossing circles**: real multiples of the velocities, straightened along
each circle, that at the crossing are the derivative of the inverse of the crossing coordinate and
`i` times it. -/
theorem exists_crossingFields
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α (Circle.exp θ))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β (Circle.exp θ))
    (hαi : Function.Injective α) (hβi : Function.Injective β)
    (hαv : ∀ s, velocity α s ≠ 0) (hβv : ∀ s, velocity β s ≠ 0)
    (hφ : IsCrossingCoord φ W (range α) (range β) c) :
    ∃ ξ η : X → ℂ, η c = Complex.I * ξ c ∧
      (∀ p ∈ range α, ∃ ψ : OpenPartialHomeomorph X ℂ, p ∈ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
        (∀ q ∈ ψ.source ∩ range α, ∀ v : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
        ∀ q ∈ ψ.source, q ∈ range α ↔ (ψ q).im = 0) ∧
      (∀ p ∈ range β, ∃ ψ : OpenPartialHomeomorph X ℂ, p ∈ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
        (∀ q ∈ ψ.source ∩ range β, ∀ v : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (η q * v : ℂ) = v) ∧
        ∀ q ∈ ψ.source, q ∈ range β ↔ (ψ q).im = 0) ∧
      (∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0 v = (ξ c * v : ℂ)) ∧
      ∃ rα rβ : ℝ, rα ≠ 0 ∧ rβ ≠ 0 ∧ (∀ s, ξ (α s) = (rα : ℂ) * velocity α s) ∧
        ∀ s, η (β s) = (rβ : ℂ) * velocity β s := by
  have hdC : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨hφ.contMDiffOn.mdifferentiableOn (by simp), hφ.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have hdR : φ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hφ.contMDiffOn_real.mdifferentiableOn (by simp),
      hφ.contMDiffOn_symm_real.mdifferentiableOn (by simp)⟩
  obtain ⟨a, ha0, ha⟩ := exists_mfderiv_eq_mul hdC hφ.mem_source
  obtain ⟨sA, hsA⟩ : c ∈ range α := (hφ.mem_left_iff c hφ.mem_source).2 (by simp [hφ.apply_self])
  obtain ⟨sB, hsB⟩ : c ∈ range β := (hφ.mem_right_iff c hφ.mem_source).2 (by simp [hφ.apply_self])
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hA : (a * velocity α sA).im = 0 := by
    have h := part_mfderiv_velocity_eq_zero (hα.of_le h1) hdR Complex.imCLM
      (fun q hq hq' => (hφ.mem_left_iff q hq).1 hq') (s := sA) (hsA ▸ hφ.mem_source)
    rw [hsA, ha] at h
    exact h
  have hB : (a * velocity β sB).re = 0 := by
    have h := part_mfderiv_velocity_eq_zero (hβ.of_le h1) hdR Complex.reCLM
      (fun q hq hq' => (hφ.mem_right_iff q hq).1 hq') (s := sB) (hsB ▸ hφ.mem_source)
    rw [hsB, ha] at h
    exact h
  set kA := (a * velocity α sA).re
  set kB := (a * velocity β sB).im
  have hA' : a * velocity α sA = (kA : ℂ) := Complex.ext (by simp [kA]) (by simp [hA])
  have hB' : a * velocity β sB = Complex.I * kB :=
    Complex.ext (by simp [hB]) (by simp [kB])
  have hkA : kA ≠ 0 := fun h => mul_ne_zero ha0 (hαv sA) (by simp [hA', h])
  have hkB : kB ≠ 0 := fun h => mul_ne_zero ha0 (hβv sB) (by simp [hB', h])
  refine ⟨fun q => velocity α (Function.invFun α q) / kA,
    fun q => velocity β (Function.invFun β q) / kB, ?_,
    fun p hp => exists_directionStraightening hα (isQuotientMap_exp.continuous_iff.2 hα.continuous)
      hαi hαv (inv_ne_zero hkA) (fun s => ?_) hp,
    fun p hp => exists_directionStraightening hβ (isQuotientMap_exp.continuous_iff.2 hβ.continuous)
      hβi hβv (inv_ne_zero hkB) (fun s => ?_) hp, fun v => ?_,
    kA⁻¹, kB⁻¹, inv_ne_zero hkA, inv_ne_zero hkB, fun s => ?_, fun s => ?_⟩
  · have eA := congrArg (velocity α) (Function.leftInverse_invFun hαi sA)
    have eB := congrArg (velocity β) (Function.leftInverse_invFun hβi sB)
    rw [hsA] at eA
    rw [hsB] at eB
    simp only [eA, eB]
    have hkA' : (kA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hkA
    have hkB' : (kB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hkB
    field_simp
    refine mul_left_cancel₀ ha0 ?_
    linear_combination (kA : ℂ) * hB' - Complex.I * (kB : ℂ) * hA'
  · simp only [Function.leftInverse_invFun hαi s]
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  · simp only [Function.leftInverse_invFun hβi s]
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  · obtain ⟨b, -, hb⟩ := exists_mfderiv_eq_mul hdC.symm
      (show (0 : ℂ) ∈ φ.symm.source from hφ.zero_mem_target)
    have eA := congrArg (velocity α) (Function.leftInverse_invFun hαi sA)
    rw [hsA] at eA
    have hvA : velocity α sA / kA = a⁻¹ := by
      rw [← hA']
      field_simp [hαv sA]
    have hba : b * a = 1 := by
      have h := DFunLike.congr_fun (hdR.symm_comp_deriv hφ.mem_source) (1 : ℂ)
      replace h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ c)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ c (1 : ℂ)) : ℂ) = (1 : ℂ) := h
      rw [ha, hφ.apply_self] at h
      have h2 : b * (a * 1) = 1 := (hb _).symm.trans h
      rwa [mul_one] at h2
    rw [hb, eq_inv_of_mul_eq_one_left hba]
    simp only [eA, hvA]
    rfl
  · simp only [Function.leftInverse_invFun hαi s]
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  · simp only [Function.leftInverse_invFun hβi s]
    rw [Complex.ofReal_inv, div_eq_inv_mul]

end FarFloer.Signs

end
