/-
Charts in which two circles of a surface that cross transversally are the two axes.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold.ChartTransport

/-!
# Axes charts at transverse crossings

At a common point of two smooth circles of a surface, a function that is stationary along one of
them and not along the other makes them transverse, and then they are the two axes of a chart.

## Main results

* `FloerAnalysis.Surgery.exists_axesChart`.
* `FloerAnalysis.Surgery.exists_axesChart_of_velocity`: circles with independent velocities are
  the axes of a chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Two complex numbers with real product `conj v * w`, the second non-zero, are real multiples. -/
theorem exists_eq_smul_of_im_eq_zero {v w : ℂ} (hw : w ≠ 0)
    (h : ((starRingEnd ℂ) v * w).im = 0) : ∃ r : ℝ, v = r • w := by
  refine ⟨((starRingEnd ℂ) w * v).re / Complex.normSq w, ?_⟩
  have hn : (Complex.normSq w : ℂ) ≠ 0 := by exact_mod_cast Complex.normSq_pos.2 hw |>.ne'
  have him : ((starRingEnd ℂ) w * v).im = 0 := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  have hre : (((starRingEnd ℂ) w * v).re : ℂ) = (starRingEnd ℂ) w * v :=
    Complex.ext rfl (by simpa using him.symm)
  rw [Complex.real_smul, Complex.ofReal_div, hre, div_mul_eq_mul_div, eq_div_iff hn,
    Complex.normSq_eq_conj_mul_self]
  ring

/-- **Transverse circles are the axes of a chart.**  If a function is stationary along the circle
`b` at a common point with the circle `a` and not along `a`, the two are there the axes of a
chart. -/
theorem exists_axesChart (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a b : Circle → X}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b) {s t : Circle} (hst : a s = b t)
    {h : X → ℝ} (hh : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ h (a s))
    (hbh : deriv (fun θ : ℝ => h (b (t * Circle.exp θ))) 0 = 0)
    (hah : deriv (fun θ : ℝ => h (a (s * Circle.exp θ))) 0 ≠ 0) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
      a s ∈ c.source ∧ c (a s) = 0 ∧ (∀ᶠ z in 𝓝 (a s), z ∈ range a ↔ c z 1 = 0) ∧
        ∀ᶠ z in 𝓝 (a s), z ∈ range b ↔ c z 0 = 0 := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hid : ∀ x : S, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x) := fun x => by
    rw [mfderiv_id]
    exact injective_id
  have hsa := Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm ha
  have hsb := Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm hb
  obtain ⟨hca, hva⟩ := HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := id) (a := Φ.symm ∘ a) Topology.IsEmbedding.id contMDiff_id hid (fun _ => rfl) hsa
  obtain ⟨hcb, hvb⟩ := HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := id) (a := Φ.symm ∘ b) Topology.IsEmbedding.id contMDiff_id hid (fun _ => rfl) hsb
  set φ := chartAt ℂ (Φ.symm (a s)) with hφ
  have hps : Φ.symm (a s) ∈ φ.source := mem_chart_source _ _
  have hφm : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := IsManifold.chart_mem_maximalAtlas _
  set f : ℂ → ℝ := fun z => h (Φ (φ.symm z)) with hf
  have hfd : DifferentiableAt ℝ f (φ (Φ.symm (a s))) := by
    refine MDifferentiableAt.differentiableAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (h ∘ Φ) (Φ.symm (a s)) :=
      ContMDiffAt.comp (Φ.symm (a s)) (by rwa [Φ.apply_symm_apply]) Φ.contMDiff.contMDiffAt
    rw [← φ.left_inv hps] at h1
    exact (h1.comp _ (contMDiffAt_symm_of_mem_maximalAtlas hφm (φ.map_source hps))).mdifferentiableAt
      (by simp)
  -- the derivative of the function along a curve through the point
  have key : ∀ (c : Circle → X) (u : Circle), c u = a s →
      deriv (fun θ : ℝ => φ (Φ.symm (c (u * Circle.exp θ)))) 0 ≠ 0 →
      Continuous c →
      deriv (fun θ : ℝ => h (c (u * Circle.exp θ))) 0 =
        fderiv ℝ f (φ (Φ.symm (a s))) (deriv (fun θ : ℝ => φ (Φ.symm (c (u * Circle.exp θ)))) 0) := by
    intro c u hcu hne hcc
    have h0 : φ (Φ.symm (c (u * Circle.exp 0))) = φ (Φ.symm (a s)) := by simp [hcu]
    have hd : HasDerivAt (fun θ : ℝ => φ (Φ.symm (c (u * Circle.exp θ)))) _ 0 :=
      (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    refine HasDerivAt.deriv ((hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd h0.symm).congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun θ : ℝ => Φ.symm (c (u * Circle.exp θ))) (𝓝 0) (𝓝 (Φ.symm (a s))) :=
      (Φ.symm.continuous.comp (hcc.comp (by fun_prop))).tendsto' 0 _ (by simp [hcu])
    filter_upwards [ht.eventually (φ.open_source.eventually_mem hps)] with θ hθ
    simp [hf, φ.left_inv hθ]
  have hind : ((starRingEnd ℂ)
      (deriv (fun θ : ℝ => φ (Φ.symm (a (s * Circle.exp θ)))) 0) *
      deriv (fun θ : ℝ => chartAt ℂ (Φ.symm (b t)) (Φ.symm (b (t * Circle.exp θ)))) 0).im ≠ 0 := by
    intro him
    rw [← hst] at him
    have hb' : deriv (fun θ : ℝ => φ (Φ.symm (b (t * Circle.exp θ)))) 0 ≠ 0 := by
      simpa [hφ, hst] using hvb t
    obtain ⟨r, hr⟩ := exists_eq_smul_of_im_eq_zero hb' him
    refine hah ?_
    rw [key a s rfl (hva s) ha.isEmbedding.continuous, hr, map_smul,
      ← key b t hst.symm hb' hb.isEmbedding.continuous, hbh, smul_zero]
  obtain ⟨H, hH0, hHv, hHt, hHs, hHs', hA, hB⟩ := TorusChart.exists_crossingStraightening hca hcb
    hsa.isEmbedding.continuous hsb.isEmbedding.continuous hsa.isEmbedding.injective
    hsb.isEmbedding.injective (s := s) (t := t) (congrArg Φ.symm hst.symm) hind
  set L : ℂ ≃L[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hL : ∀ z : ℂ, L z 0 = z.re ∧ L z 1 = z.im := fun z => by
    constructor <;> simp [L, Complex.orthonormalBasisOneI_repr_apply]
  let c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)) :=
    ((Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans φ).trans H.symm).trans
      L.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : ∀ z, z ∈ c.source ↔ Φ.symm z ∈ φ.source ∧ φ (Φ.symm z) ∈ H.target := fun z => by
    simp [c]
  have happly : ∀ z, c z = L (H.symm (φ (Φ.symm z))) := fun z => rfl
  have hmem : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_iff_contDiffOn.2 hHs').comp
        ((contMDiffOn_of_mem_maximalAtlas hφm).comp Φ.symm.contMDiff.contMDiffOn
          fun z hz => ((hsrc z).1 hz).1) fun z hz => ((hsrc z).1 hz).2)
    · refine Φ.contMDiff.comp_contMDiffOn ?_
      refine (contMDiffOn_symm_of_mem_maximalAtlas hφm).comp
        ((contMDiffOn_iff_contDiffOn.2 hHs).comp L.symm.contDiff.contMDiff.contMDiffOn ?_) ?_
      · intro z hz
        simp [c] at hz
        exact hz.1
      · intro z hz
        simp [c] at hz
        exact hHt (H.map_source hz.1)
  have hs0 : φ (Φ.symm (a s)) ∈ H.target := hHv ▸ H.map_source hH0
  have hp : a s ∈ c.source := (hsrc _).2 ⟨hps, hs0⟩
  refine ⟨c, hmem, hp, ?_, ?_, ?_⟩
  · rw [happly, ← show H 0 = φ (Φ.symm (a s)) from hHv, H.left_inv hH0, map_zero]
  all_goals
    filter_upwards [c.open_source.eventually_mem hp] with z hz
    obtain ⟨hz1, hz2⟩ := (hsrc z).1 hz
  · rw [happly, (hL _).2, ← hA _ (H.map_target hz2)]
    change _ ↔ φ.symm (H (H.symm _)) ∈ _
    rw [H.right_inv hz2, φ.left_inv hz1, range_comp,
      (show Injective ⇑Φ.symm from Φ.symm.injective).mem_set_image]
  · rw [happly, (hL _).1, ← hB _ (H.map_target hz2)]
    change _ ↔ φ.symm (H (H.symm _)) ∈ _
    rw [H.right_inv hz2, φ.left_inv hz1, range_comp,
      (show Injective ⇑Φ.symm from Φ.symm.injective).mem_set_image]

/-- A diffeomorphism of a Riemann surface carries smoothly embedded circles to such circles. -/
theorem isSmoothEmbedding_symm_comp
    (e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (e ∘ c) := by
  have : T2Space S := e.symm.toHomeomorph.t2Space
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨e.contMDiff.comp h1, e.injective.comp h2, fun x => ?_⟩
  rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e (c x)) ?_ (h3 x)
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (c x)).injective

/-- **Circles with independent velocities are the axes of a chart.** -/
theorem exists_axesChart_of_velocity (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a b : Circle → X}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b) {s t : Circle} (hst : a s = b t)
    (him : ((starRingEnd ℂ) (HeegaardFloer.velocity (Φ.symm ∘ a) s) *
      HeegaardFloer.velocity (Φ.symm ∘ b) t).im ≠ 0) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
      a s ∈ c.source ∧ c (a s) = 0 ∧ (∀ᶠ z in 𝓝 (a s), z ∈ range a ↔ c z 1 = 0) ∧
        ∀ᶠ z in 𝓝 (a s), z ∈ range b ↔ c z 0 = 0 := by
  set vb := HeegaardFloer.velocity (Φ.symm ∘ b) t with hvb
  set va := HeegaardFloer.velocity (Φ.symm ∘ a) s with hva
  set φ := chartAt ℂ (Φ.symm (a s)) with hφ
  -- the part of a vector of the chart that is normal to the velocity of `b`
  let L : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) vb))
  have hL : ∀ v, L v = ((starRingEnd ℂ) vb * v).im := fun v => rfl
  refine exists_axesChart Φ ha hb hst (h := fun x => L (φ (Φ.symm x))) ?_ ?_ ?_
  · refine L.contMDiff.contMDiffAt.comp (a s)
      (ContMDiffAt.comp (a s) ?_ Φ.symm.contMDiff.contMDiffAt)
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      (mem_chart_source _ _)
  · have hne : vb ≠ 0 := fun h => him (by simp [h])
    have hd : HasDerivAt (fun θ : ℝ => φ (Φ.symm (b (t * Circle.exp θ)))) vb 0 := by
      have h : HasDerivAt (fun θ : ℝ => chartAt ℂ ((Φ.symm ∘ b) t)
          ((Φ.symm ∘ b) (t * Circle.exp θ))) vb 0 :=
        (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
      simpa [hφ, hst] using h
    rw [HasDerivAt.deriv (f := fun θ : ℝ => L (φ (Φ.symm (b (t * Circle.exp θ)))))
      (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd), hL]
    simp [Complex.mul_im]
    ring
  · have hne : va ≠ 0 := fun h => him (by simp [h])
    have hd : HasDerivAt (fun θ : ℝ => φ (Φ.symm (a (s * Circle.exp θ)))) va 0 :=
      (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    rw [HasDerivAt.deriv (f := fun θ : ℝ => L (φ (Φ.symm (a (s * Circle.exp θ)))))
      (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd), hL]
    intro h
    refine him ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith

end FloerAnalysis.Surgery
