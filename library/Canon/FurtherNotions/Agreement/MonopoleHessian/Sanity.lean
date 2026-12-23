/-
Tests for the Hessian on gauge classes and for non-degenerate monopoles.
-/
import Canon.Lemmas.FurtherNotions.MonopoleHessian.Agreement
import Canon.Lemmas.FurtherNotions.MonopoleHessian.Degenerate
import Canon.Lemmas.FurtherNotions.MonopoleHessian.GaugeAction
import Canon.Lemmas.FurtherNotions.MonopoleHessian.Sphere
import Canon.Lemmas.SeibergWitten.MonopoleEquations
import Canon.SeibergWitten.Linearization.Sanity

/-!
# Tests for non-degenerate monopoles by the Hessian

* The Seiberg-Witten map: on a closed manifold its zeros are the solutions of the unperturbed
  equations, and every perturbation leaves its derivative unchanged.  Pairs at a point have the
  Euclidean norm.
* The gauge directions: for a smooth function `f` the gauge transformations `exp (i s f)` move a
  configuration along a curve in `L²` whose derivative at `s = 0` is a gauge direction.
* The Hessian, with the formulas (I, 8) and (I, 11) of the source: on a closed manifold its domain
  is given by `2 d^* b = Im ⟨φ, ψ⟩`, at a solution `(ψ, A)` of the Dirac equation its values are
  `(D_A φ + (1/2) c(i b) ψ, q(ψ, φ) / i - ∗d b)`, it is symmetric for the scalar product of `L²`,
  and at an irreducible solution of the Dirac equation its domain is dense.
* Agreement: the non-degenerate monopoles are those of `SeibergWitten.IsNondegenerate`, whose
  operator with gauge fixing is invertible.  Non-degeneracy is a property of gauge classes.
* The flat three-torus: which constant configurations with a real spinor are non-degenerate, and for
  which perturbation; a configuration with invertible Hessian that is no monopole for the
  unperturbed equations; values of the Hessian.
* The round three-sphere: a reducible monopole with invertible Hessian.  It is not non-degenerate.
* The three-torus with a twisted frame: an irreducible monopole that is degenerate.
-/

namespace FurtherNotions

open scoped Manifold ContDiff RealInnerProductSpace
open Set Module Quaternion Manifold MeasureTheory SeibergWitten

/-- The pairs at a point have the Euclidean norm. -/
theorem norm_sq_spinorForm (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) :
    ‖spinorForm (φ, b)‖ ^ 2 = ‖φ‖ ^ 2 + ∑ i, b i ^ 2 := by
  simp [spinorForm, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- On a closed manifold the zeros of the Seiberg-Witten map are the solutions of the unperturbed
Seiberg-Witten equations. -/
theorem seibergWittenMap_eq_zero_iff (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) : seibergWittenMap he u c = 0 ↔ IsMonopole he u 0 c := by
  have h := coeFn_seibergWittenMap hE he hu c
  constructor
  · intro h0
    rw [h0] at h
    filter_upwards [h, Lp.coeFn_zero SpinorForm 2 (frameVolume e)] with x h1 h2
    exact spinorForm.map_eq_zero_iff.1 (h1.symm.trans h2)
  · intro h0
    refine Lp.ext ?_
    filter_upwards [h, h0, Lp.coeFn_zero SpinorForm 2 (frameVolume e)] with x h1 h2 h3
    rw [h1, h2, map_zero, h3]
    rfl

/-- A perturbation `i η` changes the Seiberg-Witten map by a constant, so its derivative is the
same for every square integrable `η`. -/
theorem exists_hasFDerivAt_perturbed (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) (c : Configuration he) :
    ∃ S : Configuration he → Lp SpinorForm 2 (frameVolume e),
      (∀ a, S a =ᵐ[frameVolume e] fun x => spinorForm (seibergWittenAt he u η x (a.1 x))) ∧
        HasFDerivAt S (fderiv ℝ (seibergWittenMap he u) c) c := by
  obtain ⟨S, hS, hd⟩ := MonopoleHessian.exists_hasFDerivAt_differential hE he hu η hη
  exact ⟨S, hS, (hasFDerivAt_seibergWittenMap hE he hu c).fderiv ▸ hd c⟩

/-- **The gauge directions are the derivatives of the gauge action.**  For a smooth real function
`f` on a closed manifold, the images of a configuration under the gauge transformations
`exp (i s f)` form a curve in `L²` whose derivative at `s = 0` is a gauge direction. -/
theorem exists_hasDerivAt_gaugeCarries (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∃ c' : ℝ → Configuration he,
      (∀ s : ℝ, GaugeCarries he u (fun x => Complex.exp ((s * f x : ℝ) * Complex.I)) c (c' s)) ∧
        ∃ z ∈ gaugeDirections he u c,
          HasDerivAt (fun s => configurationInclusion he (c' s)) z 0 := by
  have h1 : ∀ s : ℝ, ∃ c' : Configuration he,
      GaugeCarries he u (fun x => Complex.exp ((s * f x : ℝ) * Complex.I)) c c' := fun s =>
    (existsUnique_gaugeCarries_of_contMDiff hu ((show ContDiff ℝ ∞ fun t : ℝ =>
        Complex.exp ((s * t : ℝ) * Complex.I) from ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp).contMDiff.comp hf)
      (fun x => Complex.norm_exp_ofReal_mul_I _) c).exists
  choose c' hc' using h1
  obtain ⟨J, hJ, -⟩ := FarTopology.InstantonClosed.exists_jet_of_smooth he hf
  refine ⟨c', hc', MonopoleHessian.gaugeDirection hE he hu c J, ?_, ?_⟩
  · rw [gaugeDirections_eq_range hE he hu]
    exact ⟨J, rfl⟩
  · rw [configurationInclusion_eq_pairIncl]
    exact MonopoleHessian.hasDerivAt_pairIncl_of_gaugeCarries hE hu hf hJ hc'

/-- Formula (I, 11) of the source: on a closed manifold the domain of the Hessian at `c = (ψ, A)`
consists of the pairs of a spinor `φ` and of a real one-form `b` of class `L²_1` with
`2 d^* b = Im ⟨φ, ψ⟩`. -/
theorem mem_domain_monopoleHessian_iff (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c h : Configuration he) :
    h ∈ (gaugeDirections he u c)ᗮ.comap (configurationInclusion he).toLinearMap ↔
      ∀ᵐ x ∂frameVolume e,
        -2 * ∑ i, (((h.1 x).2 i).2 i + frameDivergence he i x * (h.1 x).1.2 i) =
          (spinorInner (direction he u x) (h.1 x).1.1 (c.1 x).1.1).im := by
  rw [comap_orthogonal_gaugeDirections hE he hu]
  have h1 := MonopoleHessian.coeFn_gaugeCodirection hE he hu c h
  constructor
  · intro hh
    rw [show MonopoleHessian.gaugeCodirection hE he hu c h = 0 from hh] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h2 h3
    rw [h3] at h2
    exact (sub_eq_zero.1 h2.symm)
  · intro hh
    refine Lp.ext ?_
    filter_upwards [h1, hh, Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h2 h3 h4
    exact h2.trans ((sub_eq_zero.2 h3).trans h4.symm)

/-- Formula (I, 8) of the source: at a solution `c = (ψ, A)` of the Dirac equation the Hessian
sends the pair of the spinor `φ` and of the real one-form `b` to
`(D_A φ + (1/2) c(i b) ψ, q(ψ, φ) / i - ∗d b)`; the projection does not change this value. -/
theorem coeFn_monopoleHessian (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : Configuration he} (hc : ∀ᵐ x ∂frameVolume e,
      dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0)
    (h : ↥((gaugeDirections he u c)ᗮ.comap (configurationInclusion he).toLinearMap)) :
    (monopoleHessian he u c h : Lp SpinorForm 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
      spinorForm
        (dirac he u x (c.1 x).1.2 (h.1.1 x).1.1 (fun i => ((h.1.1 x).2 i).1) +
          (1 / 2 : ℝ) •
            spinorSMul (direction he u x) Complex.I (clifford (h.1.1 x).1.2 (c.1 x).1.1),
        fun k => (quadraticPolar (direction he u x) (c.1 x).1.1 (h.1.1 x).1.1 (Pi.single k 1)).im -
          (((h.1.1 x).2 (k + 1)).2 (k + 2) - ((h.1.1 x).2 (k + 2)).2 (k + 1) -
            ∑ m, structureFunction he (k + 1) (k + 2) m x * (h.1.1 x).1.2 m)) := by
  have h1 : ∀ k, MonopoleHessian.differential hE he hu c k ∈ (gaugeDirections he u c)ᗮ :=
    fun k => by
      rw [gaugeDirections_eq_range hE he hu]
      exact MonopoleHessian.differential_mem_weakSlice hE he hu c hc k
  have h2 : (monopoleHessian he u c h : Lp SpinorForm 2 (frameVolume e)) =
      MonopoleHessian.differential hE he hu c h.1 := by
    have : (gaugeDirections he u c)ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
    refine Eq.trans ?_ (Submodule.starProjection_eq_self_iff.2 (h1 h.1))
    rw [← (hasFDerivAt_seibergWittenMap hE he hu c).fderiv]
    rfl
  rw [h2]
  exact MonopoleHessian.coeFn_differential hE he hu c h.1

/-- **The Hessian is symmetric** for the scalar product of `L²`. -/
theorem inner_monopoleHessian_comm (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he)
    (h k : ↥((gaugeDirections he u c)ᗮ.comap (configurationInclusion he).toLinearMap)) :
    ⟪(monopoleHessian he u c h).1, configurationInclusion he k⟫ =
      ⟪configurationInclusion he h, (monopoleHessian he u c k).1⟫ := by
  have : (gaugeDirections he u c)ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
  refine (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
    (K := (gaugeDirections he u c)ᗮ) ⟨_, k.2⟩ _).trans (Eq.trans ?_
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        (K := (gaugeDirections he u c)ᗮ) ⟨_, h.2⟩ _).symm)
  change ⟪fderiv ℝ (seibergWittenMap he u) c h.1, configurationInclusion he k.1⟫ =
    ⟪configurationInclusion he h.1, fderiv ℝ (seibergWittenMap he u) c k.1⟫
  have h1 := MonopoleHessian.inner_differential_comm hE he hu c h.1 k.1
  rw [← configurationInclusion_eq_pairIncl] at h1
  rwa [(hasFDerivAt_seibergWittenMap hE he hu c).fderiv]

/-- **The domain of the Hessian is dense** in its target for the norm of `L²`, at an irreducible
solution of the Dirac equation. -/
theorem topologicalClosure_domain_monopoleHessian (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : Configuration he} (hc : ∀ᵐ x ∂frameVolume e,
      dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0)
    (hirr : IsIrreducible he u c) :
    (((gaugeDirections he u c)ᗮ.comap (configurationInclusion he).toLinearMap).map
        (configurationInclusion he).toLinearMap).topologicalClosure =
      (gaugeDirections he u c)ᗮ := by
  rw [comap_orthogonal_gaugeDirections hE he hu, gaugeDirections_eq_range hE he hu,
    configurationInclusion_eq_pairIncl]
  exact MonopoleHessian.topologicalClosure_slice hE he hu c hc hirr

end Closed

section Agreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **Agreement with the definition by the operator with gauge fixing**: the non-degenerate
monopoles are those of `SeibergWitten.IsNondegenerate`, on every Hausdorff three-manifold with a
frame. -/
theorem isNondegenerateMonopole_iff_isNondegenerate (he : IsLocalFrameOn I E ∞ e univ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    IsNondegenerateMonopole he u η c ↔ IsNondegenerate he u η c :=
  (isNondegenerate_iff_isNondegenerateMonopole he η c).symm

/-- **Non-degeneracy is a property of gauge classes**, the remark after Definition (II, 4.2) of the
source: if a smooth gauge transformation carries `c` to `c'`, then `c'` is non-degenerate exactly
when `c` is. -/
theorem isNondegenerateMonopole_iff_of_gaugeCarries {he : IsLocalFrameOn I E ∞ e univ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ)
    {c c' : Configuration he} (h : GaugeCarries he u γ c c') :
    IsNondegenerateMonopole he u η c' ↔ IsNondegenerateMonopole he u η c := by
  have := isLocallyFiniteMeasure_frameVolume he
  rw [isNondegenerateMonopole_iff_isNondegenerate, isNondegenerateMonopole_iff_isNondegenerate]
  exact isNondegenerate_iff_of_gaugeCarries_of_contMDiff h.2.1.2
    (contMDiff_direction he u h.2.1.1 h.2.1.2) hγ (h.1.norm_eq_one_of_continuous hγ.continuous) h

end Agreement

section Torus

open Manifold.FlatTorus

/-- **The non-degenerate ones among the constant configurations of the flat three-torus.**  The
configuration with the real spinor `t`, `|t| ≤ 1`, and the base gauge field is non-degenerate for
the perturbation `s • θ⁰ ∧ θ¹` exactly when `t ≠ 0`, that is when it is irreducible, and
`s = t² / 4`, that is when it is a monopole for this perturbation. -/
theorem isNondegenerateMonopole_torusConstJet_smul_iff {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) :
    IsNondegenerateMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, s])
      (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ↔ t ≠ 0 ∧ s = t ^ 2 / 4 :=
  (isNondegenerateMonopole_iff_isNondegenerate _ _ _).trans
    (isNondegenerate_torusConstJet_smul_iff ht s)

/-- On the flat three-torus the constant configuration with spinor `1` is non-degenerate for the
perturbation `(1 / 4) • θ⁰ ∧ θ¹`. -/
theorem isNondegenerateMonopole_torusConstJet_one :
    IsNondegenerateMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])
      (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) :=
  (isNondegenerateMonopole_iff_isNondegenerate _ _ _).2 isNondegenerate_torusConstJet_one

/-- A configuration may have an invertible Hessian without being a monopole: on the flat three-torus
the constant configuration with spinor `1` is not non-degenerate for the unperturbed equations. -/
theorem not_isNondegenerateMonopole_zero_torusConstJet_one :
    ¬ IsNondegenerateMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ∧
      (monopoleHessian (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ)))).IsInvertible :=
  ⟨fun h => not_isNondegenerate_zero_torusConstJet_one
      ((isNondegenerateMonopole_iff_isNondegenerate _ _ _).1 h),
    isNondegenerateMonopole_torusConstJet_one.2.2⟩

/-- The formula of the Hessian on constant pairs at a point of the flat three-torus. -/
theorem hessianValue_torusFrame (q : FlatTorus 3) (t x y : ℝ) :
    (dirac (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q 0 (x • (1 : ℍ[ℝ])) (fun _ => 0) +
        (1 / 2 : ℝ) • spinorSMul (direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q)
          Complex.I (clifford ![0, 0, y] (t • (1 : ℍ[ℝ]))),
      fun k : Fin 3 =>
        (quadraticPolar (direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q)
          (t • (1 : ℍ[ℝ])) (x • (1 : ℍ[ℝ])) (Pi.single k 1)).im -
        ((0 : ℝ) - 0 - ∑ m, structureFunction (isLocalFrameOn_torusFrame (d := 3))
          (k + 1) (k + 2) m q * ![0, 0, y] m)) =
      ((t * y / 2) • (1 : ℍ[ℝ]), ![0, 0, t * x / 2]) := by
  rw [dirac_torusFrame, direction_torusFrame_two]
  refine Prod.ext ?_ (funext fun k => ?_)
  · ext <;> simp [spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  · fin_cases k <;>
      simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford,
        structureFunction_torusFrame, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- **Values of the Hessian.**  At the constant configuration of the flat three-torus with the real
spinor `t`, the Hessian sends the constant pair of the spinor `x` and the form `y θ²` to the pair of
the spinor `t y / 2` and the form `(t x / 2) θ²`.  So it has the eigenvalues `t / 2` and
`- t / 2`. -/
theorem exists_monopoleHessian_torusConstJet (t x y : ℝ) :
    ∃ h : ↥((gaugeDirections (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
          (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))))ᗮ.comap
        (configurationInclusion isLocalFrameOn_torusFrame).toLinearMap),
      h.1 = torusConstJet ((x • (1 : ℍ[ℝ]), ![0, 0, y]) : ℍ[ℝ] × (Fin 3 → ℝ)) ∧
      (monopoleHessian isLocalFrameOn_torusFrame (torusFrame 2) _ h :
          Lp SpinorForm 2 (frameVolume (torusFrame (d := 3)))) =ᵐ[frameVolume torusFrame]
        fun _ => spinorForm ((t * y / 2) • (1 : ℍ[ℝ]), ![0, 0, t * x / 2]) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, torusFrame 2 q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧
        ∀ q : FlatTorus 3, torusFrame 2 q ≠ 0 := ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩
  have hc := torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  have hh := torusConstJet_ae (d := 3) ((x • (1 : ℍ[ℝ]), ![0, 0, y]) : ℍ[ℝ] × (Fin 3 → ℝ))
  generalize torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ)) = c at hc ⊢
  generalize torusConstJet (d := 3) ((x • (1 : ℍ[ℝ]), ![0, 0, y]) : ℍ[ℝ] × (Fin 3 → ℝ)) = k
    at hh ⊢
  have hk : k ∈ (gaugeDirections (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) c)ᗮ.comap
      (configurationInclusion isLocalFrameOn_torusFrame).toLinearMap := by
    refine (mem_domain_monopoleHessian_iff hE _ hu c k).2 ?_
    filter_upwards [hc, hh] with q h1 h2
    rw [h1, h2]
    simp [frameDivergence_torusFrame, spinorInner, direction_torusFrame_two, spinorSMul, imQ_re]
  refine ⟨⟨k, hk⟩, rfl, ?_⟩
  have h3 := coeFn_monopoleHessian hE _ hu (c := c) ?_ ⟨k, hk⟩
  · filter_upwards [hc, hh, h3] with q h1 h2 h3
    refine h3.trans (congrArg spinorForm ?_)
    rw [h1, h2]
    exact hessianValue_torusFrame q t x y
  · filter_upwards [hc] with q h1
    rw [h1, dirac_torusFrame]
    simp

end Torus

section Sphere

/-- **A reducible monopole with invertible Hessian.**  On the round three-sphere with the spin-c
structure of the field `p ↦ p i`, the configuration with spinor zero and the base gauge field solves
the unperturbed equations and its Hessian is invertible. -/
theorem isInvertible_monopoleHessian_roundThree :
    IsMonopole isLocalFrameOn_quatFrame (roundQuatField 0) 0 0 ∧
      (monopoleHessian isLocalFrameOn_quatFrame (roundQuatField 0) 0).IsInvertible := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, roundQuatField 0 p⟩ : TangentBundle (𝓡 3) RoundThree)) ∧
        ∀ p, roundQuatField 0 p ≠ 0 :=
    ⟨contMDiff_totalSpace_of_isLocalFrameOn isLocalFrameOn_quatFrame 0, fun p =>
      (isLocalFrameOn_quatFrame.linearIndependent (mem_univ p)).ne_zero 0⟩
  exact ⟨isMonopole_zero isLocalFrameOn_quatFrame 0,
    (isInvertible_monopoleHessian_iff hE isLocalFrameOn_quatFrame hu 0).2
      (MonopoleHessian.isInvertible_hessian_sphere hE hu)⟩

/-- **Irreducibility is part of the definition**: the reducible monopole of
`FurtherNotions.isInvertible_monopoleHessian_roundThree` is not non-degenerate. -/
theorem not_isNondegenerateMonopole_roundThree :
    ¬ IsNondegenerateMonopole isLocalFrameOn_quatFrame (roundQuatField 0) 0 0 := by
  have : Nonempty RoundThree := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  rw [isNondegenerateMonopole_iff_isNondegenerate]
  refine not_isNondegenerate_of_ae_eq_zero _ _ _ _ ?_
  filter_upwards [Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2
    (frameVolume roundQuatField)] with p hp
  exact congrArg (fun v => v.1.1) hp

end Sphere

section TwistedTorus

open Manifold.FlatTorus TwistedTorus

/-- **Invertibility is part of the definition**: on the three-torus with a twisted frame there is an
irreducible monopole which is degenerate. -/
theorem exists_isIrreducible_not_isNondegenerateMonopole :
    ∃ (t : ℝ) (ht : t ≠ 0) (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration (isLocalFrameOn_twistFrame ht)),
      IsMonopole (isLocalFrameOn_twistFrame ht) (twistFrame t 0) η c ∧
        IsIrreducible (isLocalFrameOn_twistFrame ht) (twistFrame t 0) c ∧
        ¬ IsNondegenerateMonopole (isLocalFrameOn_twistFrame ht) (twistFrame t 0) η c := by
  obtain ⟨t, ht, hu, η, c, hm, hirr, hn⟩ := exists_isIrreducible_not_isInvertible
  exact ⟨t, ht, η, c, hm, hirr, fun h =>
    hn ((isInvertible_monopoleHessian_iff finrank_euclideanSpace_fin _ hu c).1 h.2.2)⟩

end TwistedTorus

end FurtherNotions
