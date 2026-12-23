/-
The proof of the variation formula of Kirk and Klassen.
-/
import Canon.Gauge.KirkKlassen.NormalForm
import Canon.Gauge.KirkKlassen.Statements
import Canon.Lemmas.Gauge.KirkKlassen.BoundaryTerm
import Canon.Lemmas.Gauge.KirkKlassen.CollarIntegral
import Canon.Lemmas.Gauge.KirkKlassen.DevelopingMap
import Canon.Lemmas.Gauge.KirkKlassen.Family
import Canon.Lemmas.Gauge.KirkKlassen.Holonomy
import Canon.Lemmas.Gauge.KirkKlassen.HolonomyPath
import Canon.Lemmas.Gauge.KirkKlassen.Volume

/-!
# The variation formula of Kirk and Klassen

Along flat connections the derivative of the Chern–Simons functional is minus the integral of
`d trace (A ∧ Ȧ)` over `8 π²`, and by Stokes' theorem this integral is read in the collar of the
boundary, where the two-form is `-8 π² (α β' - β α') dx ∧ dy`.

The volume of the connections is the imaginary part of the functional, up to a boundary term.  So
the formula gives the changes of the volume and of the real Chern–Simons invariant in the
eigenvalues of the holonomies; that is the last theorem of this file.
-/

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.L2Operator

open Set MeasureTheory

noncomputable section

namespace Gauge

/-- The two-form `trace (A ∧ Ȧ)` on diagonal values. -/
theorem trace_diag_mul_sub (a b a' b' : ℂ) (u₁ u₂ v₁ v₂ : ℝ) :
    traceCLM 2 (((2 * Real.pi * Complex.I * (a * u₁ + b * u₂)) • Matrix.diagonal ![(1 : ℂ), -1]) *
        ((2 * Real.pi * Complex.I * (a' * v₁ + b' * v₂)) • Matrix.diagonal ![(1 : ℂ), -1])) -
      traceCLM 2 (((2 * Real.pi * Complex.I * (a * v₁ + b * v₂)) • Matrix.diagonal ![(1 : ℂ), -1]) *
        ((2 * Real.pi * Complex.I * (a' * u₁ + b' * u₂)) • Matrix.diagonal ![(1 : ℂ), -1])) =
      (u₁ * v₂ - u₂ * v₁) • (-(8 * Real.pi ^ 2) * (a * b' - b * a')) := by
  have h : (Matrix.diagonal ![(1 : ℂ), -1] * Matrix.diagonal ![(1 : ℂ), -1]).trace = 2 := by
    norm_num [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, traceCLM_apply, Matrix.trace_smul, h,
    smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination (8 * (Real.pi : ℂ) ^ 2 *
    ((u₁ : ℂ) * v₂ - u₂ * v₁) * (a * b' - b * a')) * Complex.I_sq

set_option maxSynthPendingDepth 3 in
/-- In the collar, `trace (A ∧ Ȧ)` is `-8 π² (α β' - β α') dx ∧ dy`. -/
theorem transgressionForm_collarMap {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}
    (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c) {α β : ℝ → ℂ}
    (hα : ContDiffOn ℝ ∞ α (Icc 0 1)) (hβ : ContDiffOn ℝ ∞ β (Icc 0 1))
    {A : Icc (0 : ℝ) 1 → Connection (𝓡∂ 3) M G}
    (hA : Manifold.IsSmoothForm ((𝓡∂ 1).prod (𝓡∂ 3))
      (fun p : Icc (0 : ℝ) 1 × M => (A p.1 p.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))))
    (hnormal : ∀ (t : Icc (0 : ℝ) 1) (p : (ℝ × ℝ) × Icc (0 : ℝ) 1)
      (v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)),
      A t (c p) ![mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c p v] =
        (2 * Real.pi * Complex.I * (α t * v.1.1 + β t * v.1.2)) •
          Matrix.diagonal ![(1 : ℂ), -1])
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < z 0)
    (h : z 0 < 1 / 2) (u v : EuclideanSpace ℝ (Fin 3)) :
    transgressionForm A t (collarMap c z)
      ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z u,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z v] =
      (u 1 * v 2 - u 2 * v 1) • (-(8 * Real.pi ^ 2) *
        (α t * derivWithin β (Icc 0 1) t - β t * derivWithin α (Icc 0 1) t)) := by
  set D := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z
  have hr : range (𝓡∂ 3) ∈ nhds z := by
    rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
    exact h0
  have hval : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)), r ∈ Icc (0 : ℝ) 1 →
      A (projIcc 0 1 zero_le_one r) (collarMap c z) ![D w] =
        (2 * Real.pi * Complex.I * (α r * w 1 + β r * w 2)) •
          Matrix.diagonal ![(1 : ℂ), -1] := by
    intro r w hr'
    set P := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1))
      collarPoint (range (𝓡∂ 3)) z
    have hD : D w = mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c (collarPoint z) (P w) := by
      show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z w = _
      rw [← mfderivWithin_of_mem_nhds hr, mfderivWithin_collarMap hc h0.le]
      rfl
    rw [hD]
    refine (hnormal _ (collarPoint z) (P w)).trans ?_
    have e : (P w).1 = (w 1, w 2) := (mfderivWithin_collarPoint h0.le h w).1
    rw [projIcc_of_mem zero_le_one hr']
    show (2 * Real.pi * Complex.I * (α r * ((P w).1.1 : ℝ) + β r * ((P w).1.2 : ℝ))) • _ = _
    rw [e]
  have hvel : ∀ w : EuclideanSpace ℝ (Fin 3),
      velocity A t (collarMap c z) ![D w] =
        (2 * Real.pi * Complex.I * (derivWithin α (Icc 0 1) t * w 1 +
          derivWithin β (Icc 0 1) t * w 2)) • Matrix.diagonal ![(1 : ℂ), -1] := by
    intro w
    have h1 := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 2) (Fin 2) ℂ) ![D w]).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_velocity hA (collarMap c z) ht)
    have h2 : HasDerivWithinAt (fun r => (2 * Real.pi * Complex.I * (α r * w 1 + β r * w 2)) •
        Matrix.diagonal ![(1 : ℂ), -1])
        ((2 * Real.pi * Complex.I * (derivWithin α (Icc 0 1) t * w 1 +
          derivWithin β (Icc 0 1) t * w 2)) • Matrix.diagonal ![(1 : ℂ), -1]) (Icc 0 1) t :=
      ((((hα.differentiableOn (by simp)) t ht).hasDerivWithinAt.mul_const _).add
        (((hβ.differentiableOn (by simp)) t ht).hasDerivWithinAt.mul_const _) |>.const_mul
          (2 * Real.pi * Complex.I)).smul_const _
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1
      (h2.congr (fun r hr' => hval r w hr') (hval t w ht))
  rw [transgressionForm, Manifold.wedgeOne_apply_one, mulForm_apply, mulForm_apply, hval t u ht,
    hval t v ht, hvel u, hvel v]
  exact trace_diag_mul_sub _ _ _ _ _ _ _ _

/-- The holonomy of a connection in normal form along a segment on the boundary torus. -/
theorem Connection.IsInNormalForm.hasHolonomyAlong_segment {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)} {A : Connection (𝓡∂ 3) M G}
    {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} {a b : ℂ} (hA : A.IsInNormalForm c a b) (w : ℝ × ℝ) :
    A.HasHolonomyAlong (fun s => c ((s * w.1, s * w.2), 0))
      (Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * (a * w.1 + b * w.2)),
        Complex.exp (-(2 * Real.pi * Complex.I * (a * w.1 + b * w.2)))]) := by
  set L : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) ∞
      fun s : ℝ => (L s, (0 : Icc (0 : ℝ) 1)) :=
    L.contDiff.contMDiff.prodMk contMDiff_const
  have heq : (fun s : ℝ => c ((s * w.1, s * w.2), (0 : Icc (0 : ℝ) 1))) =
      c ∘ fun s : ℝ => (L s, (0 : Icc (0 : ℝ) 1)) := by
    funext s
    simp [L, Prod.smul_def]
  rw [heq, ← exp_smul_diagonal]
  refine A.hasHolonomyAlong_of_forall_eq (hA.1.1.comp hγ).contMDiffOn fun s hs => ?_
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1))
      (fun r : ℝ => (L r, (0 : Icc (0 : ℝ) 1))) s
      (L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) :=
    L.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const _ _)
  have h := (((hA.1.1 _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hd).hasMFDerivWithinAt
    (s := Icc (0 : ℝ) 1) |>.mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt
  rw [h]
  refine (hA.2 _ ((L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) (1 : ℝ))).trans ?_
  simp [L]

/-- **The variation formula of Kirk and Klassen.**

Route: the source quotes the formula, which comes from Stokes' theorem along the path.  The first
variation along flat connections is `Gauge.hasDerivWithinAt_csDensity_apply`, integrated by
`Gauge.chernSimons_sub_eq_intervalIntegral`; Stokes' theorem is used for forms that vanish near the
boundary (`Manifold.integral_extDeriv_eq_zero_of_eventually_zero`), so that the boundary term is
computed with a cutoff in the collar (`Gauge.integral_extDeriv_eq_of_collar`, sign by
`Gauge.frameSign_mfderiv_collarMap`) in place of an integral over the boundary torus; the holonomies
are read from the normal form by `Gauge.Connection.hasHolonomyAlong_of_forall_eq`, and their
representations are a path by `Gauge.exists_continuous_hasHolonomy`. -/
theorem chernSimons_sub_eq_integral_of_normalForm_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (oM : Manifold.Orientation (𝓡∂ 3) M)
    (ι : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι) (_hιe : Topology.IsEmbedding ι)
    (hιr : Set.range ι = T.exterior) (hιo : oM.Preserves (Manifold.sphereOrientation 3) ι)
    (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) (hcollar : T.IsPeripheralCollar (𝓡∂ 3) ι c)
    (α β : ℝ → ℂ) (hα : ContDiffOn ℝ ∞ α (Icc 0 1)) (hβ : ContDiffOn ℝ ∞ β (Icc 0 1))
    (A : Icc (0 : ℝ) 1 →
      Connection (𝓡∂ 3) M (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : Manifold.IsSmoothForm ((𝓡∂ 1).prod (𝓡∂ 3))
      (fun p : Icc (0 : ℝ) 1 × M => (A p.1 p.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))))
    (hflat : ∀ t, (A t).IsFlat)
    (hnormal : ∀ t : Icc (0 : ℝ) 1, (A t).IsInNormalForm c (α t) (β t)) :
    let diag : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z => Matrix.diagonal ![Complex.exp z, Complex.exp (-z)]
    (∀ t : Icc (0 : ℝ) 1, ∃ g : GL (Fin 2) ℂ,
      (A t).HasHolonomyAlong (fun s => c ((s, 0), 0))
        (g.1 * diag (2 * Real.pi * Complex.I * α t) * g⁻¹.1) ∧
      (A t).HasHolonomyAlong (fun s => c ((0, s), 0))
        (g.1 * diag (2 * Real.pi * Complex.I * β t) * g⁻¹.1)) ∧
    (∀ x₀ : M, ∃ ρ : Icc (0 : ℝ) 1 → FundamentalGroup M x₀ →*
        MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ),
      (∀ t, (A t).HasHolonomy x₀ (ρ t)) ∧ ∀ γ, Continuous fun t => ρ t γ) ∧
    chernSimons oM (A 1) - chernSimons oM (A 0) =
      -2 * (∫ t in (0 : ℝ)..1, β t * deriv α t) + α 1 * β 1 - α 0 * β 0 ∧
    (α 0 * β 0 = α 1 * β 1 → chernSimons oM (A 1) - chernSimons oM (A 0) =
      -2 * ∫ t in (0 : ℝ)..1, β t * deriv α t) := by
  have hcb := hcollar.boundary_eq
  obtain ⟨⟨hc, hcd, hcp, -, -⟩, -, -, hcμ, hcl, -, -, -⟩ := hcollar
  set k : ℝ → ℂ := fun t => -(8 * Real.pi ^ 2) *
    (α t * derivWithin β (Icc 0 1) t - β t * derivWithin α (Icc 0 1) t)
  have hbdry : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.integral (𝓡∂ 3) oM (Manifold.extDeriv (𝓡∂ 3) (transgressionForm A t)) = k t := by
    intro t ht
    refine integral_extDeriv_eq_of_collar hc hcd hcp hcb oM
      (fun z h0 h => frameSign_mfderiv_collarMap T hT oM hι hιr hιo hc hcd hcμ hcl h0 h)
      (isSmoothForm_transgressionForm hA ht) fun z h0 h u v =>
        transgressionForm_collarMap hc hα hβ hA (fun t => (hnormal t).2) ht h0 h u v
  have hE : 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hmain : chernSimons oM (A 1) - chernSimons oM (A 0) =
      -2 * (∫ t in (0 : ℝ)..1, β t * deriv α t) + α 1 * β 1 - α 0 * β 0 := by
    refine (chernSimons_sub_eq_intervalIntegral hA oM hflat hE).trans ?_
    rw [intervalIntegral.integral_congr (g := k) fun t ht => hbdry t (by
        rwa [uIcc_of_le zero_le_one] at ht),
      intervalIntegral.integral_const_mul, intervalIntegral_mul_sub_mul hα hβ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  refine ⟨fun t => ⟨1, by simpa using (hnormal t).hasHolonomyAlong_segment (1, 0),
      by simpa using (hnormal t).hasHolonomyAlong_segment (0, 1)⟩,
    exists_continuous_hasHolonomy hA hflat, hmain, fun h => ?_⟩
  rw [hmain, h]
  ring

/-- **The changes of the volume and of the real Chern–Simons invariant.**  In the setting of the
variation formula let `m = e^{2πiα(t)}` and `l = e^{-2πiβ(t)}` be the eigenvalues of the holonomies
of `A t` around the meridian `μ` and the reversed longitude `-λ`, which runs along the knot.  The
volume of `A t`, the integral of the pull-back `vol t` of the volume form `dx dy dt / t³` of
hyperbolic space by the developing maps `y ↦ h(y) · (0, 1)`, `dh = h A t`, is
`4π² Im (CS(A t) - ᾱ β)` and changes by `2 ∫ (-log |l| d(arg m) + log |m| d(arg l))`; the real
Chern–Simons invariant `-2 Re (CS(A t) - ᾱ β)` changes by
`-(1/π²) ∫ (log |m| d(log |l|) + arg l d(arg m))`.

These are the formulas (5.6) on p. 39 of Gukov's paper, integrated, with
`Vol + 2π² i CS = -4π² i (CS(A) - ᾱ β)` for a hyperbolic metric. -/
theorem volume_sub_eq_integral_of_normalForm
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (oM : Manifold.Orientation (𝓡∂ 3) M)
    (ι : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : Set.range ι = T.exterior) (hιo : oM.Preserves (Manifold.sphereOrientation 3) ι)
    (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) (hcollar : T.IsPeripheralCollar (𝓡∂ 3) ι c)
    (α β : ℝ → ℂ) (hα : ContDiffOn ℝ ∞ α (Icc 0 1)) (hβ : ContDiffOn ℝ ∞ β (Icc 0 1))
    (A : Icc (0 : ℝ) 1 →
      Connection (𝓡∂ 3) M (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : Manifold.IsSmoothForm ((𝓡∂ 1).prod (𝓡∂ 3))
      (fun p : Icc (0 : ℝ) 1 × M => (A p.1 p.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))))
    (hflat : ∀ t, (A t).IsFlat)
    (hnormal : ∀ t : Icc (0 : ℝ) 1, (A t).IsInNormalForm c (α t) (β t)) :
    let logm : ℝ → ℂ := fun t => 2 * Real.pi * Complex.I * α t
    let logl : ℝ → ℂ := fun t => -(2 * Real.pi * Complex.I * β t)
    let diag : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z => Matrix.diagonal ![Complex.exp z, Complex.exp (-z)]
    let Z : Icc (0 : ℝ) 1 → ℂ := fun t => chernSimons oM (A t) - conj (α t) * β t
    let cs : Icc (0 : ℝ) 1 → ℝ := fun t => -2 * (Z t).re
    (∀ t : Icc (0 : ℝ) 1, ∃ g : GL (Fin 2) ℂ,
      (A t).HasHolonomyAlong (fun s => c ((s, 0), 0)) (g.1 * diag (logm t) * g⁻¹.1) ∧
      (A t).HasHolonomyAlong (fun s => c ((0, -s), 0)) (g.1 * diag (logl t) * g⁻¹.1)) ∧
    ∃ vol : Icc (0 : ℝ) 1 → (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 3]→L[ℝ] ℝ,
      (∀ t x, ∃ (U : Set M) (h : M → Matrix.SpecialLinearGroup (Fin 2) ℂ), IsOpen U ∧ x ∈ U ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (fun y => (h y).1) U ∧
        let p : M → ℂ × ℝ := fun y => (Hyperbolic.poincareExtension (h y) ⟨(0, 1), one_pos⟩).1
        ∀ y ∈ U, (∀ w, mfderiv (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => (h y).1) y w =
            (h y).1 * A t y ![w]) ∧
          ∀ v, vol t y v = (Matrix.of fun i => mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ)
            (fun y => ![(p y).1.re, (p y).1.im, (p y).2]) y (v i)).det / (p y).2 ^ 3) ∧
      (∀ t, Manifold.integral (𝓡∂ 3) oM (vol t) = 4 * Real.pi ^ 2 * (Z t).im) ∧
      Manifold.integral (𝓡∂ 3) oM (vol 1) - Manifold.integral (𝓡∂ 3) oM (vol 0) =
        2 * (∫ t in (0 : ℝ)..1,
          -(logl t).re * (deriv logm t).im + (logm t).re * (deriv logl t).im) ∧
      cs 1 - cs 0 = -(1 / Real.pi ^ 2) * ∫ t in (0 : ℝ)..1,
        (logm t).re * (deriv logl t).re + (logl t).im * (deriv logm t).im := by
  have hvol := fun t : Icc (0 : ℝ) 1 =>
    four_pi_sq_mul_im_chernSimons_sub T hT oM hι hιo hcollar (hflat t) (hnormal t)
  obtain ⟨-, -, hmain, -⟩ := chernSimons_sub_eq_integral_of_normalForm_proved K T hT oM ι hι hιe
    hιr hιo c hcollar α β hα hβ A hA hflat hnormal
  obtain ⟨h₁, h₂⟩ := boundaryTerm_sub_conj hα hβ (fun _ => rfl) (fun _ => rfl)
    (Δ := (chernSimons oM (A 1) - conj (α 1) * β 1) -
      (chernSimons oM (A 0) - conj (α 0) * β 0)) (by
    rw [intervalIntegral_mul_sub_mul hα hβ, ← hmain]
    ring)
  refine ⟨fun t => ⟨1, by simpa using (hnormal t).hasHolonomyAlong_segment (1, 0),
      by simpa using (hnormal t).hasHolonomyAlong_segment (0, -1)⟩,
    fun t => (A t).volumeForm, fun t x => (hflat t).exists_volumeForm_eq_pullback x,
    fun t => (hvol t).symm, ?_, ?_⟩
  · rw [← hvol, ← hvol, ← mul_sub, ← Complex.sub_im]
    exact h₁
  · rw [← mul_sub, ← Complex.sub_re]
    exact h₂

end Gauge
