/-
The change of the value of the deformed equation under changes of coordinates.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.DeformedLead
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PulledEquation
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMeasure
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Changes of coordinates of the deformed equation

The value `E = ∂u/∂s + L ∂u/∂t` of the equation of a deformed source measures the failure of the
differential of `u` to intertwine the two structures.  So when the source is changed by a
holomorphic map with derivative `c` and the target by a map with differential `G`, both carrying
the structures along, the new value is a linear map applied to the old one.  In fibre coordinates the
pulled back equations differ by this map conjugated with the fibre derivatives.

## Main definitions

* `BorderedFloer.Strips.changeFactor`, `BorderedFloer.Strips.valueFactor`: the factor.
* `BorderedFloer.Strips.pulledFactor`: the factor in fibre coordinates.

## Main results

* `BorderedFloer.Strips.deformedValue_change`: the change of the value.
* `BorderedFloer.Strips.jetExpr_change`: the change of the pulled back equation.
* `BorderedFloer.Strips.pulledStructure_comp`, `BorderedFloer.Strips.chartCoeff_intertwine`: a
  holomorphic change of the source and a change of charts carry the structures along.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter FloerAnalysis HeegaardFloer BorderedRiemannSurface StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

/-- The factor of a change of coordinates with derivative `c` as a number, the structure of the
target standing for `i`. -/
def changeFactor (S : ℂ →L[ℝ] ℂ) (c : ℂ) : ℂ :=
  ((c.re : ℂ) - ((S 1).re + Complex.I) * (c.im / (S 1).im : ℝ)) * (Complex.I - (S 1).re) /
    (Complex.I - (c⁻¹ * S c).re)

/-- The linear map that changes the value of the equation. -/
def valueFactor (A S : ℂ →L[ℝ] ℂ) (c : ℂ) (G : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  G.comp ((changeFactor S c).re • ContinuousLinearMap.id ℝ ℂ + (changeFactor S c).im • A)

/-- A structure of the plane does not fix the real line. -/
theorem im_apply_one_ne_zero {S : ℂ →L[ℝ] ℂ} (hS : ∀ v, S (S v) = -v) : (S 1).im ≠ 0 := by
  intro h
  have h1 : S 1 = (S 1).re • (1 : ℂ) := by apply Complex.ext <;> simp [h]
  have h2 := congrArg Complex.re (hS 1)
  rw [h1, map_smul, h1] at h2
  simp at h2
  nlinarith [sq_nonneg (S 1).re]

private theorem I_sub_real_ne_zero (p : ℝ) : Complex.I - (p : ℂ) ≠ 0 := fun h => by
  simpa using congrArg Complex.im h

/-- **The change of the value.**  When `M` is changed to `G ∘ M ∘ c`, the structure of the source
to the one that `c` carries to `S` and that of the target to `A'` with `A' G = G A`, the value of
the equation is changed by the factor. -/
theorem deformedValue_change {A A' S S' G : ℂ →L[ℝ] ℂ} {c : ℂ} (hA : ∀ v, A (A v) = -v)
    (hA' : ∀ v, A' (A' v) = -v) (hS : ∀ v, S (S v) = -v) (hc : c ≠ 0)
    (hSc : ∀ v, c * S' v = S (c * v)) (hG : ∀ v, A' (G v) = G (A v)) (M : ℂ →L[ℝ] ℂ) :
    G (M c) + deformedLead A' S' (G (M (c * Complex.I))) =
      valueFactor A S c G (M 1 + deformedLead A S (M Complex.I)) := by
  have hS' : S' 1 = c⁻¹ * S c := by
    have h := hSc 1
    rw [mul_one] at h
    rw [← h, inv_mul_cancel_left₀ hc]
  set p := (S 1).re
  set q := (S 1).im
  set p' := (S' 1).re
  set q' := (S' 1).im
  have hq : q ≠ 0 := im_apply_one_ne_zero hS
  have hp : (1 + p ^ 2) ≠ 0 := by positivity
  have hp' : (1 + p' ^ 2) ≠ 0 := by positivity
  have hdec : ∀ v : ℂ, v = v.re • (1 : ℂ) + v.im • Complex.I := fun v => by
    simp [Complex.real_smul, Complex.re_add_im]
  have hS1 : S 1 = p • (1 : ℂ) + q • Complex.I := hdec _
  have hMS : M (S 1) = p • M 1 + q • M Complex.I := by rw [hS1, map_add, map_smul, map_smul]
  -- the failure at the image of `1`
  have hc' : S c = p' • c + q' • (c * Complex.I) := by
    rw [show S c = c * S' 1 by rw [hSc, mul_one], hdec (S' 1)]
    simp only [Complex.real_smul]
    ring
  have hMSc : M (S c) = p' • M c + q' • M (c * Complex.I) := by
    rw [hc', map_add, map_smul, map_smul]
  have hI : q • S Complex.I = -(1 + p ^ 2) • (1 : ℂ) - (p * q) • Complex.I := by
    have h := congrArg S hS1
    rw [hS, map_add, map_smul, map_smul, hS1] at h
    linear_combination (norm := module) -h
  have hMI : q • M (S Complex.I) = -(1 + p ^ 2) • M 1 - (p * q) • M Complex.I := by
    rw [← map_smul, hI, map_sub, map_smul, map_smul]
  set α := c.re - p * (c.im / q)
  set β := c.im / q
  have hΔ : M (S c) - A (M c) =
      α • (M (S 1) - A (M 1)) - β • A (M (S 1) - A (M 1)) := by
    rw [hdec c]
    simp only [map_add, map_sub, map_smul, hA]
    refine (smul_right_injective ℂ hq) ?_
    simp only [smul_add, smul_sub, smul_comm q c.im (M (S Complex.I)), hMI, hMS, map_add, map_smul,
      smul_neg, smul_smul, α, β]
    field_simp
    module
  -- both sides after `A' - p'`
  set κ := changeFactor S c
  have hκ : κ.re * p' + κ.im = α * p - β ∧ κ.re - κ.im * p' = α + β * p := by
    have h : κ * (Complex.I - (p' : ℂ)) =
        ((c.re : ℂ) - (p + Complex.I) * (β : ℝ)) * (Complex.I - p) := by
      simp only [κ, changeFactor, ← hS', p', p, β, q]
      exact div_mul_cancel₀ _ (I_sub_real_ne_zero _)
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [Complex.mul_re, Complex.mul_im] at hre him
    simp only [α, ← show β = c.im / q from rfl]
    exact ⟨by linear_combination -hre, by linear_combination him⟩
  have hinj : ∀ u w : ℂ, A' u - p' • u = A' w - p' • w → u = w := fun u w h => by
    have h1 := congrArg A' h
    simp only [map_sub, map_smul, hA'] at h1
    refine (smul_right_injective ℂ hp') ?_
    show (1 + p' ^ 2) • u = (1 + p' ^ 2) • w
    linear_combination (norm := module) -h1 - p' • h
  refine hinj _ _ ?_
  set E := M 1 + deformedLead A S (M Complex.I) with hE
  have hE1 : A E - p • E = -(M (S 1) - A (M 1)) := by
    have h2 : A (deformedLead A S (M Complex.I)) - p • deformedLead A S (M Complex.I) =
        -(q • M Complex.I) := by
      simp only [deformedLead, smul_apply, add_apply, ContinuousLinearMap.id_apply, map_smul,
        map_add, hA, p, q]
      match_scalars <;> field_simp <;> ring
    simp only [hE, map_add, hMS]
    linear_combination (norm := module) h2
  calc A' (G (M c) + deformedLead A' S' (G (M (c * Complex.I)))) -
        p' • (G (M c) + deformedLead A' S' (G (M (c * Complex.I))))
      = -G (M (S c) - A (M c)) := by
        simp only [map_sub, hMSc, map_add, map_smul, ← hG]
        simp only [deformedLead, smul_apply, add_apply, ContinuousLinearMap.id_apply, map_smul,
          map_add, hA', p', q']
        match_scalars <;> field_simp <;> ring
    _ = G (α • (A E - p • E) - β • A (A E - p • E)) := by
        rw [hΔ, hE1, map_neg, smul_neg, smul_neg, ← neg_sub', ← map_neg]
    _ = A' (valueFactor A S c G E) - p' • valueFactor A S c G E := by
        simp only [valueFactor, ContinuousLinearMap.comp_apply, hG, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, ← map_smul, ← map_sub]
        congr 1
        simp only [map_add, map_sub, map_smul, hA, smul_add, smul_sub, smul_neg, smul_smul]
        match_scalars
        all_goals first
          | linear_combination -hκ.2
          | linear_combination hκ.1

/-- A real-linear map of the plane as one of the vectors with one component. -/
def scalarMap (L : ℂ →L[ℝ] ℂ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  scalarEquiv.symm.toContinuousLinearMap.comp (L.comp scalarEquiv.toContinuousLinearMap)

/-- The value of such a map. -/
theorem scalarEquiv_scalarMap (L : ℂ →L[ℝ] ℂ) (v : Fin 1 → ℂ) :
    scalarEquiv (scalarMap L v) = L (scalarEquiv v) := by
  simp [scalarMap]

/-- The factor in fibre coordinates with derivatives `Pi`, `Pk`. -/
def pulledFactor (Pi Pk : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (F : ℂ →L[ℝ] ℂ) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  Pk.inverse.comp ((scalarMap F).comp Pi)

/-- **The change of the pulled back equation.**  Two sections whose images under the fibre
coordinates differ by a holomorphic change `T` of the source and the map `g` of the target have
pulled back equations that differ by the factor. -/
theorem jetExpr_change {Qi Qk : Type*} [NormedAddCommGroup Qi] [NormedSpace ℝ Qi]
    [NormedAddCommGroup Qk] [NormedSpace ℝ Qk] {Si Sk : Set (ℝ × ℝ)} (hSi : UniqueDiffOn ℝ Si)
    (hSk : UniqueDiffOn ℝ Sk) {Bi Bk : Set (Fin 1 → ℂ)} (hBi : IsOpen Bi) (hBk : IsOpen Bk)
    {Pi Pk : ℝ × ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ)}
    (hPi : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => Pi q.1 q.2) (Si ×ˢ Bi))
    (hPk : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => Pk q.1 q.2) (Sk ×ˢ Bk))
    (hPi' : ∀ x ∈ Si, ∀ v ∈ Bi, (fderiv ℝ (Pi x) v).IsInvertible)
    (hPk' : ∀ x ∈ Sk, ∀ v ∈ Bk, (fderiv ℝ (Pk x) v).IsInvertible)
    {ji : TR.LeadCoeff 1 Qi} {jk : TR.LeadCoeff 1 Qk} {bi : Qi} {bk : Qk}
    {ηi ηk : ℝ × ℝ → (Fin 1 → ℂ)} {T : ℂ → ℂ} {g : ℂ → ℂ} {G : ℂ →L[ℝ] ℂ}
    {c : ℂ} {x : ℝ × ℝ} (hx : x ∈ Sk) (hT : HasDerivAt T c (Complex.equivRealProdCLM.symm x))
    (hc : c ≠ 0) (hTS : ∀ᶠ y in 𝓝[Sk] x, holoMap T y ∈ Si)
    (hηi : MapsTo ηi Si Bi) (hηk : MapsTo ηk Sk Bk)
    (hdi : DifferentiableWithinAt ℝ ηi Si (holoMap T x))
    (hdk : DifferentiableWithinAt ℝ ηk Sk x)
    (hg : HasFDerivAt g G (scalarEquiv (Pi (holoMap T x) (ηi (holoMap T x)))))
    (hrel : ∀ᶠ y in 𝓝[Sk] x,
      scalarEquiv (Pk y (ηk y)) = g (scalarEquiv (Pi (holoMap T y) (ηi (holoMap T y)))))
    {A A' S S' : ℂ →L[ℝ] ℂ}
    (hji : ji (holoMap T x) (bi, Pi (holoMap T x) (ηi (holoMap T x))) =
      scalarMap (deformedLead A S))
    (hjk : jk x (bk, Pk x (ηk x)) = scalarMap (deformedLead A' S'))
    (hA : ∀ v, A (A v) = -v) (hA' : ∀ v, A' (A' v) = -v) (hS : ∀ v, S (S v) = -v)
    (hSc : ∀ v, c * S' v = S (c * v)) (hG : ∀ v, A' (G v) = G (A v)) :
    TR.jetExpr (pullLead Pk jk) (pullZero Sk Pk jk) x
        (bk, ηk x, fderivWithin ℝ ηk Sk x (1, 0), fderivWithin ℝ ηk Sk x (0, 1)) =
      pulledFactor (fderiv ℝ (Pi (holoMap T x)) (ηi (holoMap T x))) (fderiv ℝ (Pk x) (ηk x))
        (valueFactor A S c G)
        (TR.jetExpr (pullLead Pi ji) (pullZero Si Pi ji) (holoMap T x)
          (bi, ηi (holoMap T x), fderivWithin ℝ ηi Si (holoMap T x) (1, 0),
            fderivWithin ℝ ηi Si (holoMap T x) (0, 1))) := by
  set y := holoMap T x
  have hy : y ∈ Si := hTS.self_of_nhdsWithin hx
  have hEk := pulled_equation (j := jk) hSk hBk hPk hPk' hx hηk hdk bk
  have hEi := pulled_equation (j := ji) hSi hBi hPi hPi' hy hηi hdi bi
  set Ui : ℝ × ℝ → (Fin 1 → ℂ) := fun z => Pi z (ηi z)
  set Di := fderivWithin ℝ Ui Si y
  have hUi : HasFDerivWithinAt Ui Di Si y := by
    refine DifferentiableWithinAt.hasFDerivWithinAt ?_
    exact DifferentiableWithinAt.comp (g := fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => Pi q.1 q.2) y
      ((hPi (y, ηi y) ⟨hy, hηi hy⟩).differentiableWithinAt (by simp))
      (differentiableWithinAt_id.prodMk hdi) fun z (hz : z ∈ Si) =>
        (⟨hz, hηi hz⟩ : (z, ηi z) ∈ Si ×ˢ Bi)
  have hT' : HasFDerivWithinAt (holoMap T) (planeMul c) Sk x :=
    (hasFDerivAt_holoMap hT).hasFDerivWithinAt
  have hcomp : HasFDerivWithinAt (fun z => scalarEquiv.symm (g (scalarEquiv (Ui (holoMap T z)))))
      (scalarEquiv.symm.toContinuousLinearMap.comp
        (G.comp (scalarEquiv.toContinuousLinearMap.comp (Di.comp (planeMul c))))) Sk x :=
    scalarEquiv.symm.hasFDerivAt.comp_hasFDerivWithinAt x (hg.comp_hasFDerivWithinAt x
      (scalarEquiv.hasFDerivAt.comp_hasFDerivWithinAt x
        (HasFDerivWithinAt.comp_of_tendsto (f := holoMap T) (g := Ui) x hUi hT'
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hT'.continuousWithinAt.tendsto hTS))))
  have hev : (fun z => Pk z (ηk z)) =ᶠ[𝓝[Sk] x]
      fun z => scalarEquiv.symm (g (scalarEquiv (Ui (holoMap T z)))) :=
    hrel.mono fun z hz => by simp only [Ui, ← hz, ContinuousLinearEquiv.symm_apply_apply]
  have hDk := (hcomp.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hx)).fderivWithin (hSk x hx)
  set M : ℂ →L[ℝ] ℂ := scalarEquiv.toContinuousLinearMap.comp
    (Di.comp Complex.equivRealProdCLM.toContinuousLinearMap)
  have h10 : planeMul c (1, 0) = Complex.equivRealProdCLM c := by
    simp [planeMul_apply, Complex.equivRealProdCLM_apply]
  have h01 : planeMul c (0, 1) = Complex.equivRealProdCLM (c * Complex.I) := by
    simp [planeMul_apply, Complex.equivRealProdCLM_apply]
  have hval : fderivWithin ℝ (fun z => Pk z (ηk z)) Sk x (1, 0) +
      jk x (bk, Pk x (ηk x)) (fderivWithin ℝ (fun z => Pk z (ηk z)) Sk x (0, 1)) =
      scalarMap (valueFactor A S c G) (Di (1, 0) + ji y (bi, Ui y) (Di (0, 1))) := by
    apply scalarEquiv.injective
    have h1 : M 1 = scalarEquiv (Di (1, 0)) := by simp [M, Complex.equivRealProdCLM_apply]
    have h2 : M Complex.I = scalarEquiv (Di (0, 1)) := by simp [M, Complex.equivRealProdCLM_apply]
    rw [hjk, show ji y (bi, Ui y) = scalarMap (deformedLead A S) from hji, scalarEquiv_scalarMap,
      map_add, map_add, scalarEquiv_scalarMap, scalarEquiv_scalarMap, ← h1, ← h2,
      ← deformedValue_change hA hA' hS hc hSc hG M, hDk]
    simp [M, h10, h01]
  rw [hEk, hEi] at hval
  have h := congrArg (fderiv ℝ (Pk x) (ηk x)).inverse hval
  rwa [(hPk' x hx _ (hηk hx)).inverse_apply_self] at h

/-- A holomorphic change of coordinates carries the pulled back structures along. -/
theorem pulledStructure_comp {F T : ℂ → ℂ} {z c : ℂ} (hF : DifferentiableAt ℝ F (T z))
    (hT : HasDerivAt T c z) (hc : c ≠ 0) (v : ℂ) :
    c * pulledStructure (F ∘ T) z v = pulledStructure F (T z) (c * v) := by
  obtain ⟨h1, h2⟩ := wirtinger_comp_holomorphic hF hT.differentiableAt
  rw [hT.deriv] at h1 h2
  simp only [pulledStructure_apply, h1, h2, map_mul]
  rw [mul_div_mul_comm, Complex.normSq_mul, map_div₀ Complex.normSq (conj c), Complex.normSq_conj,
    div_self (by simpa using hc), mul_one]
  field_simp

/-- A change of charts carries the coefficient of a structure along, and its differential is
invertible. -/
theorem chartCoeff_intertwine {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {φ ψ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (z : ℝ × ℝ)
    {y : E} (hy : y ∈ chartOverlap φ ψ) :
    (fderiv ℝ (ψ ∘ φ.symm) y).IsInvertible ∧ ∀ v,
      chartCoeff ψ J (z, ψ (φ.symm y)) (fderiv ℝ (ψ ∘ φ.symm) y v) =
        fderiv ℝ (ψ ∘ φ.symm) y (chartCoeff φ J (z, y) v) := by
  have hback : φ (ψ.symm (ψ (φ.symm y))) = y := by rw [ψ.left_inv hy.2, φ.right_inv hy.1]
  have hleft := fderiv_chartChange_comp hφ hψ hy
  have hright := fderiv_chartChange_comp hψ hφ (change_mem_chartOverlap hy)
  rw [hback] at hright
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse
    (g := fderiv ℝ (φ ∘ ψ.symm) (ψ (φ.symm y))) (ContinuousLinearMap.ext hright)
    (ContinuousLinearMap.ext hleft), fun v => ?_⟩
  rw [chartCoeff_change hφ hψ J z hy]
  exact (hright _).symm

end BorderedFloer.Strips
