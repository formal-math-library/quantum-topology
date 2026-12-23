/-
A gauge carrying the standard complex structure to a family of tamed complex structures on the
strip, preserving real vectors on the edges.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The gauge of a family of tamed complex structures

For a `C^n` family `J(τ, s, t)` of complex structures of `ℂ^d`, `τ, s ∈ [0, 1]`, that starts at
`i`, each tamed together with `i` by a form for which real vectors are isotropic on the edges
`s = 0, 1`, there are invertible maps `G(τ, s, t)` with `G ∘ i = J ∘ G`, equal to the identity at
`τ = 0` and on the real vectors of the edges.  So `∂_s + J ∂_t` becomes `∂_s + i ∂_t` up to a term
of order zero, with unchanged boundary condition.

## Main result

* `FloerAnalysis.exists_gaugeFamily`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

namespace Gauge

variable {d : ℕ}

/-- Multiplication by `i` on `ℂ^d`, as a real linear map. -/
def mulI (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ

/-- Multiplication by `i`, applied. -/
@[simp]
theorem mulI_apply (v : (Fin d → ℂ)) : mulI d v = Complex.I • v := rfl

/-- The vector of real parts, inside `ℂ^d`. -/
def realPart (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    (Complex.ofRealCLM.comp Complex.reCLM).comp (ContinuousLinearMap.proj k)

/-- The vector of imaginary parts, inside `ℂ^d`. -/
def imagPart (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    (Complex.ofRealCLM.comp Complex.imCLM).comp (ContinuousLinearMap.proj k)

/-- The real part, applied. -/
@[simp]
theorem realPart_apply (v : (Fin d → ℂ)) (k : Fin d) : realPart d v k = ((v k).re : ℂ) := rfl

/-- The imaginary part, applied. -/
@[simp]
theorem imagPart_apply (v : (Fin d → ℂ)) (k : Fin d) : imagPart d v k = ((v k).im : ℂ) := rfl

/-- The interior gauge `(1 - J i) / 2`. -/
def interiorMap (J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (2⁻¹ : ℝ) • (1 - J.comp (mulI d))

/-- The edge gauge `x + i y ↦ x + J y`. -/
def edgeMap (J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    realPart d + J.comp (imagPart d)

/-- The complex linear correction `((1 - J i) / 2)⁻¹ (x + i y ↦ x + J y)`. -/
def correction (J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    Ring.inverse (interiorMap J) * edgeMap J

/-- The interior gauge carries `i` to `J`. -/
theorem interiorMap_I {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : ∀ v, J (J v) = -v)
    (v : (Fin d → ℂ)) :
    interiorMap J (Complex.I • v) = J (interiorMap J v) := by
  simp [interiorMap, hJ, smul_smul, add_comm]

/-- The edge gauge carries `i` to `J`. -/
theorem edgeMap_I {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : ∀ v, J (J v) = -v) (v : (Fin d → ℂ)) :
    edgeMap J (Complex.I • v) = J (edgeMap J v) := by
  have h1 : realPart d (Complex.I • v) = -imagPart d v := by
    ext k
    simp
  have h2 : imagPart d (Complex.I • v) = realPart d v := by
    ext k
    simp
  simp [edgeMap, h1, h2, hJ, add_comm]

/-- The edge gauge fixes real vectors. -/
theorem edgeMap_of_real (J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {v : (Fin d → ℂ)}
    (hv : ∀ k, (v k).im = 0) : edgeMap J v = v := by
  have h1 : imagPart d v = 0 := by
    ext k
    simp [hv k]
  have h2 : realPart d v = v := by
    funext k
    apply Complex.ext <;> simp [hv k]
  simp [edgeMap, h1, h2]

/-- At `J = i` the interior gauge is the identity. -/
theorem interiorMap_mulI : interiorMap (mulI d) = 1 := by
  ext v k
  simp [interiorMap, smul_smul]
  ring

/-- At `J = i` the edge gauge is the identity. -/
theorem edgeMap_mulI : edgeMap (mulI d) = 1 := by
  ext v k
  simp [edgeMap, mul_comm Complex.I, Complex.re_add_im]

/-- At `J = i` the correction is the identity. -/
theorem correction_mulI : correction (mulI d) = 1 := by
  simp [correction, interiorMap_mulI, edgeMap_mulI]

/-- An injective endomorphism of `ℂ^d` is a unit. -/
theorem isUnit_of_injective {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : ∀ v, L v = 0 → v = 0) :
    IsUnit L := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 h
  exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

variable {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A structure tamed by a form that also tames `i` has invertible interior gauge. -/
theorem isUnit_interiorMap (hJ : ∀ v, J (J v) = -v) {b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : ∀ v, v ≠ 0 → 0 < b v (Complex.I • v) ∧ 0 < b v (J v)) : IsUnit (interiorMap J) := by
  refine isUnit_of_injective fun v hv => by_contra fun hne => ?_
  have h1 : v = J (Complex.I • v) := by
    simpa [interiorMap, sub_eq_zero] using hv
  have h2 : J v = -(Complex.I • v) := by
    conv_lhs => rw [h1]
    exact hJ _
  have h3 := hb v hne
  rw [h2, map_neg] at h3
  linarith [h3.1, h3.2]

/-- A structure tamed by a form for which real vectors are isotropic has invertible edge gauge. -/
theorem isUnit_edgeMap {b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hb : ∀ v, v ≠ 0 → 0 < b v (J v))
    (hiso : ∀ x y : (Fin d → ℂ), (∀ k, (x k).im = 0) → (∀ k, (y k).im = 0) → b x y = 0) :
    IsUnit (edgeMap J) := by
  refine isUnit_of_injective fun v hv => ?_
  have hy : ∀ k, (imagPart d v k).im = 0 := fun k => by simp
  have hx : ∀ k, (realPart d v k).im = 0 := fun k => by simp
  have h1 : J (imagPart d v) = -realPart d v :=
      eq_neg_of_add_eq_zero_right (by simpa [edgeMap] using hv)
  have hy0 : imagPart d v = 0 := by
    by_contra hne
    have h2 := hb _ hne
    rw [h1, map_neg, hiso _ _ hy hx] at h2
    simp at h2
  have hx0 : realPart d v = 0 := by simpa [hy0] using h1.symm
  funext k
  have := congrFun hx0 k
  have := congrFun hy0 k
  apply Complex.ext <;> simp_all

/-- The correction commutes with `i`. -/
theorem correction_I (hJ : ∀ v, J (J v) = -v) (hQ : IsUnit (interiorMap J)) (v : (Fin d → ℂ)) :
    correction J (Complex.I • v) = Complex.I • correction J v := by
  have key : ∀ w, interiorMap J (correction J w) = edgeMap J w := fun w => by
    simp only [correction]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← mul_assoc,
      Ring.mul_inverse_cancel _ hQ, one_mul]
  refine ((ContinuousLinearMap.isUnit_iff_bijective).1 hQ).1 ?_
  rw [key, interiorMap_I hJ, key, edgeMap_I hJ]

/-- The correction is invertible. -/
theorem isUnit_correction (hQ : IsUnit (interiorMap J)) (hE : IsUnit (edgeMap J)) :
    IsUnit (correction J) :=
  hQ.ringInverse.mul hE

/-- A gauge at one point of an edge is the edge gauge. -/
theorem interiorMap_mul_correction (hQ : IsUnit (interiorMap J)) :
    interiorMap J * correction J = edgeMap J := by
  rw [correction, ← mul_assoc, Ring.mul_inverse_cancel _ hQ, one_mul]

/-- The cutoff that is `1` near `s = 0` and `0` from `1 / 2` on. -/
def cutoff₀ (s : ℝ) : ℝ := Real.smoothTransition (2 - 4 * s)

/-- The cutoff that is `1` near `s = 1` and `0` up to `1 / 2`. -/
def cutoff₁ (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 2)

/-- The cutoff at `s = 0` is smooth. -/
theorem contDiff_cutoff₀ {n : ℕ∞} : ContDiff ℝ n cutoff₀ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The cutoff at `s = 1` is smooth. -/
theorem contDiff_cutoff₁ {n : ℕ∞} : ContDiff ℝ n cutoff₁ :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The values of the two cutoffs at the two edges. -/
theorem cutoff_edges : cutoff₀ 0 = 1 ∧ cutoff₀ 1 = 0 ∧ cutoff₁ 0 = 0 ∧ cutoff₁ 1 = 1 :=
  ⟨Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)⟩

/-- A parameter in `[0, 1]` times a cutoff stays in `[0, 1]`. -/
theorem mul_cutoff_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    τ * cutoff₀ s ∈ Icc (0 : ℝ) 1 ∧ τ * cutoff₁ s ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg _),
    mul_le_one₀ hτ.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩,
   ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg _),
    mul_le_one₀ hτ.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩⟩

/-- The gauge as a function of the structures at a point and at the two points of the edges. -/
def tripleMap (a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
    ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  interiorMap a.1 * (correction a.2.1 * correction a.2.2)

/-- The point `(τ χ(s), e, t)` of the edge `s = e` that belongs to `(τ, s, t)`. -/
def edgePoint (χ : ℝ → ℝ) (e : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1 * χ q.2.1, e, q.2.2)

/-- The structures of a family at a point and at its two points of the edges. -/
def triple (J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  (J q, J (edgePoint cutoff₀ 0 q), J (edgePoint cutoff₁ 1 q))

/-- The gauge of a family. -/
def familyGauge (J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  tripleMap (triple J q)

/-- A family on `[0, 1] × [0, 1] × ℝ` of complex structures that starts at `i`, each tamed together
with `i` by a form for which real vectors are isotropic on the edges. -/
structure IsTamedFamily (J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  /-- The square is `-1`. -/
  sq : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, J (τ, s, t) (J (τ, s, t) v) = -v
  /-- The family starts at `i`. -/
  start : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, J (0, s, t) v = Complex.I • v
  /-- Taming, and the condition on the edges. -/
  tamed : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
    ∃ b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      (∀ v, v ≠ 0 → 0 < b v (Complex.I • v) ∧ 0 < b v (J (τ, s, t) v)) ∧
      (s = 0 ∨ s = 1 → ∀ x y : Fin d → ℂ, (∀ k, (x k).im = 0) → (∀ k, (y k).im = 0) →
        b x y = 0)

namespace IsTamedFamily

variable {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsTamedFamily J)
  {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ)

include h hτ hs

/-- The interior gauge of a member is invertible. -/
theorem isUnit_interior : IsUnit (interiorMap (J (τ, s, t))) := by
  obtain ⟨b, hb, -⟩ := h.tamed τ hτ s hs t
  exact isUnit_interiorMap (h.sq τ hτ s hs t) hb

/-- On an edge the edge gauge of a member is invertible. -/
theorem isUnit_edge (he : s = 0 ∨ s = 1) : IsUnit (edgeMap (J (τ, s, t))) := by
  obtain ⟨b, hb, hb'⟩ := h.tamed τ hτ s hs t
  exact isUnit_edgeMap (fun v hv => (hb v hv).2) (hb' he)

omit hs in
/-- The correction at the edge `s = 0` is invertible. -/
theorem isUnit_correction₀ (s : ℝ) :
    IsUnit (correction (J (edgePoint cutoff₀ 0 (τ, s, t)))) :=
  isUnit_correction (h.isUnit_interior (mul_cutoff_mem hτ s).1 (left_mem_Icc.2 zero_le_one) t)
    (h.isUnit_edge (mul_cutoff_mem hτ s).1 (left_mem_Icc.2 zero_le_one) t (.inl rfl))

omit hs in
/-- The correction at the edge `s = 1` is invertible. -/
theorem isUnit_correction₁ (s : ℝ) :
    IsUnit (correction (J (edgePoint cutoff₁ 1 (τ, s, t)))) :=
  isUnit_correction (h.isUnit_interior (mul_cutoff_mem hτ s).2 (right_mem_Icc.2 zero_le_one) t)
    (h.isUnit_edge (mul_cutoff_mem hτ s).2 (right_mem_Icc.2 zero_le_one) t (.inr rfl))

/-- The gauge is invertible. -/
theorem isUnit_familyGauge : IsUnit (familyGauge J (τ, s, t)) :=
  (h.isUnit_interior hτ hs t).mul ((h.isUnit_correction₀ hτ t s).mul (h.isUnit_correction₁ hτ t s))

/-- The gauge carries `i` to the structure. -/
theorem familyGauge_I (v : Fin d → ℂ) :
    familyGauge J (τ, s, t) (Complex.I • v) = J (τ, s, t) (familyGauge J (τ, s, t) v) := by
  simp only [familyGauge, triple, tripleMap, edgePoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [correction_I (h.sq _ (mul_cutoff_mem hτ s).2 1 h1 t)
      (h.isUnit_interior (mul_cutoff_mem hτ s).2 h1 t),
    correction_I (h.sq _ (mul_cutoff_mem hτ s).1 0 h0 t)
      (h.isUnit_interior (mul_cutoff_mem hτ s).1 h0 t),
    interiorMap_I (h.sq τ hτ s hs t)]

omit hτ in
/-- At `τ = 0` the gauge is the identity. -/
theorem familyGauge_start : familyGauge J (0, s, t) = 1 := by
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, J (0, s, t) = mulI d := fun s hs =>
    ContinuousLinearMap.ext fun v => h.start s hs t v
  simp [familyGauge, triple, tripleMap, edgePoint, hi s hs, hi 0 (left_mem_Icc.2 zero_le_one),
    hi 1 (right_mem_Icc.2 zero_le_one), interiorMap_mulI, correction_mulI]

omit hs in
/-- On the edges the gauge fixes real vectors. -/
theorem familyGauge_real {v : Fin d → ℂ} (hv : ∀ k, (v k).im = 0) :
    familyGauge J (τ, 0, t) v = v ∧ familyGauge J (τ, 1, t) v = v := by
  obtain ⟨e0, e3, e2, e1⟩ := cutoff_edges
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, J (0, s, t) = mulI d := fun s hs =>
    ContinuousLinearMap.ext fun v => h.start s hs t v
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · simp [familyGauge, triple, tripleMap, edgePoint, e0, e2, hi 1 h1, correction_mulI,
      interiorMap_mul_correction (h.isUnit_interior hτ h0 t), edgeMap_of_real _ hv]
  · simp [familyGauge, triple, tripleMap, edgePoint, e1, e3, hi 0 h0, correction_mulI,
      interiorMap_mul_correction (h.isUnit_interior hτ h1 t), edgeMap_of_real _ hv]

end IsTamedFamily

/-- The gauge as a function of three structures is smooth where its factors are defined. -/
theorem contDiffAt_tripleMap {n : ℕ∞}
    {a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))}
    (hb : IsUnit (interiorMap a.2.1)) (hc : IsUnit (interiorMap a.2.2)) :
    ContDiffAt ℝ n (tripleMap (d := d)) a := by
  have hQ : ContDiff ℝ n (interiorMap (d := d)) :=
    (contDiff_const.sub (contDiff_id.clm_comp contDiff_const)).const_smul (2⁻¹ : ℝ)
  have hE : ContDiff ℝ n (edgeMap (d := d)) :=
    contDiff_const.add (contDiff_id.clm_comp contDiff_const)
  have hK : ∀ b, IsUnit (interiorMap b) → ContDiffAt ℝ n (correction (d := d)) b := fun b hu => by
    obtain ⟨u, hu⟩ := hu
    have h := u.contDiffAt_ringInverse (n := n)
    rw [hu] at h
    exact (h.comp b hQ.contDiffAt).clm_comp hE.contDiffAt
  exact (hQ.contDiffAt.comp a contDiffAt_fst).clm_comp
    (((hK _ hb).comp a (contDiffAt_fst.comp a contDiffAt_snd)).clm_comp
      ((hK _ hc).comp a (contDiffAt_snd.comp a contDiffAt_snd)))

/-- The structures at a point and its points of the edges depend smoothly on the point. -/
theorem contDiffOn_triple {n : ℕ∞} {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : ContDiffOn ℝ n J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContDiffOn ℝ n (triple J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := by
  have he : ∀ (χ : ℝ → ℝ) (e : ℝ), ContDiff ℝ n χ → ContDiff ℝ n (edgePoint χ e) :=
    fun χ e hχ => (contDiff_fst.mul (hχ.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  exact hJ.prodMk ((hJ.comp (he _ 0 contDiff_cutoff₀).contDiffOn fun q hq =>
      ⟨(mul_cutoff_mem hq.1 _).1, left_mem_Icc.2 zero_le_one, trivial⟩).prodMk
    (hJ.comp (he _ 1 contDiff_cutoff₁).contDiffOn fun q hq =>
      ⟨(mul_cutoff_mem hq.1 _).2, right_mem_Icc.2 zero_le_one, trivial⟩))

/-- The gauge of a tamed family is as smooth as the family. -/
theorem contDiffOn_familyGauge {n : ℕ∞} {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsTamedFamily J) (hJ : ContDiffOn ℝ n J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContDiffOn ℝ n (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := by
  intro q hq
  have h1 : IsUnit (interiorMap (triple J q).2.1) :=
    h.isUnit_interior (mul_cutoff_mem hq.1 q.2.1).1 (left_mem_Icc.2 zero_le_one) q.2.2
  have h2 : IsUnit (interiorMap (triple J q).2.2) :=
    h.isUnit_interior (mul_cutoff_mem hq.1 q.2.1).2 (right_mem_Icc.2 zero_le_one) q.2.2
  exact ContDiffAt.comp_contDiffWithinAt (f := triple J) (g := tripleMap) q
    (contDiffAt_tripleMap h1 h2) (contDiffOn_triple hJ q hq)

end Gauge

open Gauge

/-- **The gauge of a family of tamed complex structures.** For a `C^n` tamed family `J(τ, s, t)`
there is a `C^n` family of invertible maps `G` with `G (i v) = J (G v)`, equal to the identity at
`τ = 0` and on real vectors at the edges, with `C^n` inverse, and not depending on `t` on each
range of `t` where `J` does not. -/
theorem exists_gaugeFamily {d : ℕ} {n : ℕ∞} {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsTamedFamily J)
    (hJs : ContDiffOn ℝ n J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) :
    ∃ G : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ n G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ContDiffOn ℝ n (fun q => Ring.inverse (G q)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, IsUnit (G (τ, s, t)) ∧
        ∀ v, G (τ, s, t) (Complex.I • v) = J (τ, s, t) (G (τ, s, t) v)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, G (0, s, t) = 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∀ v : Fin d → ℂ, (∀ k, (v k).im = 0) →
        G (τ, 0, t) v = v ∧ G (τ, 1, t) v = v) ∧
      ∀ t t' : ℝ, (∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, J (τ, s, t) = J (τ, s, t')) →
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, G (τ, s, t) = G (τ, s, t') := by
  refine ⟨familyGauge J, contDiffOn_familyGauge h hJs, fun q hq => ?_,
    fun τ hτ s hs t => ⟨h.isUnit_familyGauge hτ hs t, h.familyGauge_I hτ hs t⟩,
    fun s hs t => h.familyGauge_start hs t, fun τ hτ t v hv => h.familyGauge_real hτ t hv,
    fun t t' he τ hτ s hs => ?_⟩
  · obtain ⟨u, hu⟩ := h.isUnit_familyGauge hq.1 hq.2.1 q.2.2
    have hd := u.contDiffAt_ringInverse (n := n)
    rw [hu] at hd
    exact hd.comp_contDiffWithinAt q (contDiffOn_familyGauge h hJs q hq)
  · simp only [familyGauge, triple, edgePoint]
    rw [he τ hτ s hs, he _ (mul_cutoff_mem hτ s).1 0 (left_mem_Icc.2 zero_le_one),
      he _ (mul_cutoff_mem hτ s).2 1 (right_mem_Icc.2 zero_le_one)]

end FloerAnalysis
