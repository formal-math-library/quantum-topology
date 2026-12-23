/-
The radial primitive of a top form of ℝ⁴ and cones over simplices.
-/
import Canon.Lemmas.Analysis.AffineSimplex
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The radial primitive and cones

For a function `g` on `ℝ⁴` the three-form `(∫₀¹ t³ g (t y) dt) ι_y det` is a primitive of
`g · det`. When `g` is a directional derivative `∂_e ρ` it differs from `ρ ι_e det` by an exact
form. The Jacobian of the cone `(t, x) ↦ t f x` over a map `f` of a simplex to `ℝ⁴` is
`t³ det (f, ∂₁ f, ∂₂ f, ∂₃ f)`.

## Main definitions

* `RadialCone.detForm`: the determinant as a four-form on `ℝ⁴`.
* `RadialCone.sphereForm`: the three-form `ι_y det`.
* `RadialCone.coneForm g`: the radial primitive of `g · det`.
* `RadialCone.cone f`, `RadialCone.coneDomain`: the cone over `f` and the product of `(0, 1)` with
  the simplex.

## Main results

* `RadialCone.exists_extDeriv_eq_coneForm_sub`: the exactness.
* `RadialCone.det_fderiv_cone`: the Jacobian of a cone.
* `RadialCone.setIntegral_cone`: integrals of a continuous function along a cone are integrals of
  its radial primitive over the simplex.
-/

open MeasureTheory Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace RadialCone

/-- The determinant of four vectors of `ℝ⁴`. -/
def detForm : (Fin 4 → ℝ) [⋀^Fin 4]→L[ℝ] ℝ :=
  { (Pi.basisFun ℝ (Fin 4)).det with
    cont := by
      have e : ⇑((Pi.basisFun ℝ (Fin 4)).det) = fun v => Matrix.det fun i j => v j i := by
        funext v
        rw [Module.Basis.det_apply]
        rfl
      change Continuous ⇑((Pi.basisFun ℝ (Fin 4)).det)
      rw [e]
      exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp (continuous_apply j)) }

/-- The value of `detForm` is the determinant in the standard basis. -/
theorem detForm_apply (v : Fin 4 → (Fin 4 → ℝ)) : detForm v = (Pi.basisFun ℝ (Fin 4)).det v := rfl

/-- The standard basis of `ℝ⁴` as a family. -/
def frame : Fin 4 → (Fin 4 → ℝ) := fun j => Pi.single j (1 : ℝ)

/-- The determinant of a vector followed by the standard basis without the vector `i`. -/
theorem detForm_vecCons_removeNth (i : Fin 4) (v : (Fin 4 → ℝ)) :
    detForm (Matrix.vecCons v (i.removeNth frame)) =
      (-1 : ℝ) ^ (i : ℕ) * v i := by
  have h := (Pi.basisFun ℝ (Fin 4)).det.neg_one_pow_smul_map_insertNth i v
    (i.removeNth frame)
  rw [detForm_apply, ← h, Fin.insertNth_removeNth]
  have e : frame = ⇑(Pi.basisFun ℝ (Fin 4)) := by
    funext j
    simp [frame]
  have hv : (Pi.basisFun ℝ (Fin 4)).det (Function.update (Pi.basisFun ℝ (Fin 4)) i v) = v i := by
    rw [Module.Basis.det_apply]
    fin_cases i <;>
      simp [Module.Basis.toMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
        Function.update, Pi.basisFun_apply]
  rw [e, hv, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The three-form `ι_y det`. -/
def sphereForm : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ := detForm.curryLeft

/-- The integral `∫₀¹ t³ g (t y) dt`. -/
def radial (g : (Fin 4 → ℝ) → ℝ) (y : (Fin 4 → ℝ)) : ℝ := ∫ t in (0 : ℝ)..1, t ^ 3 * g (t • y)

/-- The radial primitive of `g · det`. -/
def coneForm (g : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ := fun y => radial
    g y • sphereForm y

/-- The radial integral of a smooth function is smooth. -/
theorem contDiff_radial {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (radial g) := by
  have h : ContDiffOn ℝ ∞ (fun q : (Fin 4 → ℝ) × ℝ => q.2 ^ 3 * g (q.2 • q.1)) univ :=
    ((contDiff_snd.pow 3).mul (hg.comp (contDiff_snd.smul contDiff_fst))).contDiffOn
  exact contDiffOn_univ.1 (StarConvexPrimitive.contDiffOn_parametric_intervalIntegral isOpen_univ
    isOpen_univ (fun _ _ _ _ => mem_univ _) h)

/-- The derivative of the radial integral along the position vector: Euler's relation. -/
theorem fderiv_radial_self {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (y : (Fin 4 → ℝ)) :
    fderiv ℝ (radial g) y y + 4 * radial g y = g y := by
  let F : (Fin 4 → ℝ) × ℝ → ℝ := fun q => q.2 ^ 3 * g (q.2 • q.1)
  have hF : ContDiff ℝ ∞ F := (contDiff_snd.pow 3).mul (hg.comp (contDiff_snd.smul contDiff_fst))
  have hd := StarConvexPrimitive.hasFDerivAt_intervalIntegral isOpen_univ
    (hF.of_le (by simp)).contDiffOn (x₀ := y) fun _ _ => mem_univ _
  have hval : ∀ t : ℝ, (fderiv ℝ F (y, t)).comp (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ) y =
      t ^ 3 * fderiv ℝ g (t • y) (t • y) := by
    intro t
    have h1 : HasFDerivAt (fun z : (Fin 4 → ℝ) => F (z, t))
        ((fderiv ℝ F (y, t)).comp (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ)) y :=
      ((hF.differentiable (by simp)) _).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)
    have h2 : HasFDerivAt (fun z : (Fin 4 → ℝ) => F (z, t))
        (t ^ 3 • (fderiv ℝ g (t • y)).comp (t • ContinuousLinearMap.id ℝ (Fin 4 → ℝ))) y :=
      (((hg.differentiable (by simp)) _).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_smul t)).const_mul (t ^ 3)
    rw [h1.unique h2]
    simp
  have hc : Continuous fun t : ℝ => (fderiv ℝ F (y, t)).comp
      (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  have he : fderiv ℝ (radial g) y y = ∫ t in (0 : ℝ)..1, t ^ 3 * fderiv ℝ g (t • y) (t • y) := by
    rw [show fderiv ℝ (radial g) y = _ from hd.fderiv,
      ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
    simp only [hval]
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 4 * g (t • y))
      (4 * (t ^ 3 * g (t • y)) + t ^ 3 * fderiv ℝ g (t • y) (t • y)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => g (t • y)) (fderiv ℝ g (t • y) y) t :=
      ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id' t).smul_const y)
    have h2 := (hasDerivAt_pow 4 t).fun_mul h1
    refine h2.congr_deriv ?_
    simp only [map_smul, smul_eq_mul]
    push_cast
    ring
  have hgc := hg.continuous
  have hdc := hg.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hi1 : Continuous fun t : ℝ => 4 * (t ^ 3 * g (t • y)) := by fun_prop
  have hi2 : Continuous fun t : ℝ => t ^ 3 * fderiv ℝ g (t • y) (t • y) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hder t) ((hi1.add hi2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ← he] at h
  simp only [one_pow, one_smul, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero] at h
  unfold radial at h ⊢
  linarith

/-- For a smooth function `ρ` and a vector `e`, the radial primitive of `∂_e ρ · det` differs from
`ρ ι_e det` by the exterior derivative of a smooth two-form. -/
theorem exists_extDeriv_eq_coneForm_sub {ρ : (Fin 4 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (e : (Fin 4 → ℝ)) :
    ∃ θ : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ θ ∧
      ∀ y, extDeriv θ y = coneForm (fun z => fderiv ℝ ρ z e) y - ρ y • sphereForm e := by
  let g : (Fin 4 → ℝ) → ℝ := fun z => fderiv ℝ ρ z e
  have hg : ContDiff ℝ ∞ g := (hρ.fderiv_right (by simp)).clm_apply contDiff_const
  let β : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ := fun y => coneForm g y - ρ y • sphereForm e
  let Ω : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ := detForm.curryLeft
  have hβ : ContDiff ℝ ∞ β :=
    ((contDiff_radial hg).smul Ω.contDiff).sub (hρ.smul contDiff_const)
  have hclosed : ∀ y, extDeriv β y = 0 := by
    intro y
    have hd : HasFDerivAt β (radial g y • Ω + (fderiv ℝ (radial g) y).smulRight (Ω y) -
        (fderiv ℝ ρ y).smulRight (Ω e)) y :=
      (((contDiff_radial hg).differentiable (by simp) y).hasFDerivAt.smul Ω.hasFDerivAt).sub
        (((hρ.differentiable (by simp)) y).hasFDerivAt.smul_const (Ω e))
    let b := Pi.basisFun ℝ (Fin 4)
    have hzero : extDeriv β y frame = 0 := by
      rw [extDeriv, hd.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      have hterm : ∀ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
          ((radial g y • Ω + (fderiv ℝ (radial g) y).smulRight (Ω y) -
            (fderiv ℝ ρ y).smulRight (Ω e)) (frame i))
              (i.removeNth frame) =
            radial g y + fderiv ℝ (radial g) y (Pi.single i 1) * y i -
              fderiv ℝ ρ y (Pi.single i 1) * e i := by
        intro i
        show (-1 : ℤ) ^ (i : ℕ) •
          (radial g y * detForm (Matrix.vecCons (Pi.single i 1) _) +
            fderiv ℝ (radial g) y (Pi.single i 1) * detForm (Matrix.vecCons y _) -
              fderiv ℝ ρ y (Pi.single i 1) * detForm (Matrix.vecCons e _)) = _
        rw [detForm_vecCons_removeNth, detForm_vecCons_removeNth, detForm_vecCons_removeNth,
          Pi.single_eq_same, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        have hs : ((-1 : ℝ) ^ (i : ℕ)) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
          rw [← mul_pow]
          simp
        linear_combination (radial g y + fderiv ℝ (radial g) y (Pi.single i 1) * y i -
          fderiv ℝ ρ y (Pi.single i 1) * e i) * hs
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      have hsum : ∀ (L : (Fin 4 → ℝ) →L[ℝ] ℝ) (v : (Fin 4 → ℝ)), ∑ i, L (Pi.single i 1) * v i = L v
          := by
        intro L v
        conv_rhs => rw [pi_eq_sum_univ' v]
        simp [mul_comm, map_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := fderiv_radial_self hg y
      show ((4 : ℕ) : ℝ) * radial g y + fderiv ℝ (radial g) y y - g y = 0
      push_cast
      linarith
    have h := (extDeriv β y).toAlternatingMap.eq_smul_basis_det b
    have hb : (⇑b : Fin 4 → (Fin 4 → ℝ)) = frame := by
      funext j
      simp [b, frame]
    ext v
    have hv := DFunLike.congr_fun h v
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap, hb,
      hzero, zero_smul] at hv
    exact hv
  obtain ⟨θ, hθ, hdθ⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_univ
    (starConvex_univ (0 : (Fin 4 → ℝ))) hβ.contDiffOn fun x _ => hclosed x
  exact ⟨θ, contDiffOn_univ.1 hθ, fun y => hdθ y (mem_univ y)⟩

/-- The cone over a map of the simplex. -/
def cone (f : (Fin 3 → ℝ) → (Fin 4 → ℝ)) (p : (Fin 4 → ℝ)) : (Fin 4 → ℝ) := p 0 • f (Fin.tail p)

/-- The points `(t, x)` with `t ∈ (0, 1)` and `x` in the simplex. -/
def coneDomain : Set (Fin 4 → ℝ) :=
  {p | p 0 ∈ Ioo (0 : ℝ) 1 ∧ Fin.tail p ∈ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}}

/-- The cone domain is measurable. -/
theorem measurableSet_coneDomain : MeasurableSet coneDomain :=
  (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
    ((AffineSimplex.isClosed 3).measurableSet.preimage
      (measurable_pi_lambda _ fun j => measurable_pi_apply j.succ))

/-- The density `det (f, ∂₁ f, ∂₂ f, ∂₃ f)`. -/
def jacobian (f : (Fin 3 → ℝ) → (Fin 4 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  sphereForm (f x) fun j => fderiv ℝ f x (Pi.single j 1)

variable {f : (Fin 3 → ℝ) → (Fin 4 → ℝ)} {V : Set (Fin 3 → ℝ)}

/-- The cone over a smooth map is differentiable and its Jacobian is `t³` times the density. -/
theorem det_fderiv_cone (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) {p : (Fin 4 → ℝ)}
    (hp : Fin.tail p ∈ V) :
    DifferentiableAt ℝ (cone f) p ∧
      (fderiv ℝ (cone f) p).det = p 0 ^ 3 * jacobian f (Fin.tail p) := by
  let π : (Fin 4 → ℝ) →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj
      j.succ
  have hfd : HasFDerivAt f (fderiv ℝ f (Fin.tail p)) (π p) :=
    ((hf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)).hasFDerivAt
  have hd : HasFDerivAt (cone f)
      (p 0 • (fderiv ℝ f (Fin.tail p)).comp π +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight
          (f (Fin.tail p))) p :=
    (hasFDerivAt_apply (0 : Fin 4) p).smul (hfd.comp p π.hasFDerivAt)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, ContinuousLinearMap.det]
  set L := p 0 • (fderiv ℝ f (Fin.tail p)).comp π +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (f (Fin.tail p))
  have hdet : LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      detForm (fun j => L (Pi.single j 1)) := by
    have h := (Pi.basisFun ℝ (Fin 4)).det_comp (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
        (Pi.basisFun ℝ (Fin 4))
    rw [Module.Basis.det_self, mul_one] at h
    rw [← h, detForm_apply]
    congr 1
    funext j
    simp
  rw [hdet]
  have hcols : (fun j => L (Pi.single j 1)) = fun j =>
      (Fin.cons 1 (fun _ => p 0) : Fin 4 → ℝ) j •
        Matrix.vecCons (f (Fin.tail p))
          (fun j => fderiv ℝ f (Fin.tail p) (Pi.single j 1)) j := by
    funext j
    induction j using Fin.cases with
    | zero =>
      have hz : π (Pi.single 0 1) = 0 := by
        funext l
        simp [π]
      simp [L, hz]
    | succ j =>
      have hj : π (Pi.single j.succ 1) = Pi.single j 1 := by
        funext l
        by_cases h : l = j
        · simp [π, h]
        · simp [π, h]
      simp [L, hj]
  rw [hcols]
  have h := detForm.toMultilinearMap.map_smul_univ (Fin.cons 1 fun _ => p 0)
    (Matrix.vecCons (f (Fin.tail p)) fun j => fderiv ℝ f (Fin.tail p) (Pi.single j 1))
  refine h.trans ?_
  rw [smul_eq_mul, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- Integrals along a cone of a continuous function, and of the indicator of `t < r`, reduced to
the simplex: the splitting of the cone domain. -/
theorem setIntegral_coneDomain {G : ℝ → (Fin 3 → ℝ) → ℝ}
    (hG : IntegrableOn (fun q : ℝ × (Fin 3 → ℝ) => G q.1 q.2)
      (Ioo (0 : ℝ) 1 ×ˢ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1})) :
    ∫ p in coneDomain, G (p 0) (Fin.tail p) =
      ∫ x in {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, ∫ t in (0 : ℝ)..1, G t x := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have e : coneDomain = MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0 ⁻¹'
      (Ioo (0 : ℝ) 1 ×ˢ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}) := by
    ext p
    simp [coneDomain, Fin.tail, MeasurableEquiv.piFinSuccAbove]
  rw [e]
  refine Eq.trans ?_ ((hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun q : ℝ × (Fin 3 → ℝ) => G q.1 q.2)
    (Ioo (0 : ℝ) 1 ×ˢ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1})).trans ?_)
  · refine setIntegral_congr_fun (e ▸ measurableSet_coneDomain) fun p _ => ?_
    simp [MeasurableEquiv.piFinSuccAbove]
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ∫ t in Ioo (0 : ℝ) 1, G t x = ∫ t in (0 : ℝ)..1, G t x
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- The density of a smooth map is continuous. -/
theorem continuousOn_jacobian (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) :
    ContinuousOn (jacobian f) V := by
  have h : ContinuousOn (fun x => Matrix.vecCons (f x)
      (fun j => fderiv ℝ f x (Pi.single j 1)) : (Fin 3 → ℝ) → Fin 4 → (Fin 4 → ℝ)) V := by
    refine continuousOn_pi.2 fun j => ?_
    induction j using Fin.cases with
    | zero => exact hf.continuousOn
    | succ j => exact (hf.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
  exact detForm.cont.comp_continuousOn h

/-- The integral of a continuous function along the cone against the Jacobian is the integral
of its radial primitive over the simplex. -/
theorem setIntegral_cone (hV : IsOpen V)
    (hsub : {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ⊆ V) (hf : ContDiffOn ℝ ∞ f V)
    {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ p in coneDomain, g (cone f p) * (fderiv ℝ (cone f) p).det =
      ∫ x in {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1},
        radial g (f x) * jacobian f x := by
  have e : ∀ p ∈ coneDomain, g (cone f p) * (fderiv ℝ (cone f) p).det =
      (fun t x => t ^ 3 * g (t • f x) * jacobian f x) (p 0) (Fin.tail p) := fun p hp => by
    rw [(det_fderiv_cone hV hf (hsub hp.2)).2]
    show g (p 0 • f (Fin.tail p)) * _ = _
    ring
  rw [setIntegral_congr_fun measurableSet_coneDomain e,
    setIntegral_coneDomain (G := fun t x => t ^ 3 * g (t • f x) * jacobian f x)]
  · refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x _ => ?_
    simp only [radial, ← intervalIntegral.integral_mul_const]
  · refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod (AffineSimplex.isCompact 3)) ?_)
      (prod_mono Ioo_subset_Icc_self subset_rfl)
    have hfs : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => f q.2)
        (Icc (0 : ℝ) 1 ×ˢ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}) :=
      (hf.continuousOn.mono hsub).comp continuous_snd.continuousOn fun q hq => hq.2
    exact ((continuous_fst.pow 3).continuousOn.mul
      (hg.comp_continuousOn (continuous_fst.continuousOn.smul hfs))).mul
        (((continuousOn_jacobian hV hf).mono hsub).comp continuous_snd.continuousOn
          fun q hq => hq.2)

end RadialCone
