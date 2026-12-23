/-
The pants centre with its three arms.
-/
import Canon.Lemmas.CassonGordon.Gadget.Centre
import Canon.Lemmas.CassonGordon.Gadget.PantsArm
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The pants centre as a centre of a gadget

In the coordinates `(τ, w)` of a leg the arm is `τ ↦ v = τ / (4 |τ| (|τ| + 1))` followed by the
point of the end, so it is a local diffeomorphism.  It carries the orientation of `ℂ²` to the
pull-back of the one of the coordinates: the region is connected, and at `(2, 0)` the differential
is diagonal with positive determinant.

## Main definitions and results

* `CassonGordon.PantsCentre.orientation`.
* `CassonGordon.PantsArm.isLocalDiffeomorphAt_map`, `preservesAt_map`.
* `CassonGordon.PantsCentre.centre`: the centre with three arms.
-/

open Set Function Topology Manifold Complex Filter
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ}

theorem bijective_mfderiv_proj (p : PantsCentre n a b) :
    Bijective (mfderiv (𝓡 4) (𝓡 4) proj p) :=
  ((isLocalDiffeomorph_proj p).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The orientation of the coordinates `(x, w)`. -/
def orientation : Manifold.Orientation (𝓡 4) (PantsCentre n a b) :=
  (Manifold.Orientation.euclidean 4).comap proj
    (isLocalDiffeomorph_proj.contMDiff.of_le (by simp)) bijective_mfderiv_proj

/-- The action keeps it. -/
theorem preserves_smul (g : rootsOfUnity n ℂ) :
    (orientation (a := a) (b := b)).Preserves orientation
      (g • · : PantsCentre n a b → PantsCentre n a b) := fun p => by
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ _ _ (g • p)) ?_
    ((isLocalDiffeomorph_proj.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiff_smul g p).mdifferentiableAt (by simp))
  exact (Manifold.Orientation.preserves_comap _ _ _ _ p).congr_of_eventuallyEq
    (Eventually.of_forall fun q => (proj_smul g q).symm)

end PantsCentre

namespace PantsArm

variable {n : ℕ} [NeZero n] {a b : ℤ} {e : PantsEnd} (A : PantsArm n a b e)

/-- The arm in the coordinates `(τ, w)` of its leg. -/
def chartMap (e : PantsEnd) (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  pairEquiv (e.point (p.1 / ((4 * ‖p.1‖ * (‖p.1‖ + 1) : ℝ) : ℂ)), p.2)

/-- An inverse of the arm in coordinates. -/
def chartInv (e : PantsEnd) (q : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (((1 / (4 * ‖e.coord (pairEquiv.symm q).1‖) - 1) / ‖e.coord (pairEquiv.symm q).1‖ : ℝ) *
    e.coord (pairEquiv.symm q).1, (pairEquiv.symm q).2)

omit [NeZero n] in
theorem proj_eq_chartMap {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) :
    pairEquiv (e.point (A.discCoord v), A.lineCoord v) = chartMap e (A.leg.coord v) := by
  have h1 : ‖(A.leg.coord v).1‖ = (‖Leg.fst v‖ - 1)⁻¹ := A.leg.norm_coord_fst hv
  have hr : (‖Leg.fst v‖ - 1 : ℝ) ≠ 0 := sub_ne_zero.2 (Leg.mem_region.1 hv).ne'
  have hr0 : ‖Leg.fst v‖ ≠ 0 := norm_ne_zero_iff.2 (Leg.fst_ne_zero hv)
  refine congrArg pairEquiv (Prod.ext (congrArg e.point ?_) rfl)
  rw [h1]
  show (discRadius v : ℂ) * Leg.unit v ^ A.order = Leg.unit v ^ A.order / _ / _
  rw [div_div, ← ofReal_mul, mul_comm, div_eq_mul_inv, ← ofReal_inv]
  congr 2
  rw [discRadius]
  field_simp
  ring_nf
  rw [mul_inv_cancel₀ hr0]

theorem isLocalDiffeomorphAt_chartMap (e : PantsEnd) {p₀ : ℂ × ℂ} (hp : p₀.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (chartMap e) p₀ := by
  let φ : ℂ → ℂ := fun τ => τ / ((4 * ‖τ‖ * (‖τ‖ + 1) : ℝ) : ℂ)
  have hφn : ∀ {τ : ℂ}, τ ≠ 0 → ‖φ τ‖ = 1 / (4 * (‖τ‖ + 1)) := fun {τ} hτ => by
    have := norm_pos_iff.2 hτ
    simp only [φ]
    rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hφ0 : ∀ {τ : ℂ}, τ ≠ 0 → φ τ ≠ 0 := fun {τ} hτ => by
    have := norm_pos_iff.2 hτ
    exact div_ne_zero hτ (ofReal_ne_zero.2 (by positivity))
  have hφd : ∀ {τ : ℂ}, τ ≠ 0 → ContDiffAt ℝ ∞ φ τ := fun {τ} hτ => by
    have := norm_pos_iff.2 hτ
    exact contDiffAt_id.mul ((ofRealCLM.contDiff.contDiffAt.comp τ
      ((contDiffAt_const.mul (contDiffAt_norm ℝ hτ)).mul
        ((contDiffAt_norm ℝ hτ).add contDiffAt_const))).inv (ofReal_ne_zero.2 (by positivity)))
  have hd : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ (chartMap e) p := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with p hp'
    have hpf : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => e.point (φ p.1)) p :=
      ContDiffAt.comp (g := e.point) (f := fun p : ℂ × ℂ => φ p.1) p
        (e.contDiffAt_point (hφ0 hp'))
        (ContDiffAt.comp (g := φ) (f := Prod.fst) p (hφd hp') contDiffAt_fst)
    exact pairEquiv.contDiff.contDiffAt.comp p (hpf.prodMk contDiffAt_snd)
  have hinv : chartInv e ∘ chartMap e =ᶠ[𝓝 p₀] id := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with p hp'
    have := norm_pos_iff.2 hp'
    have hn : ‖φ p.1‖ = 1 / (4 * (‖p.1‖ + 1)) := hφn hp'
    simp only [Function.comp_apply, chartInv, chartMap, pairEquiv.symm_apply_apply,
      PantsEnd.coord_point, id_eq]
    refine Prod.ext ?_ rfl
    show ((_ : ℝ) : ℂ) * φ p.1 = p.1
    rw [hn]
    simp only [φ]
    rw [← mul_div_assoc, div_eq_iff (ofReal_ne_zero.2 (by positivity)), mul_comm p.1]
    congr 2
    field_simp
    ring
  have hne : ‖e.coord (pairEquiv.symm (chartMap e p₀)).1‖ ≠ 0 := by
    rw [chartMap, pairEquiv.symm_apply_apply, PantsEnd.coord_point]
    exact norm_ne_zero_iff.2 (hφ0 hp)
  have hinvd : DifferentiableAt ℝ (chartInv e) (chartMap e p₀) := by
    have hx : (pairEquiv.symm (chartMap e p₀)).1 ≠ 0 := by
      rw [chartMap, pairEquiv.symm_apply_apply]
      have hn := hφn hp
      have hlt : ‖φ p₀.1‖ < 1 / 4 := by
        have := norm_pos_iff.2 hp
        rw [hn, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact (e.point_ne (hφ0 hp) hlt).1
    have hc : ContDiffAt ℝ ∞ (fun q => e.coord (pairEquiv.symm q).1) (chartMap e p₀) :=
      ContDiffAt.comp (g := e.coord) (f := fun q => (pairEquiv.symm q).1) (chartMap e p₀)
        (e.contDiffAt_coord hx) (contDiff_fst.comp pairEquiv.symm.contDiff).contDiffAt
    have hn := hc.norm ℝ (norm_ne_zero_iff.1 hne)
    have h1 : ContDiffAt ℝ ∞ (chartInv e) (chartMap e p₀) :=
      ((ofRealCLM.contDiff.contDiffAt.comp _ (((contDiffAt_const.div (contDiffAt_const.mul hn)
        (mul_ne_zero (by norm_num) hne)).sub contDiffAt_const).div hn hne)).mul hc).prodMk
        (contDiff_snd.comp pairEquiv.symm.contDiff).contDiffAt
    exact h1.differentiableAt (by simp)
  have hd0 := (hd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hcomp := (hinvd.hasFDerivAt.comp p₀ hd0).unique
    ((hasFDerivAt_id p₀).congr_of_eventuallyEq hinv)
  have hinj : Injective (fderiv ℝ (chartMap e) p₀) :=
    LeftInverse.injective (g := fderiv ℝ (chartInv e) (chartMap e p₀))
      fun x => congrArg (fun f : ℂ × ℂ →L[ℝ] _ => f x) hcomp
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective hd hd0 ⟨hinj, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (chartMap e) p₀).toLinearMap) ?_).1 hinj
  rw [finrank_euclideanSpace_fin, Module.finrank_prod, Complex.finrank_real_complex]

/-- **An arm is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_map {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ A.map v := by
  have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (chartMap e ∘ A.leg.coord) v :=
    IsLocalDiffeomorphAt.comp (𝓡 4) _ (A.leg.isLocalDiffeomorphAt_coord hv)
      (isLocalDiffeomorphAt_chartMap e (A.leg.coord_fst_ne_zero hv))
  have h2 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (PantsCentre.proj ∘ A.map) v :=
    isLocalDiffeomorphAt_congr_of_eventuallyEq h1 (by
      filter_upwards [Leg.isOpen_region.mem_nhds hv, A.proj_map_eventuallyEq hv] with z hz hz'
      rw [hz', A.proj_eq_chartMap hz]
      rfl)
  have hp := PantsCentre.isLocalDiffeomorph_proj (A.map v)
  exact isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡 4) _ h2 hp.localInverse_isLocalDiffeomorphAt)
    ((A.contMDiffAt_map hv).continuousAt.eventually hp.localInverse_eventuallyEq_left)

/-- The point `(2, 0)`. -/
private def basePoint : EuclideanSpace ℝ (Fin 4) := pairEquiv (2, 0)

private theorem basePoint_mem : basePoint ∈ Leg.region := by
  simp [Leg.mem_region, basePoint]

/-- The derivative of the point of an end at the radius `1 / 8`. -/
private theorem hasDerivAt_point (e : PantsEnd) :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt e.point (c : ℂ) ((1 / 8 : ℝ) : ℂ) := by
  cases e
  · exact ⟨1, one_ne_zero, by rw [ofReal_one]; exact hasDerivAt_id _⟩
  · exact ⟨1, one_ne_zero, by rw [ofReal_one]; exact (hasDerivAt_id _).const_add 1⟩
  · refine ⟨-64, by norm_num, (hasDerivAt_inv (by norm_num)).congr_deriv ?_⟩
    norm_num

omit [NeZero n] in
/-- The determinant of the differential at `(2, 0)` is positive. -/
private theorem det_pos_basePoint :
    0 < (fderiv ℝ (fun z => pairEquiv (e.point (A.discCoord z), A.lineCoord z)) basePoint).det := by
  let P : ℂ → ℂ := fun u => e.point ((((1 - ‖u‖⁻¹) / 4 : ℝ) : ℂ) * (u / (‖u‖ : ℂ)) ^ A.order)
  have hPd : DifferentiableAt ℝ P 2 := by
    have h0 : ‖(2 : ℂ)‖ ≠ 0 := by norm_num
    have hn : DifferentiableAt ℝ (fun u : ℂ => ‖u‖) 2 :=
      differentiableAt_id.norm ℝ (by norm_num)
    have hinner : DifferentiableAt ℝ
        (fun u : ℂ => (((1 - ‖u‖⁻¹) / 4 : ℝ) : ℂ) * (u / (‖u‖ : ℂ)) ^ A.order) 2 := by
      have hρ : DifferentiableAt ℝ (fun u : ℂ => (1 - ‖u‖⁻¹) / 4) 2 := by
        fun_prop (disch := norm_num)
      have h1 : DifferentiableAt ℝ (fun u : ℂ => (((1 - ‖u‖⁻¹) / 4 : ℝ) : ℂ)) 2 :=
        DifferentiableAt.comp (g := ((↑) : ℝ → ℂ)) (2 : ℂ) ofRealCLM.differentiableAt hρ
      have h2 : DifferentiableAt ℝ (fun u : ℂ => u / (‖u‖ : ℂ)) 2 :=
        differentiableAt_id.mul ((DifferentiableAt.comp (g := ((↑) : ℝ → ℂ)) (2 : ℂ)
          ofRealCLM.differentiableAt hn).inv (ofReal_ne_zero.2 h0))
      exact h1.mul (h2.pow A.order)
    refine DifferentiableAt.comp (g := e.point) (2 : ℂ) ?_ hinner
    refine (e.contDiffAt_point ?_).differentiableAt (by simp)
    norm_num
  obtain ⟨c, hc, hpoint⟩ := hasDerivAt_point e
  set D := fderiv ℝ P 2 with hD
  have h1 : D 1 = ((c / 16 : ℝ) : ℂ) := by
    have hin : HasDerivAt (fun s : ℝ => (((1 - (2 + s)⁻¹) / 4 : ℝ) : ℂ)) ((1 / 16 : ℝ) : ℂ) 0 := by
      refine HasDerivAt.ofReal_comp ?_
      refine ((((hasDerivAt_id (0 : ℝ)).const_add 2).inv (by norm_num)).const_sub 1).div_const 4
        |>.congr_deriv ?_
      norm_num
    have hline : HasDerivAt (fun s : ℝ => (2 : ℂ) + (s : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (2 : ℂ)
    have hcomp : HasDerivAt (fun s : ℝ => P ((2 : ℂ) + (s : ℂ))) (D 1) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := P) (by simpa [hD] using hPd.hasFDerivAt) hline
    have hval : HasDerivAt (fun s : ℝ => e.point (((1 - (2 + s)⁻¹) / 4 : ℝ) : ℂ))
        ((c : ℂ) * ((1 / 16 : ℝ) : ℂ)) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := e.point) (by norm_num; simpa using hpoint) hin
    have heq : (fun s : ℝ => P ((2 : ℂ) + (s : ℂ))) =ᶠ[𝓝 0]
        fun s : ℝ => e.point (((1 - (2 + s)⁻¹) / 4 : ℝ) : ℂ) := by
      filter_upwards [eventually_gt_nhds (show (-2 : ℝ) < 0 by norm_num)] with s hs
      have hs2 : (0 : ℝ) < 2 + s := by linarith
      simp only [P]
      rw [show (2 : ℂ) + (s : ℂ) = ((2 + s : ℝ) : ℂ) by simp, norm_real,
        Real.norm_of_nonneg hs2.le, div_self (ofReal_ne_zero.2 hs2.ne'), one_pow, mul_one]
    rw [(hcomp.congr_of_eventuallyEq heq.symm).unique hval, ← ofReal_mul]
    congr 1
    ring
  have hI : D I = ((c * A.order / 16 : ℝ) : ℂ) * I := by
    have hin : HasDerivAt (fun s : ℝ => ((1 / 8 : ℝ) : ℂ) * exp ((A.order : ℂ) * (s : ℂ) * I))
        (((1 / 8 : ℝ) : ℂ) * ((A.order : ℂ) * I)) 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (A.order : ℂ)).mul_const I).cexp
        |>.const_mul ((1 / 8 : ℝ) : ℂ)).congr_deriv ?_
      simp
    have hcirc : HasDerivAt (fun s : ℝ => 2 * exp ((s : ℂ) * I)) (2 * I) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I).cexp.const_mul 2).congr_deriv ?_
      simp
    have hcomp : HasDerivAt (fun s : ℝ => P (2 * exp ((s : ℂ) * I))) (D (2 * I)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := P) (by simpa [hD] using hPd.hasFDerivAt) hcirc
    have hval : HasDerivAt
        (fun s : ℝ => e.point (((1 / 8 : ℝ) : ℂ) * exp ((A.order : ℂ) * (s : ℂ) * I)))
        ((c : ℂ) * (((1 / 8 : ℝ) : ℂ) * ((A.order : ℂ) * I))) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := e.point) (by simpa using hpoint) hin
    have heq : (fun s : ℝ => P (2 * exp ((s : ℂ) * I))) =
        fun s : ℝ => e.point (((1 / 8 : ℝ) : ℂ) * exp ((A.order : ℂ) * (s : ℂ) * I)) :=
      funext fun s => by
        simp only [P]
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat, ofReal_ofNat,
          mul_div_cancel_left₀ _ (two_ne_zero' ℂ), ← exp_nat_mul]
        norm_num
        ring_nf
    have h2 := hcomp.unique (heq ▸ hval)
    rw [two_mul, map_add, ← two_mul] at h2
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    rw [h2]
    push_cast
    ring
  let F : ℂ × ℂ → ℂ × ℂ := fun p => (P p.1, p.2 * (p.1 / (‖p.1‖ : ℂ)) ^ (-A.weight))
  have hg : DifferentiableAt ℝ (fun p : ℂ × ℂ => (p.1 / (‖p.1‖ : ℂ)) ^ (-A.weight)) (2, 0) := by
    have h0 : ‖((2, 0) : ℂ × ℂ).1‖ ≠ 0 := by norm_num
    have hnorm : DifferentiableAt ℝ (fun p : ℂ × ℂ => ‖p.1‖) (2, 0) :=
      (differentiableAt_fst (𝕜 := ℝ) (p := ((2, 0) : ℂ × ℂ))).norm ℝ
        (show (2 : ℂ) ≠ 0 by norm_num)
    have hbase : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.1 / (‖p.1‖ : ℂ)) (2, 0) :=
      differentiableAt_fst.mul ((DifferentiableAt.comp (g := ((↑) : ℝ → ℂ)) ((2, 0) : ℂ × ℂ)
        ofRealCLM.differentiableAt hnorm).inv (ofReal_ne_zero.2 h0))
    exact DifferentiableAt.comp (g := fun u : ℂ => u ^ (-A.weight)) ((2, 0) : ℂ × ℂ)
      ((differentiableAt_zpow.2 (.inl (by norm_num))).restrictScalars ℝ) hbase
  have hsnd : HasFDerivAt (fun p : ℂ × ℂ => p.2 * (p.1 / (‖p.1‖ : ℂ)) ^ (-A.weight))
      (ContinuousLinearMap.snd ℝ ℂ ℂ) (2, 0) := by
    refine (hasFDerivAt_snd.mul hg.hasFDerivAt).congr_fderiv ?_
    ext p <;> simp
  have hfst : HasFDerivAt (fun p : ℂ × ℂ => P p.1) (D.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
      (2, 0) :=
    HasFDerivAt.comp (g := P) (f := Prod.fst) ((2, 0) : ℂ × ℂ) hPd.hasFDerivAt hasFDerivAt_fst
  have hF : HasFDerivAt F (D.prodMap (ContinuousLinearMap.id ℝ ℂ)) (2, 0) :=
    (hfst.prodMk hsnd).congr_fderiv (by ext p <;> simp)
  have hG : HasFDerivAt (fun z => pairEquiv (e.point (A.discCoord z), A.lineCoord z))
      ((pairEquiv : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        ((D.prodMap (ContinuousLinearMap.id ℝ ℂ)).comp
          (pairEquiv.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))) basePoint := by
    have hF' : HasFDerivAt F (D.prodMap (ContinuousLinearMap.id ℝ ℂ))
        (pairEquiv.symm basePoint) := by
      rw [basePoint, pairEquiv.symm_apply_apply]
      exact hF
    exact pairEquiv.hasFDerivAt.comp basePoint
      (hF'.comp basePoint pairEquiv.symm.hasFDerivAt)
  have hdetD : LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) = c / 16 * (c * A.order / 16) := by
    rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, coe_basisOneI_repr, h1, hI]
  rw [hG.fderiv, ContinuousLinearMap.det]
  show 0 < LinearMap.det ((pairEquiv.toLinearEquiv : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
    ((D : ℂ →ₗ[ℝ] ℂ).prodMap LinearMap.id) ∘ₗ
      (pairEquiv.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ))
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one, hdetD]
  have : (0 : ℝ) < A.order := Nat.cast_pos.2 (NeZero.pos _)
  have := mul_self_pos.2 hc
  calc (0 : ℝ) < c * c * A.order / 256 := by positivity
    _ = _ := by ring

/-- **An arm carries the orientation of `ℂ²`** to that of the centre. -/
theorem preservesAt_map {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) :
    (Manifold.Orientation.euclidean 4).PreservesAt PantsCentre.orientation A.map v := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) Leg.isPreconnected_region (fun z hz => A.isLocalDiffeomorphAt_map hz)
    basePoint_mem ?_ hv
  have hev := A.proj_map_eventuallyEq basePoint_mem
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ _ _ _)
    ((Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      A.det_pos_basePoint).congr_of_eventuallyEq hev.symm)
    ((PantsCentre.isLocalDiffeomorph_proj.contMDiff _).mdifferentiableAt (by simp))
    ((A.contMDiffAt_map basePoint_mem).mdifferentiableAt (by simp))

end PantsArm

namespace PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ}

/-- The ends in their order. -/
def endOf : Fin 3 → PantsEnd := ![.zero, .one, .infty]

theorem injective_endOf : Injective endOf := by decide

/-- **The pants centre** for three arms. -/
def centre (A : ∀ i, PantsArm n a b (endOf i)) :
    Centre (fun i => (A i).leg) (PantsCentre n a b) where
  arm i := (A i).map
  isLocalDiffeomorphAt_arm i _ hv := (A i).isLocalDiffeomorphAt_map hv
  arm_rot i h _ hv := (A i).map_rot h hv
  exists_rot_of_smul_arm_eq g i j v hv v' hv' e := by
    obtain rfl := injective_endOf ((A i).eq_of_smul_map_eq (A j) hv hv' e)
    exact ⟨rfl, (A i).exists_rot_of_smul_map_eq hv hv' e⟩
  isClosed_arm i c := (A i).isClosed_map_image c
  free _ _ h := eq_one_of_smul h
  contMDiff_smul := contMDiff_smul
  orientation := orientation
  preserves_smul := preserves_smul
  preservesAt_arm i _ hv := (A i).preservesAt_map hv

end PantsCentre

end CassonGordon
