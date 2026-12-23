/-
The coframe of the frame that a map to SL(2, ℂ) carries through hyperbolic space.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.FrameLift
import Canon.Lemmas.Checks.ChernSimonsMetric.LeviCivita
import Canon.Lemmas.Checks.ChernSimonsMetric.MaurerCartan
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Manifold.ExpFrame

/-!
# The frame of a map to `SL(2, ℂ)` in the coordinates `(x, y, log t)`

Let `g : H³ → SL(2, ℂ)` lie over the identity, `g p • (0, 1) = p`.  In the coordinates
`(x, y, log t)` the form `θ = g⁻¹ dg` has as its velocities the coframe of the frame to which `g`
carries the standard frame of the base point.

## Main results

* `Checks.ChernSimonsMetric.matrixChernSimonsForm_eq_density`
-/

open Filter Topology ComplexConjugate Manifold Set Hyperbolic Hyperbolic.GaugeVolumeForm
open Hyperbolic.CoordinateModels
open scoped MatrixGroups ContDiff Manifold

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- The coordinates `(z, t)` in terms of `(x, y, log t)`. -/
def fromLog (y : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ := coords (logChart y)

/-- The coordinates `(z, t)` are smooth functions of `(x, y, log t)`. -/
theorem contDiff_fromLog : ContDiff ℝ ∞ fromLog := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  refine ContDiff.prodMk (f := fun y : EuclideanSpace ℝ (Fin 3) => (y 0 : ℂ) + y 1 * Complex.I)
    ?_ (hc 2).exp
  exact (Complex.ofRealCLM.contDiff.comp (hc 0)).add
    ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul contDiff_const)

/-- The differential of the change of coordinates. -/
theorem fderiv_fromLog (y v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ fromLog y v = (v 0 + v 1 * Complex.I, Real.exp (y 2) * v 2) := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (y + s • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
  have h := (contDiff_fromLog.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v
  refine HasDerivAt.unique h ?_
  have h2 := (hc 2).exp
  simp only [zero_smul, add_zero] at h2
  exact ((hc 0).ofReal_comp.add ((hc 1).ofReal_comp.mul_const Complex.I)).prodMk h2

/-- The change of coordinates is an immersion. -/
theorem injective_fderiv_fromLog (y : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ fromLog y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_fromLog] at hv
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  have h3 := Complex.ext_iff.1 h1
  ext i
  fin_cases i
  · simpa using h3.1
  · simpa using h3.2
  · exact (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'

variable {g : UpperHalfSpace → SL(2, ℂ)}

/-- An entry of a map to `SL(2, ℂ)` in the coordinates `(x, y, log t)`. -/
def logEntry (g : UpperHalfSpace → SL(2, ℂ)) (i j : Fin 2) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  g (logChart y) i j

/-- The form `g⁻¹ dg` in the coordinates `(x, y, log t)`. -/
def logForm (g : UpperHalfSpace → SL(2, ℂ)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ × ℂ :=
  leftForm (logEntry g 0 0) (logEntry g 0 1) (logEntry g 1 0) (logEntry g 1 1)

/-- The entries in the two coordinate systems. -/
theorem logEntry_eq (i j : Fin 2) : logEntry g i j = entry g i j ∘ fromLog :=
  funext fun y => (gaugeEntries_coords g (logChart y) i j).symm

/-- The determinant is one. -/
theorem det_logEntry (y : EuclideanSpace ℝ (Fin 3)) :
    logEntry g 0 0 y * logEntry g 1 1 y - logEntry g 0 1 y * logEntry g 1 0 y = 1 := by
  have h := (g (logChart y)).det_coe
  rwa [Matrix.det_fin_two] at h

variable (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2})
include hg

/-- The entries are smooth. -/
theorem contDiffAt_entry_fromLog (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (entry g i j) (fromLog y) :=
  contDiffAt_pi.1 (contDiffAt_pi.1 (hg.contDiffAt
    ((isOpen_lt continuous_const continuous_snd).mem_nhds (logChart y).t_pos)) i) j

/-- The entries are smooth functions of the coordinates `(x, y, log t)`. -/
theorem contDiff_logEntry (i j : Fin 2) : ContDiff ℝ ∞ (logEntry g i j) :=
  contDiff_iff_contDiffAt.2 fun y => by
    rw [logEntry_eq]
    exact (contDiffAt_entry_fromLog hg y i j).comp y contDiff_fromLog.contDiffAt

/-- The differentials of the entries in the two coordinate systems. -/
theorem fderiv_logEntry (i j : Fin 2) (y v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (logEntry g i j) y v = fderiv ℝ (entry g i j) (fromLog y) (fderiv ℝ fromLog y v) := by
  rw [logEntry_eq, fderiv_comp y ((contDiffAt_entry_fromLog hg y i j).differentiableAt (by simp))
    (contDiff_fromLog.differentiable (by simp) y)]
  rfl

/-- **The velocity of the form**: the map `g` carries it to the identity. -/
theorem fderiv_moebius_logForm (hover : ∀ p, moebius (g p) basePoint = p)
    (y v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (coordinateMap (moebius (g (logChart y)))) (coords basePoint)
        ((logForm g y v).2.1 + conj (logForm g y v).2.2, 2 * (logForm g y v).1.re) =
      fderiv ℝ fromLog y v := by
  set A := g (logChart y) with hA
  have hline : ∀ i j, HasDerivAt (fun s : ℝ => logEntry g i j (y + s • v))
      (fderiv ℝ (logEntry g i j) y v) 0 := fun i j =>
    ((contDiff_logEntry hg i j).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v
  have hcomb : ∀ (r t : ℂ) (i j k l : Fin 2),
      HasDerivAt (fun s : ℝ => r * logEntry g i j (y + s • v) - t * logEntry g k l (y + s • v))
        (r * fderiv ℝ (logEntry g i j) y v - t * fderiv ℝ (logEntry g k l) y v) 0 :=
    fun r t i j k l => ((hline i j).const_mul r).sub ((hline k l).const_mul t)
  -- the entries of `A⁻¹ g`
  let p : ℝ → ℂ := fun s => A 1 1 * logEntry g 0 0 (y + s • v) - A 0 1 * logEntry g 1 0 (y + s • v)
  let q : ℝ → ℂ := fun s => A 1 1 * logEntry g 0 1 (y + s • v) - A 0 1 * logEntry g 1 1 (y + s • v)
  let r : ℝ → ℂ := fun s => A 0 0 * logEntry g 1 0 (y + s • v) - A 1 0 * logEntry g 0 0 (y + s • v)
  let t : ℝ → ℂ := fun s => A 0 0 * logEntry g 1 1 (y + s • v) - A 1 0 * logEntry g 0 1 (y + s • v)
  have hp : HasDerivAt p (logForm g y v).1 0 := hcomb _ _ _ _ _ _
  have hq : HasDerivAt q (logForm g y v).2.1 0 := hcomb _ _ _ _ _ _
  have hr : HasDerivAt r (logForm g y v).2.2 0 := hcomb _ _ _ _ _ _
  have ht : HasDerivAt t (-(logForm g y v).1) 0 := by
    refine (hcomb _ _ _ _ _ _).congr_deriv ?_
    have h := (((hline 0 0).mul (hline 1 1)).sub ((hline 0 1).mul (hline 1 0))).unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => det_logEntry (y + s • v)))
    simp only [zero_smul, add_zero] at h
    show A 0 0 * _ - A 1 0 * _ = -(A 1 1 * fderiv ℝ (logEntry g 0 0) y v -
      A 0 1 * fderiv ℝ (logEntry g 1 0) y v)
    rw [show logEntry g 0 0 y = A 0 0 from rfl, show logEntry g 0 1 y = A 0 1 from rfl,
      show logEntry g 1 0 y = A 1 0 from rfl, show logEntry g 1 1 y = A 1 1 from rfl] at h
    linear_combination h
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := det_logEntry y
  have hp0 : p 0 = 1 := by
    show A 1 1 * logEntry g 0 0 (y + (0 : ℝ) • v) - A 0 1 * logEntry g 1 0 (y + (0 : ℝ) • v) = 1
    rw [zero_smul, add_zero, mul_comm (A 1 1)]
    exact hdet
  have hq0 : q 0 = 0 := by
    show A 1 1 * logEntry g 0 1 (y + (0 : ℝ) • v) - A 0 1 * logEntry g 1 1 (y + (0 : ℝ) • v) = 0
    rw [zero_smul, add_zero]
    exact sub_eq_zero.2 (mul_comm _ _)
  have hr0 : r 0 = 0 := by
    show A 0 0 * logEntry g 1 0 (y + (0 : ℝ) • v) - A 1 0 * logEntry g 0 0 (y + (0 : ℝ) • v) = 0
    rw [zero_smul, add_zero]
    exact sub_eq_zero.2 (mul_comm _ _)
  have ht0 : t 0 = 1 := by
    show A 0 0 * logEntry g 1 1 (y + (0 : ℝ) • v) - A 1 0 * logEntry g 0 1 (y + (0 : ℝ) • v) = 1
    rw [zero_smul, add_zero, mul_comm (A 1 0)]
    exact hdet
  -- the image of the base point under `A⁻¹ g`
  have hinv : ∀ i j, (A⁻¹ : SL(2, ℂ)) i j = (!![A 1 1, -A 0 1; -A 1 0, A 0 0] : Matrix _ _ ℂ) i j :=
    fun i j => by
      rw [← Matrix.adjugate_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ)]
      rfl
  have hpt : ∀ s : ℝ, coordinateMap (moebius A⁻¹) (fromLog (y + s • v)) =
      ((q s * conj (t s) + p s * conj (r s)) / (t s * conj (t s) + r s * conj (r s)),
        1 / (t s * conj (t s) + r s * conj (r s)).re) := fun s => by
    set P := logChart (y + s • v)
    set B := A⁻¹ * g P with hB
    have hBe : B 0 0 = p s ∧ B 0 1 = q s ∧ B 1 0 = r s ∧ B 1 1 = t s := by
      have h : ∀ i j, B i j = (A⁻¹ : SL(2, ℂ)) i 0 * g P 0 j + (A⁻¹ : SL(2, ℂ)) i 1 * g P 1 j :=
        fun i j => by
          show ((A⁻¹ : SL(2, ℂ)) * g P : Matrix (Fin 2) (Fin 2) ℂ) i j = _
          rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h, hinv, hinv] <;> simp [p, q, r, t, logEntry, P] <;> ring
    have hden : denom B basePoint = (t s * conj (t s) + r s * conj (r s)).re := by
      rw [← hBe.2.2.1, ← hBe.2.2.2]
      simp [denom, basePoint_z, basePoint_t, Complex.mul_conj]
    have hc : coordinateMap (moebius A⁻¹) (fromLog (y + s • v)) = coords (B • basePoint) := by
      refine (coordinateMap_coords _ _).trans (congrArg coords ?_)
      show moebius A⁻¹ P = moebius B basePoint
      rw [hB, map_mul, IsometryEquiv.mul_apply, hover]
    rw [hc]
    refine Prod.ext ?_ ?_
    · rw [coords_fst, smul_z, hden, hBe.1, hBe.2.1, hBe.2.2.1, hBe.2.2.2]
      simp [basePoint_z, basePoint_t, Complex.mul_conj]
    · rw [coords_snd, smul_t, hden, basePoint_t]
  have hconj : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' 0 →
      HasDerivAt (fun s => conj (f s)) (conj f') 0 := fun hf =>
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have hN := (ht.mul (hconj ht)).add (hr.mul (hconj hr))
  have hder : HasDerivAt (fun s : ℝ => coordinateMap (moebius A⁻¹) (fromLog (y + s • v)))
      ((logForm g y v).2.1 + conj (logForm g y v).2.2, 2 * (logForm g y v).1.re) 0 := by
    simp only [hpt]
    refine HasDerivAt.prodMk ?_ ?_
    · refine (((hq.mul (hconj ht)).add (hp.mul (hconj hr))).div hN
        (by simp [ht0, hr0])).congr_deriv ?_
      simp [hp0, hq0, hr0, ht0]
    · refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hN) (by simp [ht0, hr0])).congr_deriv ?_
      simp [hr0, ht0]
      ring
  have hchain : HasDerivAt (fun s : ℝ => coordinateMap (moebius A⁻¹) (fromLog (y + s • v)))
      (fderiv ℝ (coordinateMap (moebius A⁻¹)) (coords (logChart y)) (fderiv ℝ fromLog y v)) 0 := by
    have h1 := (contDiff_fromLog.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v
    have h2 : HasFDerivAt (coordinateMap (moebius A⁻¹))
        (fderiv ℝ (coordinateMap (moebius A⁻¹)) (coords (logChart y)))
        (fromLog (y + (0 : ℝ) • v)) := by
      rw [zero_smul, add_zero]
      exact (differentiableAt_coordinateMap (moebius A⁻¹) (logChart y)).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hAinv : moebius A⁻¹ (logChart y) = basePoint := by
    rw [map_inv, ← hover (logChart y)]
    exact IsometryEquiv.symm_apply_apply _ _
  rw [← hder.unique hchain |>.symm, ← hAinv, ← ContinuousLinearMap.comp_apply,
    ← fderiv_coordinateMap_mul, ← map_mul, mul_inv_cancel, map_one, fderiv_coordinateMap_one]
  rfl

/-- The form in the two coordinate systems. -/
theorem logForm_apply (y v : EuclideanSpace ℝ (Fin 3)) : logForm g y v =
    (formA g (fderiv ℝ fromLog y v) (fromLog y), formB g (fderiv ℝ fromLog y v) (fromLog y),
      formC g (fderiv ℝ fromLog y v) (fromLog y)) := by
  have h := fun i j => fderiv_logEntry hg i j y v
  have h' : ∀ i j, logEntry g i j y = entry g i j (fromLog y) := fun i j =>
    congrFun (logEntry_eq i j) y
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [logForm, leftForm, formA, formB, formC, h, h']

/-- The trace of the cube of the form, in the two coordinate systems. -/
theorem neg_det₃_logForm (y : EuclideanSpace ℝ (Fin 3)) :
    let X : Fin 3 → ℂ × ℂ × ℂ := fun i => logForm g y (EuclideanSpace.single i 1);
    -det₃ (X 0).1 (X 0).2.1 (X 0).2.2 (X 1).1 (X 1).2.1 (X 1).2.2 (X 2).1 (X 2).2.1 (X 2).2.2 =
      Real.exp (y 2) * chernSimonsDensity g (fromLog y) := by
  intro X
  have hx : 0 < (fromLog y).2 := (logChart y).t_pos
  have hat : ContDiffAt ℝ 2 (gaugeEntries g) (fromLog y) :=
    (hg.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have h0 : fderiv ℝ fromLog y (EuclideanSpace.single 0 1) = (1, 0) := by simp [fderiv_fromLog]
  have h1 : fderiv ℝ fromLog y (EuclideanSpace.single 1 1) = (Complex.I, 0) := by
    simp [fderiv_fromLog]
  have h2 : fderiv ℝ fromLog y (EuclideanSpace.single 2 1) = Real.exp (y 2) • (0, 1) := by
    simp [fderiv_fromLog]
  rw [chernSimonsDensity]
  simp only [form_eq hx hat, X, logForm_apply hg, h0, h1, h2]
  simp only [formA, formB, formC, map_smul]
  simp [det₃, Matrix.trace_fin_two]
  ring

variable {e : Fin 3 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ε : ℝ}

/-- **The coframe is the velocity of the form**, up to the sign of the frame. -/
theorem coeff_eq_velocity (hover : ∀ p, moebius (g p) basePoint = p) (hε : ε ^ 2 = 1)
    (hmap : ∀ y k, fderiv ℝ (coordinateMap (moebius (g (logChart y)))) (coords basePoint)
      (baseFrame ε k) = fderiv ℝ fromLog y (e k y)) (k : Fin 3) (y : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) y) :
    he.coeff k y v = ε * velocity k (logForm g y v) := by
  set X := logForm g y v with hX
  have hε' : ∀ r : ℝ, ε * r * ε = r := fun r => by linear_combination r * hε
  have hW : (X.2.1 + conj X.2.2, 2 * X.1.re) = ∑ k, (ε * velocity k X) • baseFrame ε k := by
    simp only [baseFrame, smul_smul, hε']
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [Fin.sum_univ_three, verticalTuple, velocity, upperEntry, lowerEntry, sub_eq_add_neg]
  have hD : fderiv ℝ fromLog y v = fderiv ℝ fromLog y
      (∑ k, (ε * velocity k X) • (show EuclideanSpace ℝ (Fin 3) from e k y)) := by
    rw [← fderiv_moebius_logForm hg hover y v, ← hX, hW, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, hmap]
  have hinj : ∀ u w : EuclideanSpace ℝ (Fin 3), fderiv ℝ fromLog y u = fderiv ℝ fromLog y w →
      u = w := fun u w h => by
    rw [fderiv_fromLog, fderiv_fromLog] at h
    have h1 := congrArg (fun x : ℂ × ℝ => x.1.re) h
    have h2 := congrArg (fun x : ℂ × ℝ => x.1.im) h
    have h3 := congrArg Prod.snd h
    simp at h1 h2 h3
    ext i
    fin_cases i
    exacts [h1, h2, h3]
  have hv := hinj _ _ hD
  refine (congrArg (he.coeff k y) hv).trans ?_
  exact he.coeff_sum_smul (mem_univ y) (fun k => ε * velocity k X) k

/-- **The Chern–Simons form of the frame** in the coordinates `(x, y, log t)`. -/
theorem matrixChernSimonsForm_eq_density (hover : ∀ p, moebius (g p) basePoint = p)
    (hε : ε ^ 2 = 1)
    (hmap : ∀ y k, fderiv ℝ (coordinateMap (moebius (g (logChart y)))) (coords basePoint)
      (baseFrame ε k) = fderiv ℝ fromLog y (e k y)) (y : EuclideanSpace ℝ (Fin 3)) :
    matrixChernSimonsForm (frameConnectionEntry he) y (fun i => EuclideanSpace.single i 1) =
      8 * (Real.exp (y 2) * (chernSimonsDensity g (fromLog y)).re) := by
  have hs := fun i j => contDiff_logEntry hg i j
  have h := matrixChernSimonsForm_eq he
    (contDiff_leftForm (hs 0 0) (hs 0 1) (hs 1 0) (hs 1 1))
    (fderiv_leftForm_sub (hs 0 0) (hs 0 1) (hs 1 0) (hs 1 1) det_logEntry)
    (coeff_eq_velocity hg he hover hε hmap) y (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  have h' := neg_det₃_logForm hg y
  refine (congrArg (matrixChernSimonsForm (frameConnectionEntry he) y)
    (funext fun i => by fin_cases i <;> rfl)).trans (h.trans ?_)
  refine congrArg (8 * ·) ((congrArg Complex.re h').trans ?_)
  exact Complex.re_ofReal_mul _ _

end Checks.ChernSimonsMetric

end
