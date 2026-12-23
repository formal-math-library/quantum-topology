import Canon.Bridge.Proofs.Manifold3.YFiltration.Squeeze
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Domain

/-!
# The three lines of the handlebody and the three axes of the flat Y-clasper

The standard handlebody of a Y-graph, space less three skew lines, is identified with space less
the three vertical lines through the centres of the holes of the flat Y-clasper: a linear change of
coordinates makes the lines `z = d_k (7/3 + (h - 7/3) d_1)` with `d_k` the directions of the slots,
and dividing `z` by the last factor straightens them.  A vertical line is turned over by rotating
about the radial line of its slot by an angle which depends on the coordinate along that line.

## Main definitions and results

* `Clasper.yGraphStraighten`, `Clasper.yGraphUnstraighten`: the identification and its inverse.
* `Clasper.axisTurn k α`: the rotation about the radial line of slot `k` by the angle `α`.
* `Clasper.axisTurn_mem_flatYPunctured`: if `α` is `π` at the line `k` and `0` at the others, it
  carries space less the three lines to itself.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Linear coordinates -/

/-- The coordinates `(p₀ + p₁ + p₂, p₀ d₀ + p₁ d₁ + p₂ d₂)`, the `d_k` the directions of the
slots. -/
def slotCoords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (∑ j, p j, ∑ j, (p j : ℂ) * slotDir j)
      map_add' := fun p q => by simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c p => by simp [Finset.mul_sum, mul_assoc]
      invFun := fun x => WithLp.toLp 2 fun j =>
        (x.1 + 2 * ((starRingEnd ℂ) (slotDir j) * x.2).re) / 3
      left_inv := fun p => by
        have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        refine PiLp.ext fun j => ?_
        fin_cases j <;> simp [Fin.sum_univ_three, slotDir_eq_cases] <;> grind
      right_inv := fun x => by
        have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
          simp [Fin.sum_univ_three, slotDir_eq_cases] <;> grind }

@[simp] theorem slotCoords_apply (p : EuclideanSpace ℝ (Fin 3)) :
    slotCoords p = (∑ j, p j, ∑ j, (p j : ℂ) * slotDir j) := rfl

/-- The factor `7/3 + (h - 7/3) d_1` which straightens the lines. -/
def axisFactor (h : ℝ) : ℂ := 7 / 3 + ((h - 7 / 3 : ℝ) : ℂ) * slotDir 1

theorem axisFactor_re_im (h : ℝ) : (axisFactor h).re = 7 / 3 - (h - 7 / 3) / 2 ∧
    (axisFactor h).im = (h - 7 / 3) * (Real.sqrt 3 / 2) := by
  constructor
  · simp [axisFactor, slotDir_eq_cases]
    ring
  · simp [axisFactor, slotDir_eq_cases]

theorem axisFactor_ne_zero (h : ℝ) : axisFactor h ≠ 0 := fun e => by
  obtain ⟨hr, hi⟩ := axisFactor_re_im h
  rw [e] at hr hi
  simp only [Complex.zero_re, Complex.zero_im] at hr hi
  have : h - 7 / 3 = 0 := (mul_eq_zero.1 hi.symm).resolve_right (by positivity)
  linarith

theorem contDiff_axisFactor : ContDiff ℝ ∞ axisFactor :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    contDiff_const)

/-- The line `j` of the handlebody, in the linear coordinates. -/
theorem sum_eq_slotDir_mul_axisFactor_iff (p : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    ∑ i, (p i : ℂ) * slotDir i = slotDir j * axisFactor (∑ i, p i) ↔
      p j = 7 / 3 ∧ p (j + 2) = 0 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  obtain ⟨hr, hi⟩ := axisFactor_re_im (∑ i, p i)
  simp only [Complex.ext_iff, Fin.sum_univ_three] at hr hi ⊢
  fin_cases j <;> simp [slotDir_eq_cases, hr, hi] <;> grind

/-- The factor of the straightening at a height. -/
def straightFactor (h : ℝ) : ℂ := 26 / 5 / axisFactor h

theorem straightFactor_ne_zero (h : ℝ) : straightFactor h ≠ 0 :=
  div_ne_zero (by norm_num) (axisFactor_ne_zero h)

theorem contDiff_straightFactor : ContDiff ℝ ∞ straightFactor :=
  (contDiff_const (c := (26 / 5 : ℂ))).mul (contDiff_axisFactor.inv axisFactor_ne_zero)

/-- A map `(h, z) ↦ (h, m h z)` with `m` smooth and nowhere zero is smooth with positive
Jacobian. -/
theorem smoothPosAt_fibreMul {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m) (hm0 : ∀ h, m h ≠ 0) (p : ℝ × ℂ) :
    SmoothPosAt (fun q : ℝ × ℂ => (q.1, m q.1 * q.2)) p := by
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, m q.1 * q.2) :=
    contDiff_fst.prodMk ((hm.comp contDiff_fst).mul contDiff_snd)
  refine ⟨hF.contDiffAt, ?_⟩
  have h0 : HasDerivAt (fun t : ℝ => ((t, m t * p.2) : ℝ × ℂ)) (1, deriv m p.1 * p.2) p.1 :=
    (hasDerivAt_id p.1).prodMk ((hm.differentiable (by simp) p.1).hasDerivAt.mul_const p.2)
  have h1 : HasDerivAt (fun t : ℝ => ((p.1, m p.1 * ((t : ℂ) + (p.2.im : ℂ) * Complex.I)) : ℝ × ℂ))
      (0, m p.1) p.2.re := by
    refine (hasDerivAt_const p.2.re p.1).prodMk ?_
    simpa using (((hasDerivAt_id p.2.re).ofReal_comp).add_const ((p.2.im : ℂ) * Complex.I)).const_mul
      (m p.1)
  have h2 : HasDerivAt (fun t : ℝ => ((p.1, m p.1 * ((p.2.re : ℂ) + (t : ℂ) * Complex.I)) : ℝ × ℂ))
      (0, m p.1 * Complex.I) p.2.im := by
    refine (hasDerivAt_const p.2.im p.1).prodMk ?_
    simpa using ((((hasDerivAt_id p.2.im).ofReal_comp).mul_const Complex.I).const_add
      (p.2.re : ℂ)).const_mul (m p.1)
  rw [det_fderiv_of_hasDerivAt (hF.differentiable (by simp) p) h0 h1 h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have := Complex.normSq_pos.2 (hm0 p.1)
  rw [Complex.normSq_apply] at this
  linarith

/-- **The handlebody as space less the three vertical lines.** -/
def yGraphStraighten (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  ((slotCoords p).1, straightFactor (slotCoords p).1 * (slotCoords p).2)

/-- The inverse of `Clasper.yGraphStraighten`. -/
def yGraphUnstraighten (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  slotCoords.symm (x.1, (straightFactor x.1)⁻¹ * x.2)

theorem yGraphUnstraighten_straighten (p : EuclideanSpace ℝ (Fin 3)) :
    yGraphUnstraighten (yGraphStraighten p) = p := by
  simp only [yGraphUnstraighten, yGraphStraighten]
  rw [inv_mul_cancel_left₀ (straightFactor_ne_zero _), Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]

theorem yGraphStraighten_unstraighten (x : ℝ × ℂ) :
    yGraphStraighten (yGraphUnstraighten x) = x := by
  simp only [yGraphStraighten, yGraphUnstraighten, ContinuousLinearEquiv.apply_symm_apply]
  rw [mul_inv_cancel_left₀ (straightFactor_ne_zero _)]

/-- The straightening carries exactly the handlebody onto space less the three lines. -/
theorem yGraphStraighten_mem_iff (p : EuclideanSpace ℝ (Fin 3)) :
    yGraphStraighten p ∈ flatYPunctured ↔ p ∈ Canon.yGraphDomain := by
  refine forall_congr' fun j => not_congr ?_
  rw [← sum_eq_slotDir_mul_axisFactor_iff]
  show straightFactor (∑ i, p i) * (∑ i, (p i : ℂ) * slotDir i) = _ ↔ _
  have := axisFactor_ne_zero (∑ i, p i)
  rw [straightFactor, div_mul_eq_mul_div, div_eq_iff this]
  constructor <;> intro h
  · linear_combination (5 / 26 : ℂ) * h
  · linear_combination (26 / 5 : ℂ) * h

theorem mapsTo_yGraphStraighten : MapsTo yGraphStraighten Canon.yGraphDomain flatYPunctured :=
  fun p hp => (yGraphStraighten_mem_iff p).2 hp

theorem mapsTo_yGraphUnstraighten :
    MapsTo yGraphUnstraighten flatYPunctured Canon.yGraphDomain := fun x hx =>
  (yGraphStraighten_mem_iff _).1 ((yGraphStraighten_unstraighten x).symm ▸ hx)

theorem contMDiff_yGraphStraighten :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ yGraphStraighten :=
  (contDiff_fst.prodMk ((contDiff_straightFactor.comp contDiff_fst).mul contDiff_snd)).comp
    slotCoords.contDiff |>.contMDiff

theorem contMDiff_yGraphUnstraighten :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ yGraphUnstraighten :=
  slotCoords.symm.contDiff.comp (contDiff_fst.prodMk
    (((contDiff_straightFactor.comp contDiff_fst).inv fun x => straightFactor_ne_zero x.1).mul
      contDiff_snd)) |>.contMDiff

/-- The linear coordinates preserve orientation. -/
theorem preservesAt_slotCoords (p : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt stdOr slotCoords p := by
  have h : (0 : ℝ) < Manifold3.realComplexBasis.det
      (fun i => slotCoords ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, Fin.sum_univ_three,
      slotDir_eq_cases]
    nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Manifold3.realComplexBasis (Module.Basis.orientation_reindex _ _).symm
    Manifold3.stdOrientationRealComplex_eq (lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_)))
  rw [mfderiv_eq_fderiv, slotCoords.fderiv]
  rfl

/-- The inverse of the linear coordinates preserves orientation. -/
theorem preservesAt_slotCoords_symm (x : ℝ × ℂ) :
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) slotCoords.symm x := by
  have h : (0 : ℝ) < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i => slotCoords.symm (Manifold3.realComplexBasis i)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, slotCoords, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, slotDir_eq_cases]
    nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq
    (Module.Basis.orientation_reindex _ _).symm
    (lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_)))
  rw [mfderiv_eq_fderiv, slotCoords.symm.fderiv]
  rfl

/-- The straightening preserves orientation. -/
theorem preservesAt_yGraphStraighten (p : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt stdOr yGraphStraighten p :=
  Manifold.Orientation.PreservesAt.comp (g := fun q : ℝ × ℂ => (q.1, straightFactor q.1 * q.2))
    (f := slotCoords)
    (smoothPosAt_fibreMul contDiff_straightFactor straightFactor_ne_zero _).preservesAt
    (preservesAt_slotCoords p)
    ((smoothPosAt_fibreMul contDiff_straightFactor straightFactor_ne_zero _).contMDiffAt
      |>.mdifferentiableAt (by simp))
    ((slotCoords.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

/-- The inverse of the straightening preserves orientation. -/
theorem preservesAt_yGraphUnstraighten (x : ℝ × ℂ) :
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) yGraphUnstraighten x := by
  have h := smoothPosAt_fibreMul (m := fun h => (straightFactor h)⁻¹)
    (contDiff_straightFactor.inv straightFactor_ne_zero)
    (fun h => inv_ne_zero (straightFactor_ne_zero h)) x
  exact Manifold.Orientation.PreservesAt.comp (g := slotCoords.symm)
    (preservesAt_slotCoords_symm _) h.preservesAt
    ((slotCoords.symm.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    (h.contMDiffAt.mdifferentiableAt (by simp))

/-! ### Turning an axis over -/

/-- The rotation about the real axis of the plane of height `0` by the angle `α x`, `x` the
coordinate along that axis. -/
def radialTurn (α : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (Real.cos (α p.2.re) * p.1 - Real.sin (α p.2.re) * p.2.im,
    (p.2.re : ℂ) +
      ((Real.sin (α p.2.re) * p.1 + Real.cos (α p.2.re) * p.2.im : ℝ) : ℂ) * Complex.I)

/-- The rotation about the radial line of slot `k` by the angle `α x`, `x` the coordinate along
that line. -/
def axisTurn (k : Fin 3) (α : ℝ → ℝ) : ℝ × ℂ → ℝ × ℂ :=
  slotRot k ∘ radialTurn α ∘ slotRotInv k

theorem radialTurn_neg_apply (α : ℝ → ℝ) (p : ℝ × ℂ) :
    radialTurn (fun x => -α x) (radialTurn α p) = p := by
  have hcs := Real.sin_sq_add_cos_sq (α p.2.re)
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [radialTurn, Complex.sin_ofReal_re, Complex.cos_ofReal_re] <;> grind

/-- The turn by the opposite angle undoes the turn. -/
theorem axisTurn_neg_apply (k : Fin 3) (α : ℝ → ℝ) (p : ℝ × ℂ) :
    axisTurn k (fun x => -α x) (axisTurn k α p) = p := by
  simp [axisTurn, slotRotInv_slotRot, radialTurn_neg_apply, slotRot_slotRotInv]

/-- A turn is smooth with positive Jacobian. -/
theorem smoothPosAt_axisTurn (k : Fin 3) {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (p : ℝ × ℂ) :
    SmoothPosAt (axisTurn k α) p := by
  refine ((smoothPosAt_slotRot k _).comp (?_ : SmoothPosAt (radialTurn α) _)).comp
    (smoothPosAt_slotRotInv k p)
  generalize slotRotInv k p = q
  have hre : ContDiff ℝ ∞ fun r : ℝ × ℂ => r.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun r : ℝ × ℂ => r.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hc := Real.contDiff_cos.comp (hα.comp hre)
  have hs := Real.contDiff_sin.comp (hα.comp hre)
  have hF : ContDiff ℝ ∞ (radialTurn α) :=
    ((hc.mul contDiff_fst).sub (hs.mul him)).prodMk ((Complex.ofRealCLM.contDiff.comp hre).add
      ((Complex.ofRealCLM.contDiff.comp ((hs.mul contDiff_fst).add (hc.mul him))).mul contDiff_const))
  refine ⟨hF.contDiffAt, ?_⟩
  set c := Real.cos (α q.2.re)
  set s := Real.sin (α q.2.re)
  have h0 : HasDerivAt (fun t : ℝ => radialTurn α (t, q.2)) (c, (s : ℂ) * Complex.I) q.1 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id q.1).const_mul c).sub_const (s * q.2.im)
    · simpa [c, s] using ((((hasDerivAt_id q.1).const_mul s).add_const (c * q.2.im)).ofReal_comp.mul_const
        Complex.I).const_add (q.2.re : ℂ)
  have hd := (hα.differentiable (by simp) q.2.re).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => radialTurn α (q.1, (t : ℂ) + (q.2.im : ℂ) * Complex.I))
      (-s * deriv α q.2.re * q.1 - c * deriv α q.2.re * q.2.im,
        1 + ((c * deriv α q.2.re * q.1 + -s * deriv α q.2.re * q.2.im : ℝ) : ℂ) * Complex.I)
      q.2.re := by
    simp only [radialTurn, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    exact HasDerivAt.prodMk ((hd.cos.mul_const q.1).sub (hd.sin.mul_const q.2.im))
      ((hasDerivAt_id q.2.re).ofReal_comp.add
        (((hd.sin.mul_const q.1).add (hd.cos.mul_const q.2.im)).ofReal_comp.mul_const Complex.I))
  have h2 : HasDerivAt (fun t : ℝ => radialTurn α (q.1, (q.2.re : ℂ) + (t : ℂ) * Complex.I))
      (-s, (c : ℂ) * Complex.I) q.2.im := by
    simp only [radialTurn, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id q.2.im).const_mul s).const_sub (c * q.1)
    · simpa [c, s] using ((((hasDerivAt_id q.2.im).const_mul c).const_add (s * q.1)).ofReal_comp.mul_const
        Complex.I).const_add (q.2.re : ℂ)
  rw [det_fderiv_of_hasDerivAt (hF.differentiable (by simp) q) h0 h1 h2]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq (α q.2.re)]

/-- **Turning an axis over.**  A turn by an angle which is `π` at the line of slot `k` and `0` at
the other two lines carries space less the three lines to itself. -/
theorem axisTurn_mem_flatYPunctured {k : Fin 3} {α : ℝ → ℝ} (hk : Real.sin (α (26 / 5)) = 0)
    (h0 : α (-(13 / 5)) = 0) {p : ℝ × ℂ} (hp : p ∈ flatYPunctured) :
    axisTurn k α p ∈ flatYPunctured := by
  intro j hj
  have e : (radialTurn α (slotRotInv k p)).2 =
      (starRingEnd ℂ) (slotDir k) * (26 / 5 * slotDir j) := by
    rw [← hj]
    exact (congrArg Prod.snd (slotRotInv_slotRot k (radialTurn α (slotRotInv k p)))).symm
  refine hp j ?_
  have e2 : (slotRotInv k p).2 = (starRingEnd ℂ) (slotDir k) * (26 / 5 * slotDir j) := by
    set w := (starRingEnd ℂ) (slotDir k) * (26 / 5 * slotDir j) with hw
    set q := slotRotInv k p
    have hre : q.2.re = w.re := by simpa [radialTurn] using congrArg Complex.re e
    have him : Real.sin (α q.2.re) * q.1 + Real.cos (α q.2.re) * q.2.im = w.im := by
      simpa [radialTurn, Complex.sin_ofReal_re, Complex.cos_ofReal_re] using congrArg Complex.im e
    refine Complex.ext hre ?_
    by_cases hkj : k = j
    · subst hkj
      have hw' : w = ((26 / 5 : ℝ) : ℂ) := by
        rw [hw, mul_left_comm, mul_comm ((starRingEnd ℂ) _) (slotDir k), slotDir_mul_conj, mul_one]
        norm_num
      rw [hw', Complex.ofReal_re] at hre
      rw [hw', Complex.ofReal_im] at him ⊢
      rw [hre, hk, zero_mul, zero_add] at him
      have hc : Real.cos (α (26 / 5)) ≠ 0 := fun hc => by
        have := Real.sin_sq_add_cos_sq (α (26 / 5))
        rw [hk, hc] at this
        norm_num at this
      exact (mul_eq_zero.1 him).resolve_left hc
    · have hr : w.re = -(13 / 5) := by
        rw [hw, show slotDir j = slotDir k * slotDir (j - k) by rw [← slotDir_add, add_sub_cancel],
          mul_left_comm, ← mul_assoc ((starRingEnd ℂ) _), mul_comm ((starRingEnd ℂ) _) (slotDir k),
          slotDir_mul_conj, one_mul]
        norm_num [slotDir_re_of_ne_zero (sub_ne_zero.2 (Ne.symm hkj))]
      rw [hre, hr, h0] at him
      simpa using him
  have := congrArg (fun z => slotDir k * z) e2
  simpa [slotRotInv, ← mul_assoc, slotDir_mul_conj] using this

end Clasper

end
