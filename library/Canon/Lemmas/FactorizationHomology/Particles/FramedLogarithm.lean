import Canon.Lemmas.FactorizationHomology.Particles.FramedDirection
import Canon.Lemmas.Topology.CircleLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Framed planes do not turn

The difference of the images of two points under a framed embedding of the plane in itself has a
logarithm that depends continuously on the embedding: the segment between the two points shrinks to
a derivative, and the homotopy of framings takes this to the identity.

## Main results

* `FactorizationHomology.Surface.exists_log_sub_hom`: the logarithm on all framed embeddings.
* `FactorizationHomology.Surface.exists_log_sub`: the logarithm along a closed path.
-/

open CategoryTheory TopologicalSpace
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Surface

/-- The homotopy of framings at a vector depends continuously on all arguments. -/
theorem continuous_homotopy_apply {A : Type*} [TopologicalSpace A]
    {k : A → (plane.{0} true ⟶ plane.{0} true)} (hk : Continuous k)
    {y : A → EuclideanSpace ℝ (Fin 2)} (hy : Continuous y) {t : A → I} (ht : Continuous t)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun a => (FramedEmbedding.homotopy (k a) (ModelDisk.ofPlane (y a), t a)).1 v := by
  have h : Continuous fun a => FramedEmbedding.homotopy (k a) (ModelDisk.ofPlane (y a), t a) :=
    continuous_eval.comp (((FramedEmbedding.continuous_homotopy _ _).comp hk).prodMk
      ((ModelDisk.continuous_ofPlane.comp hy).prodMk ht))
  exact (Units.continuous_val.comp h).clm_apply continuous_const

variable (k : plane.{0} true ⟶ plane.{0} true)

/-- A framed embedding of the plane in itself is smooth in coordinates. -/
theorem contDiff_toPlane_hom : ContDiff ℝ ∞ fun y =>
    ModelDisk.toPlane (Hom.toContinuousMap k (ModelDisk.ofPlane y)) :=
  contMDiff_iff_contDiff.1 ((ModelDisk.contMDiff_toPlane ∞).comp
    ((Hom.isEmbedding k).2.contMDiff.comp (ModelDisk.contMDiff_ofPlane ∞)))

/-- The homotopy of framings starts with the derivative. -/
theorem homotopy_zero_eq_fderiv (y v : EuclideanSpace ℝ (Fin 2)) :
    (FramedEmbedding.homotopy k (ModelDisk.ofPlane y, 0)).1 v = fderiv ℝ (fun y =>
      ModelDisk.toPlane (Hom.toContinuousMap k (ModelDisk.ofPlane y))) y v :=
  (FramedEmbedding.homotopy_zero k _ v).trans (DFunLike.congr_fun
    (ModelDisk.mfderiv_planeMap ((contDiff_toPlane_hom k).of_le (by simp)) (ModelDisk.ofPlane y)) v)

/-- The homotopy of framings keeps vectors non-zero. -/
theorem homotopy_apply_ne_zero (q) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (FramedEmbedding.homotopy k q).1 v ≠ 0 := fun h =>
  hv (((congrFun (congrArg DFunLike.coe (FramedEmbedding.homotopy k q).inv_mul) v).symm.trans
    (congrArg (FramedEmbedding.homotopy k q).2 h)).trans (map_zero _))

/-- The derivative of a framed embedding in the first coordinate direction, on average along the
segment of length `t` around the origin. -/
def meanDerivative (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ s in (-1 / 2 : ℝ)..1 / 2,
    (FramedEmbedding.homotopy k (ModelDisk.ofPlane (s • t • !₂[1, 0]), 0)).1 !₂[1, 0]

/-- The mean derivative is a difference quotient. -/
theorem smul_meanDerivative (t : ℝ) :
    t • meanDerivative k t = ModelDisk.toPlane (Hom.toContinuousMap k (halfPoint true t)) -
      ModelDisk.toPlane (Hom.toContinuousMap k (halfPoint true (-t))) := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ =>
      ModelDisk.toPlane (Hom.toContinuousMap k (ModelDisk.ofPlane (s • t • !₂[1, 0]))))
      (t • (FramedEmbedding.homotopy k (ModelDisk.ofPlane (s • t • !₂[1, 0]), 0)).1 !₂[1, 0])
      s := by
    rw [homotopy_zero_eq_fderiv, ← map_smul]
    refine ((contDiff_toPlane_hom k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ?_
    simpa using (hasDerivAt_id s).smul_const (t • !₂[(1 : ℝ), 0])
  have e (t : ℝ) : halfPoint true t = ModelDisk.ofPlane ((1 / 2 : ℝ) • t • !₂[1, 0]) :=
    congrArg ModelDisk.ofPlane (by ext i; fin_cases i <;> simp [div_eq_inv_mul])
  rw [meanDerivative, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s) ?_]
  · rw [e, e, neg_smul, smul_neg, neg_div, neg_smul]
  · exact ((continuous_homotopy_apply continuous_const (continuous_id.smul continuous_const)
      continuous_const _).const_smul t).intervalIntegrable _ _

/-- At the origin it is the derivative. -/
theorem meanDerivative_zero : meanDerivative k 0 =
    (FramedEmbedding.homotopy k (ModelDisk.ofPlane 0, 0)).1 !₂[1, 0] := by
  simp only [meanDerivative, zero_smul, smul_zero, intervalIntegral.integral_const]
  norm_num

/-- The mean derivative is not zero. -/
theorem meanDerivative_ne_zero (t : ℝ) : meanDerivative k t ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [meanDerivative_zero]
    exact homotopy_apply_ne_zero k _ fun h => one_ne_zero (congrArg (· 0) h)
  · intro h
    have e := smul_meanDerivative k t
    rw [h, smul_zero, eq_comm, sub_eq_zero] at e
    have e' := congrArg (fun x => ModelDisk.toPlane x 0)
      ((Hom.isEmbedding k).1 (congrArg ModelDisk.ofPlane.{0} e))
    exact ht (by simpa [halfPoint, self_eq_neg] using e')

/-- **Framed planes do not turn**: the difference of the images of the points `1 / 2` and `-1 / 2`
under a framed embedding of the plane in itself has a logarithm that depends continuously on the
embedding. -/
theorem exists_log_sub_hom : ∃ l : C(plane.{0} true ⟶ plane.{0} true, ℂ), ∀ k,
    Complex.exp (l k) = complexCoordinate true (Hom.toContinuousMap k (halfPoint true 1)) -
      complexCoordinate true (Hom.toContinuousMap k (halfPoint true (-1))) := by
  let c : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hc (x) : complexCoordinate true x = c (ModelDisk.toPlane x) :=
    show Complex.mk _ _ = _ by apply Complex.ext <;> simp [c]
  have h0 {v} (h : v ≠ 0) : c v ≠ 0 := (map_ne_zero_iff c c.injective).2 h
  obtain ⟨l₁, hl₁, e₁⟩ := CircleLog.exists_log_of_homotopy
    (fun q : I × (plane.{0} true ⟶ plane.{0} true) => c
      ((FramedEmbedding.homotopy q.2 (ModelDisk.ofPlane 0, σ q.1)).1 !₂[1, 0]))
    (c.continuous.comp (continuous_homotopy_apply (by fun_prop) (by fun_prop) (by fun_prop) _))
    (fun q => h0 (homotopy_apply_ne_zero _ _ fun h => one_ne_zero (congrArg (· 0) h)))
    0 continuous_const fun k => by
      have e : FramedEmbedding.homotopy k (ModelDisk.ofPlane 0, σ 0) = 1 :=
        (congrArg (fun t => FramedEmbedding.homotopy k (ModelDisk.ofPlane 0, t))
          unitInterval.symm_zero).trans (FramedEmbedding.homotopy_one k _)
      rw [e]
      apply Complex.ext <;> simp [c]
  obtain ⟨l₂, hl₂, e₂⟩ := CircleLog.exists_log_of_homotopy
    (fun q : I × (plane.{0} true ⟶ plane.{0} true) => c (meanDerivative q.2 q.1))
    (c.continuous.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_homotopy_apply (by fun_prop) (by fun_prop) continuous_const _) _ _))
    (fun q => h0 (meanDerivative_ne_zero _ _)) l₁ hl₁ fun k => by
      simp only [e₁, unitInterval.symm_one, Set.Icc.coe_zero, meanDerivative_zero]
  refine ⟨⟨l₂, hl₂⟩, fun k => (e₂ k).trans ?_⟩
  rw [hc, hc, ← map_sub, ← smul_meanDerivative, one_smul]
  rfl

/-- In a closed path of framed planes in an open subset of the plane the difference of the images of
the points `1 / 2` and `-1 / 2` has a closed logarithm. -/
theorem exists_log_sub (O : Opens (plane.{0} true))
    (e : C(stdSimplex ℝ (Fin 2), plane.{0} true ⟶ (plane.{0} true).restrict O))
    (he : e (stdSimplex.vertex 0) = e (stdSimplex.vertex 1)) :
    ∃ l : C(stdSimplex ℝ (Fin 2), ℂ), l (stdSimplex.vertex 0) = l (stdSimplex.vertex 1) ∧
      ∀ p, Complex.exp (l p) =
        complexCoordinate true (Hom.toContinuousMap (e p ≫ ofRestrict _ O) (halfPoint true 1)) -
          complexCoordinate true
            (Hom.toContinuousMap (e p ≫ ofRestrict _ O) (halfPoint true (-1))) := by
  obtain ⟨l, hl⟩ := exists_log_sub_hom
  exact ⟨l.comp ⟨fun p => e p ≫ ofRestrict _ O, (continuous_comp true _ _ _).comp
    (e.continuous.prodMk continuous_const)⟩, congrArg (fun e => l (e ≫ ofRestrict _ O)) he,
      fun p => hl _⟩

end FactorizationHomology.Surface

end
