/-
The framed sphere of a tube.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeExists
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceMaps
import Canon.Lemmas.Manifold.Orientation.AnnulusMap
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Manifold.FramedSphere

/-!
# The framed sphere of a tube

For an orientation-preserving tube `T` the map `(u, v) ↦ T (t, conj v)`, `u = exp (i t)`, is a
framed circle: the conjugation of the disc makes it reverse orientation.

## Main definitions

* `FloerAnalysis.traceSphere T hT`: the framed sphere.

## Main results

* `FloerAnalysis.range_traceSphere`, `FloerAnalysis.core_traceSphere`.
-/

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The attaching map at the angle `t`. -/
theorem attach_exp (t : ℝ) (b : ℂ) :
    attach T (Complex.exp (t * Complex.I), b) = T 0 (t, conj b) := by
  have h := attach_smul_handleCoord T (mem_range_self (t, conj b)) one_pos
  rwa [handleCoord_apply, Complex.conj_conj, one_smul] at h

/-- The attaching map is injective where the first coordinate has length one. -/
theorem eq_of_attach_eq {q q' : ℂ × ℂ} (hq : ‖q.1‖ = 1) (hq' : ‖q'.1‖ = 1)
    (h : attach T q = attach T q') : q = q' := by
  have h1 := congrArg (handleCoord T) h
  rw [handleCoord_attach, handleCoord_attach] at h1
  have e : ∀ a : ℂ, ‖a‖ = 1 → Complex.exp (a.arg * Complex.I) = a := fun a ha => by
    have h2 := Complex.norm_mul_exp_arg_mul_I a
    rwa [ha, Complex.ofReal_one, one_mul] at h2
  rw [e _ hq, e _ hq'] at h1
  exact h1

/-- The plane identification in coordinates. -/
theorem planeIso_apply (u : EuclideanSpace ℝ (Fin 2)) :
    planeIso u = (u 0 : ℂ) + (u 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply u

/-- The point of the plane at the angle `t`. -/
theorem planeIso_eq_exp {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h0 : u 0 = Real.cos t)
    (h1 : u 1 = Real.sin t) : planeIso u = Complex.exp (t * Complex.I) := by
  rw [planeIso_apply, h0, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The map of the solid torus of the handle into the manifold. -/
def sphereMap (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2)) :
    X.carrier :=
  attach T (planeIso p.1, planeIso p.2)

/-- The map of the solid torus is smooth. -/
theorem contMDiff_sphereMap : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ (sphereMap T) := by
  intro p
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) =>
        (planeIso (p.1 : EuclideanSpace ℝ (Fin 2)), planeIso p.2) :=
    (planeIso.toContinuousLinearEquiv.contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst)).prodMk_space
        (planeIso.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_snd)
  have hne : planeIso (p.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
    exact one_ne_zero
  exact (contMDiffAt_attach T (q := (planeIso p.1, planeIso p.2)) hne).comp p h1.contMDiffAt

/-- The coordinates `(t, conj v)` of the point `(v, w)` at the angle `v`. -/
def angleCoord (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) : ℝ × ℂ :=
  (p.1 0, conj (planeIso p.2))

/-- The coordinates `(t, conj v)` reverse orientation. -/
theorem preservesAt_neg_angleCoord (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :
    ((Manifold.Orientation.euclidean 1).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-tubeModelOrientation) angleCoord p := by
  let e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let f := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
    (e.prod f).reindex finSumFinEquiv
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℂ :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        (planeIso.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have hL : ∀ q, angleCoord q = L q := fun q => rfl
  have hprod : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) ∞ angleCoord := by
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => conj (planeIso x) :=
      Complex.conjCLE.contDiff.comp planeIso.toContinuousLinearEquiv.contDiff
    exact (h1.contMDiff.comp contMDiff_fst).prodMk_space (h2.contMDiff.comp contMDiff_snd)
  have hs : ∀ a b, mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) angleCoord p (a, b) = L (a, b) := by
    intro a b
    refine (mfderiv_prod_eq_add_apply (hprod.mdifferentiableAt (by simp))).trans ?_
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    have e1 : HasFDerivAt (fun z => angleCoord (z, p.2))
        (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))))
        p.1 :=
      L.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
    have e2 : HasFDerivAt (fun z => angleCoord (p.1, z))
        (L.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))))
        p.2 :=
      L.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    rw [e1.fderiv, e2.fderiv]
    show L (a, 0) + L (0, b) = L (a, b)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn
    Manifold3.finrank_real_prod_complex B Manifold3.realComplexBasis ?_
    Manifold3.stdOrientationRealComplex_eq ?_
  · have hb : ((Manifold.Orientation.euclidean 1).prod (Manifold.Orientation.euclidean 2)).toFun p =
        _root_.Orientation.prod
          (e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation
          (f.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation := by
      rw [Basis.orientation_reindex, Basis.orientation_reindex]
      rfl
    refine hb.trans ((_root_.Orientation.prod_basis_orientation _ _).trans ?_)
    congr 1
    refine Basis.eq_of_apply_eq fun k => ?_
    obtain ⟨i, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 2))).surjective k
    rcases i with i | i
    · have hi : (finSumFinEquiv (m := 1) (n := 2)).symm ((finCongr hn.symm).symm
          (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 2)) (Sum.inl i))) =
          Sum.inl (Fin.cast finrank_euclideanSpace_fin i) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [_root_.Orientation.finSumFinrankEquiv, finSumFinEquiv]
        have := i.2.trans_le (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).le
        omega
      show _ = (B.reindex _) _
      simp only [B, Basis.reindex_apply, Equiv.symm_apply_apply, hi, Basis.prod_apply]
      simp
    · have hi : (finSumFinEquiv (m := 1) (n := 2)).symm ((finCongr hn.symm).symm
          (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 2)) (Sum.inr i))) =
          Sum.inr (Fin.cast finrank_euclideanSpace_fin i) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [_root_.Orientation.finSumFinrankEquiv, finSumFinEquiv]
      show _ = (B.reindex _) _
      simp only [B, Basis.reindex_apply, Equiv.symm_apply_apply, hi, Basis.prod_apply]
      simp
  · have h0 : B 0 = (e 0, 0) := by
      have h : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by decide
      simp [B, h]
    have h1 : B 1 = (0, f 0) := by
      have h : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := by decide
      simp [B, h]
    have h2 : B 2 = (0, f 1) := by
      have h : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := by decide
      simp [B, h]
    have hv : ∀ i, mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) angleCoord p (B i) = L (B i) :=
      fun i => hs (B i).1 (B i).2
    refine lt_of_eq_of_lt (congrArg Manifold3.realComplexBasis.det (funext hv)) ?_
    show Manifold3.realComplexBasis.det (fun i => L (B i)) < 0
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, h0, h1, h2, L, e, f]

/-- The map of the solid torus reverses orientation. -/
theorem preservesAt_neg_sphereMap (hT : T.PreservesOrientation X.orientation)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2)) :
    ((Manifold.sphereOrientation 1).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-X.orientation) (sphereMap T) p := by
  obtain ⟨u, w⟩ := p
  obtain ⟨v, rfl⟩ := Manifold.exists_anglePoint_eq u
  have hc := (Manifold.contMDiff_anglePoint v).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hid : MDifferentiableAt (𝓡 2) (𝓡 2) (id : EuclideanSpace ℝ (Fin 2) → _) w :=
    mdifferentiableAt_id
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map Manifold.anglePoint id)
    (w := (v, w)) (Manifold.Orientation.PreservesAt.prodMap (Manifold.preservesAt_anglePoint v)
      (Manifold.Orientation.preservesAt_id _ w) hc hid) ?_
    ((contMDiff_sphereMap T).mdifferentiableAt (by simp)) (hc.prodMap hid)
  have hd : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) angleCoord (v, w) := by
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => conj (planeIso x) :=
      Complex.conjCLE.contDiff.comp planeIso.toContinuousLinearEquiv.contDiff
    exact ((h1.contMDiff.comp contMDiff_fst).prodMk_space
      (h2.contMDiff.comp contMDiff_snd)).mdifferentiableAt (n := ∞) (by simp)
  refine ((hT 0 _).neg.comp (preservesAt_neg_angleCoord (v, w))
    ((T.contMDiff_self 0).mdifferentiableAt (by simp)) hd).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
  show T 0 (angleCoord q) = attach T (planeIso (Manifold.anglePoint q.1 : EuclideanSpace ℝ (Fin 2)),
    planeIso q.2)
  rw [planeIso_eq_exp (t := q.1 0) rfl rfl, attach_exp]
  rfl

/-- The framed sphere of a tube. -/
def traceSphere (hT : T.PreservesOrientation X.orientation) :
    Manifold.FramedSphere.Embedding X.orientation 1 2 where
  toFun p := sphereMap T (p.1, p.2)
  injective' p q h := by
    have hn : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖planeIso (u : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun u => by
      rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
    have h1 := eq_of_attach_eq T (hn p.1) (hn q.1) h
    exact Prod.ext (Subtype.ext (planeIso.injective (congrArg Prod.fst h1)))
      (Subtype.ext (planeIso.injective (congrArg Prod.snd h1)))
  exists_extension' := ⟨sphereMap T, contMDiff_sphereMap T, fun _ => rfl,
    fun _ => preservesAt_neg_sphereMap T hT _⟩

/-- The framed sphere at the angle `t`. -/
theorem traceSphere_apply_of_cos_sin (hT : T.PreservesOrientation X.orientation)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) {t : ℝ} (h0 : u.1 0 = Real.cos t)
    (h1 : u.1 1 = Real.sin t) :
    (traceSphere T hT).toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩) := by
  show attach T (planeIso (u : EuclideanSpace ℝ (Fin 2)), planeIso _) = _
  rw [planeIso_eq_exp h0 h1, attach_exp]
  refine congrArg (fun z => T 0 (t, z)) ?_
  rw [planeIso_apply]
  apply Complex.ext <;> simp

/-- The image of the framed sphere is the closed solid torus. -/
theorem range_traceSphere (hT : T.PreservesOrientation X.orientation) :
    range (traceSphere T hT).toFun = T.closedTube := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨p, rfl⟩
    refine T.mem_closedTube_iff_one.2 ⟨_, ?_, rfl⟩
    rw [Complex.norm_conj, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 p.2.2
  · obtain ⟨⟨t, w⟩, hw, rfl⟩ := T.mem_closedTube_iff_one.1 hy
    have hu : planeIso.symm (Complex.exp (t * Complex.I)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I]
    have hv : planeIso.symm (conj w) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, Complex.norm_conj]
      exact hw
    refine ⟨(⟨_, hu⟩, ⟨_, hv⟩), ?_⟩
    show attach T (planeIso (planeIso.symm _), planeIso (planeIso.symm _)) = _
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, attach_exp,
      Complex.conj_conj]

/-- The core of the framed sphere is the knot. -/
theorem core_traceSphere (hT : T.PreservesOrientation X.orientation) :
    (traceSphere T hT).core = range (K 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨Complex.arg (planeIso (u : EuclideanSpace ℝ (Fin 2))), ?_⟩
    show _ = attach T (planeIso _, planeIso (0 : EuclideanSpace ℝ (Fin 2)))
    rw [map_zero, attach, map_zero, T.core]
  · rintro _ ⟨t, rfl⟩
    have hu : planeIso.symm (Complex.exp (t * Complex.I)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I]
    refine ⟨⟨_, hu⟩, ?_⟩
    show attach T (planeIso (planeIso.symm _), planeIso (0 : EuclideanSpace ℝ (Fin 2))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, attach_exp, map_zero, map_zero, T.core]

end FloerAnalysis

end
