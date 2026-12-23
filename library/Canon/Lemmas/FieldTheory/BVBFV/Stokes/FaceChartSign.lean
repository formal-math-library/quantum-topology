/-
Signs of straight coordinates at a cluster on the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.CollapseChart
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterBlowup
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterLocus
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightIntegral
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Signs at a cluster on the boundary

The boundary is oriented outward normal first, so at a boundary point the frame of the chart of
the manifold has the opposite sign of its horizontal part.  So the signs of straight coordinates
at a collapsed configuration and at its outer configuration differ by the signs of the point of
collapse.

* `BVBFV.frameSign_bulk_boundaryParam`: the frame of a chart at a boundary point.
* `BVBFV.straightSign_boundaryBlowup_zero`: the sign of a collapsed configuration.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {p₀ : P.N} {h : EuclideanSpace ℝ (Fin n)}

/-- A boundary point with coordinates in the range lies in the chart. -/
theorem incl_boundaryParam_mem_source (hh : h ∈ boundaryCoordRange P p₀) :
    P.incl (boundaryParam P p₀ h) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl p₀)).source := by
  rw [incl_boundaryParam hh]
  exact (extChartAt _ _).map_target hh

/-- The differential of the coordinates inverts that of the parametrisation. -/
theorem boundaryFrame_mfderiv_boundaryParam (hh : h ∈ boundaryCoordRange P p₀)
    (v : EuclideanSpace ℝ (Fin n)) :
    boundaryFrame P p₀ (boundaryParam P p₀ h)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P p₀) h v) = v := by
  have h1 := mfderiv_comp h
    ((contMDiffAt_boundaryCoord (incl_boundaryParam_mem_source hh)).mdifferentiableAt (by simp))
    ((contMDiffAt_boundaryParam hh).mdifferentiableAt (by simp))
  have hid : (boundaryCoord P p₀ ∘ boundaryParam P p₀) =ᶠ[𝓝 h] id :=
    ((isOpen_boundaryCoordRange P p₀).eventually_mem hh).mono fun q hq =>
      boundaryCoord_boundaryParam hq
  rw [hid.mfderiv_eq, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The sign of the frame of the parametrisation and that of the model frame. -/
theorem frameSign_boundaryParam_eq (hh : h ∈ boundaryCoordRange P p₀) :
    Manifold.frameSign (P.boundaryOrientation.toFun (boundaryParam P p₀ h)) (fun a =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P p₀) h
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
      SignType.sign (boundaryFrame P p₀ (boundaryParam P p₀ h)).det *
        relativeSign P.boundaryOrientation (boundaryParam P p₀ h) 1 := by
  set β := boundaryParam P p₀ h
  set A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P p₀) h).toLinearMap
  have hA : LinearMap.det A ≠ 0 := det_mfderiv_boundaryParam_ne_zero hh
  have hprod : (boundaryFrame P p₀ β).det * LinearMap.det A = 1 := by
    have hid : (boundaryFrame P p₀ β).toLinearMap ∘ₗ A = LinearMap.id :=
      LinearMap.ext fun v => boundaryFrame_mfderiv_boundaryParam hh v
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp, hid, LinearMap.det_id]
  let sb : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hsb : ⇑sb = fun a => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
    funext a
    simp [sb]
  set o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := P.boundaryOrientation.toFun β with ho
  have h1 : Manifold.frameSign o (fun a =>
      A (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
      SignType.sign (LinearMap.det A) * Manifold.frameSign o sb :=
    (congrArg (Manifold.frameSign o) (funext fun a => congrArg A (congrFun hsb a).symm)).trans
      (Manifold.frameSign_comp_basis o sb A hA)
  have hsign : SignType.sign (boundaryFrame P p₀ β).det = SignType.sign (LinearMap.det A) := by
    rcases lt_or_gt_of_ne hA with hn | hp
    · rw [sign_neg hn, sign_neg (by nlinarith)]
    · rw [sign_pos hp, sign_pos (by nlinarith)]
  rw [relativeSign, pow_one, hsign, ← hsb]
  exact h1

/-- **The frame of a chart at a boundary point**: outward normal first. -/
theorem frameSign_bulk_boundaryParam (hh : h ∈ boundaryCoordRange P p₀) :
    Manifold.frameSign (P.orientation.toFun (P.incl (boundaryParam P p₀ h))) (fun a =>
        tangentCoordChange (𝓡∂ (n + 1)) (P.incl p₀) (P.incl (boundaryParam P p₀ h))
          (P.incl (boundaryParam P p₀ h))
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
      -Manifold.frameSign (P.boundaryOrientation.toFun (boundaryParam P p₀ h)) fun a =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P p₀) h
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) := by
  set p := boundaryParam P p₀ h
  have hy := incl_boundaryParam_mem_source hh
  set D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange (𝓡∂ (n + 1)) (P.incl p₀) (P.incl p) (P.incl p)
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P p₀) h)
  have hinv : ∀ U, D (collapseChange P p₀ p U) = U := fun U =>
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  have hlift : ∀ v, D (horizontalLift n v) = inclDeriv P p (A v) := fun v => by
    have h1 := collapseChange_inclDeriv hy (A v)
    rw [show boundaryFrame P p₀ p (A v) = v from boundaryFrame_mfderiv_boundaryParam hh v] at h1
    rw [← h1, hinv]
  have hin : 0 < D (EuclideanSpace.single 0 1) 0 := by
    set U := collapseChange P p₀ p (EuclideanSpace.single 0 1) with hU
    have h1 : U = collapseHeight P p₀ p • EuclideanSpace.single 0 1 +
        horizontalLift n (horizontalPart U) := by
      ext l
      refine Fin.cases ?_ (fun i => ?_) l <;>
        simp [collapseHeight, ← hU, horizontalPart, Fin.succ_ne_zero]
    have h2 := congrArg (fun V => D V 0) h1
    simp only [hU, hinv, map_add, map_smul, hlift, PiLp.add_apply, PiLp.smul_apply,
      inclDeriv_apply_zero, add_zero, smul_eq_mul] at h2
    rw [show (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 1 by simp] at h2
    exact pos_of_mul_pos_right (h2 ▸ one_pos) (collapseHeight_pos hy).le
  have hD : LinearMap.det D.toLinearMap ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero (𝓡∂ (n + 1)) hy
  have hA : LinearMap.det A.toLinearMap ≠ 0 := det_mfderiv_boundaryParam_ne_zero hh
  let sM : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  let sN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) (P.incl p)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  let cM : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (TangentSpace (𝓡∂ (n + 1)) (P.incl p)) :=
    sM.map (LinearMap.equivOfDetNeZero D.toLinearMap hD :
      EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  let bN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) p) :=
    sN.map (LinearMap.equivOfDetNeZero A.toLinearMap hA :
      EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hcM : ∀ a, cM a =
      D (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) := fun a => by
    refine (Basis.map_apply _ _ a).trans (congrArg D ?_)
    simp [sM]
  have hbN : ∀ a, bN a =
      A (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) := fun a => by
    refine (Basis.map_apply _ _ a).trans (congrArg A ?_)
    simp [sN]
  obtain ⟨hd, hor⟩ := P.isBoundary.2.2.2.2
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := Fin.cast hd 0
  let s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝˣ := fun a =>
    if a = i₀ then -1 else 1
  have hi₀ : Fin.cast finrank_euclideanSpace_fin i₀ = (0 : Fin (n + 1)) := Fin.ext (by simp [i₀])
  let c := cM.unitsSMul s
  have hout : Manifold.IsOutwardPointing (𝓡∂ (n + 1)) (P.incl p) (c (Fin.cast hd 0)) := by
    refine (Manifold.isOutwardPointing_iff_apply_zero_neg (P.incl p) _).2
      ⟨isBoundaryPoint_incl P p, ?_⟩
    have hc0 : c (Fin.cast hd 0) = -(D (EuclideanSpace.single 0 1)) := by
      show cM.unitsSMul s i₀ = _
      rw [Basis.unitsSMul_apply, hcM, hi₀, show s i₀ = -1 from if_pos rfl]
      exact neg_one_smul ℝ _
    rw [hc0]
    simpa using hin
  have hside : ∀ i, c (Fin.cast hd i.succ) = mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl p (bN i) := by
    intro i
    have hne : Fin.cast hd i.succ ≠ i₀ := by simp [i₀, Fin.ext_iff]
    have hidx : Fin.cast finrank_euclideanSpace_fin (Fin.cast hd i.succ) =
        (Fin.cast finrank_euclideanSpace_fin i : Fin n).succ := Fin.ext (by simp)
    have hlift' : horizontalLift n
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i : Fin n).succ 1 := by
      ext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [(Fin.succ_ne_zero _).symm]
      · simp [Fin.succ_inj]
    have h1 : c (Fin.cast hd i.succ) = cM (Fin.cast hd i.succ) := by
      show cM.unitsSMul s _ = _
      rw [Basis.unitsSMul_apply]
      simp [s, hne]
    rw [h1, hcM, hidx, ← hlift', hlift, hbN]
    rfl
  have hiff := hor p bN c hout hside
  have hsigns : Manifold.frameSign (P.boundaryOrientation.toFun p) bN =
      Manifold.frameSign (P.orientation.toFun (P.incl p)) c := by
    by_cases hb : bN.orientation = P.boundaryOrientation.toFun p
    · rw [Manifold.frameSign_basis_of_eq hb, Manifold.frameSign_basis_of_eq (hiff.1 hb)]
    · rw [Manifold.frameSign_basis_of_ne hb,
        Manifold.frameSign_basis_of_ne fun hc => hb (hiff.2 hc)]
  have hJ : LinearMap.det (cM.constr ℝ ⇑c) = -1 := by
    have h1 := cM.det_comp (cM.constr ℝ ⇑c) cM
    rw [show ⇑(cM.constr ℝ ⇑c) ∘ ⇑cM = ⇑c from funext fun i => cM.constr_basis ℝ _ i,
      Basis.det_self, mul_one] at h1
    rw [← h1, show ⇑c = fun a => ((s a : ℝ)) • cM a from funext fun a => by
      rw [show c a = cM.unitsSMul s a from rfl, Basis.unitsSMul_apply, Units.smul_def],
      AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one,
      Finset.prod_eq_single i₀ (fun a _ ha => by simp [s, ha]) (by simp)]
    simp [s]
  have hflip : Manifold.frameSign (P.orientation.toFun (P.incl p)) c =
      -Manifold.frameSign (P.orientation.toFun (P.incl p)) cM := by
    have h1 := Manifold.frameSign_comp_basis (P.orientation.toFun (P.incl p)) cM (cM.constr ℝ ⇑c)
      (by rw [hJ]; norm_num)
    rw [show ⇑(cM.constr ℝ ⇑c) ∘ ⇑cM = ⇑c from funext fun i => cM.constr_basis ℝ _ i, hJ] at h1
    simpa using h1
  have e1 := funext hcM
  have e2 := funext hbN
  rw [hflip, e2, e1] at hsigns
  exact neg_eq_iff_eq_neg.1 hsigns.symm

section Cluster

variable {k m k' kOut m' mOut : ℕ} {σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k}
  {π : Fin m' ⊕ Fin mOut ≃ Fin m} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

/-- **The sign at a collapsed configuration** and the sign of its outer configuration. -/
theorem straightSign_boundaryBlowup_zero (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) {b : ConfigurationVector n kOut (mOut + 1)}
    (hb : b.2 0 ∈ boundaryCoordRange P p₀) {ε : ℝ}
    (hε : ε = Manifold.frameSign (P.boundaryOrientation.toFun (boundaryParam P p₀ (b.2 0)))
      fun a => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P p₀) (b.2 0)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) :
    ∃ R : ℝ,
      straightSign P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b = ε * R ∧
      straightSign P x₀ y₀ (boundaryBlowup σ π (0, (b, 0))) = (-ε) ^ (k' + 1) * ε ^ m' * R := by
  let fM : P.M → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun c z =>
    Manifold.frameSign (P.orientation.toFun ((extChartAt (𝓡∂ (n + 1)) c).symm z)) fun a =>
      tangentCoordChange (𝓡∂ (n + 1)) c ((extChartAt (𝓡∂ (n + 1)) c).symm z)
        ((extChartAt (𝓡∂ (n + 1)) c).symm z)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
  let fN : P.N → EuclideanSpace ℝ (Fin n) → ℝ := fun c z =>
    Manifold.frameSign (P.boundaryOrientation.toFun (boundaryParam P c z)) fun a =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P c) z
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
  refine ⟨(∏ i : Fin kOut, fM (x₀ (σ (Sum.inr i))) (b.1 i)) *
    ∏ i : Fin mOut, fN (y₀ (π (Sum.inr i))) (b.2 i.succ), ?_, ?_⟩
  · show (∏ i, fM (outerBulk P x₀ σ i) (b.1 i)) *
      ∏ i, fN (outerBoundary π P y₀ p₀ i) (b.2 i) = _
    rw [Fin.prod_univ_succ]
    simp only [outerBoundary, outerBulk, Fin.cons_zero, Fin.cons_succ]
    rw [show fN p₀ (b.2 0) = ε from hε.symm]
    ring
  · set v := boundaryBlowup σ π ((0 : ℝ), (b, (0 : ConfigurationVector n k' m')))
    show (∏ i, fM (x₀ i) (v.1 i)) * ∏ i, fN (y₀ i) (v.2 i) = _
    have hy₀ : ∀ i, y₀ (π (Sum.inl i)) = p₀ := fun i =>
      P.isBoundary.2.1.injective ((hbase.2.2 i).trans hp₀.symm)
    have h1 : ∀ i, fM (x₀ (σ (Sum.inl i))) (v.1 (σ (Sum.inl i))) = -ε := fun i => by
      have hz : v.1 (σ (Sum.inl i)) = horizontalLift n (b.2 0) := by
        simp only [v, boundaryBlowup, boundaryModelMap_fst_inl, zero_smul, add_zero]
      have hc : x₀ (σ (Sum.inl i)) = P.incl p₀ := (hbase.2.1 i).trans hp₀.symm
      rw [hz, hc, hε, ← frameSign_bulk_boundaryParam hb]
      simp only [fM]
      rw [← incl_boundaryParam hb]
    have h2 : ∀ i, fM (x₀ (σ (Sum.inr i))) (v.1 (σ (Sum.inr i))) =
        fM (x₀ (σ (Sum.inr i))) (b.1 i) := fun i => by
      simp only [v, boundaryBlowup, boundaryModelMap_fst_inr]
    have h3 : ∀ i, fN (y₀ (π (Sum.inl i))) (v.2 (π (Sum.inl i))) = ε := fun i => by
      simp only [v, boundaryBlowup, boundaryModelMap_snd_inl, zero_smul, add_zero, hy₀, hε, fN]
    have h4 : ∀ i, fN (y₀ (π (Sum.inr i))) (v.2 (π (Sum.inr i))) =
        fN (y₀ (π (Sum.inr i))) (b.2 i.succ) := fun i => by
      simp only [v, boundaryBlowup, boundaryModelMap_snd_inr]
    rw [← Equiv.prod_comp σ, ← Equiv.prod_comp π, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [h1, h2, h3, h4, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

end Cluster

end BVBFV
