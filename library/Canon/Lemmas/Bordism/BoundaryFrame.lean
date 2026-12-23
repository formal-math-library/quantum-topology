/-
The frame map of the outgoing end of a collared bordism, and the spin boundary of a bordism
from the empty manifold.
-/
import Canon.Bordism.Ends
import Canon.Manifold.SpinBoundary
import Canon.Manifold.RotationLoop
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.PlaneToHalfCylinder

/-!
# The frame map of the outgoing end of a bordism

Let `W` be a collared oriented bordism with outgoing end `N`, of dimension `m`, and let
`j : N → W` be the inclusion of the outgoing end, `j y = c (0, y)` for the out-collar
`c : [0, ∞) × N → W`.  A positively oriented frame `(e_1, …, e_m)` of `N` at `y` gives the frame
`(ν, dj e_1, …, dj e_m)` of `W` at `j y`, where `ν = dc (-e, 0)` is the image of the vector
pointing out of the collar, `e` being the unit vector of the half line.  The out-collar reverses
the product orientation, for which `(e, 0), (0, e_1), …, (0, e_m)` is positive, so the new frame
is positive; its first vector points outward; and the construction is a continuous map of
oriented frame bundles that carries rotation loops to rotation loops.  When the incoming end is
empty this makes `N`, with the pull-back of any spin structure of `W`, the spin boundary of `W`.

## Main definitions

* `BordismB.outCollarDeriv W y`: the differential of the out-collar at the point `(0, y)`.
* `BordismB.outFrame W h`: the map of oriented frame bundles.

## Main results

* `Orientation.exists_basis_of_map_prod_eq_neg`: the linear algebra of the reversed first vector.
* `BordismB.outCollarDeriv_apply_zero_pos`: the collar direction points inward.
* `BordismB.exists_boundaryFrame`: the frame map, with its three properties and the rotation
  loops.
* `BordismB.exists_isBoundaryOf_outEnd`: the outgoing end of a connected bordism from the empty
  manifold is its spin boundary.
-/

open Module
open scoped Manifold ContDiff

/-- **A basis with its first vector reversed.**  Let `A` be a linear isomorphism from `V₁ × V₂`,
with `V₁` a line, onto `V₃` which carries the product of the orientations of the bases `β` of
`V₁` and `b` of `V₂` to the opposite of the orientation `o₃`.  Then the vectors
`A (-β_0, 0), A (0, b_1), …, A (0, b_n)` form a basis of `V₃` with the orientation `o₃`. -/
theorem Orientation.exists_basis_of_map_prod_eq_neg
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃]
    (A : (V₁ × V₂) ≃ₗ[ℝ] V₃) (β : Basis (Fin (finrank ℝ V₁)) ℝ V₁) (h₁ : finrank ℝ V₁ = 1)
    (b : Basis (Fin (finrank ℝ V₂)) ℝ V₂) (o₃ : Orientation ℝ V₃ (Fin (finrank ℝ V₃)))
    (hor : Orientation.reindex ℝ V₃ (finCongr A.finrank_eq)
      (Orientation.map (Fin (finrank ℝ (V₁ × V₂))) A
        (Orientation.prod β.orientation b.orientation)) = -o₃)
    (h : finrank ℝ V₂ + 1 = finrank ℝ V₃) :
    ∃ C : Basis (Fin (finrank ℝ V₃)) ℝ V₃, C.orientation = o₃ ∧
      C (Fin.cast h 0) = A (-(β ⟨0, by omega⟩), 0) ∧ ∀ i, C (Fin.cast h i.succ) = A (0, b i) := by
  let B : Basis (Fin (finrank ℝ (V₁ × V₂))) ℝ (V₁ × V₂) :=
    (β.prod b).reindex (Orientation.finSumFinrankEquiv ℝ V₁ V₂)
  let B' : Basis (Fin (finrank ℝ V₃)) ℝ V₃ := (B.map A).reindex (finCongr A.finrank_eq)
  have hB' : B'.orientation = -o₃ := by
    rw [Basis.orientation_reindex, Basis.orientation_map, ← Orientation.prod_basis_orientation]
    exact hor
  have hinl : ∀ i₀ : Fin (finrank ℝ V₁), B' (Fin.cast h 0) = A (β i₀, 0) := by
    intro i₀
    have hk : (Orientation.finSumFinrankEquiv ℝ V₁ V₂).symm
        ((finCongr A.finrank_eq).symm (Fin.cast h 0)) = Sum.inl i₀ := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      have hi : (i₀ : ℕ) = 0 := by have := i₀.2; omega
      simp [Orientation.finSumFinrankEquiv, hi]
    rw [show B' = (B.map A).reindex (finCongr A.finrank_eq) from rfl, Basis.reindex_apply,
      Basis.map_apply, show B = (β.prod b).reindex (Orientation.finSumFinrankEquiv ℝ V₁ V₂)
        from rfl, Basis.reindex_apply, hk]
    congr 1
    exact Prod.ext (Basis.prod_apply_inl_fst β b i₀) (Basis.prod_apply_inl_snd β b i₀)
  have hinr : ∀ i : Fin (finrank ℝ V₂), B' (Fin.cast h i.succ) = A (0, b i) := by
    intro i
    have hk : (Orientation.finSumFinrankEquiv ℝ V₁ V₂).symm
        ((finCongr A.finrank_eq).symm (Fin.cast h i.succ)) = Sum.inr i := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [Orientation.finSumFinrankEquiv, h₁]
      omega
    rw [show B' = (B.map A).reindex (finCongr A.finrank_eq) from rfl, Basis.reindex_apply,
      Basis.map_apply, show B = (β.prod b).reindex (Orientation.finSumFinrankEquiv ℝ V₁ V₂)
        from rfl, Basis.reindex_apply, hk]
    congr 1
    exact Prod.ext (Basis.prod_apply_inr_fst β b i) (Basis.prod_apply_inr_snd β b i)
  refine ⟨B'.unitsSMul (Function.update 1 (Fin.cast h 0) (-1)), ?_, ?_, fun i => ?_⟩
  · rw [Basis.orientation_neg_single, hB']
    exact Orientation.neg_neg_eq o₃
  · rw [Basis.unitsSMul_apply, Function.update_self, hinl ⟨0, by omega⟩]
    rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, ← map_neg, Prod.neg_mk,
      neg_zero]
  · have hne : Fin.cast h i.succ ≠ Fin.cast h 0 := fun e =>
      Fin.succ_ne_zero i (Fin.cast_injective h e)
    rw [Basis.unitsSMul_apply, Function.update_of_ne hne, Pi.one_apply, one_smul, hinr]

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The differential of the out-collar at the point `(0, y)`. -/
def outCollarDeriv (y : N.carrier) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (Manifold.halfLineMk 0, y)

/-- The out-collar of a bordism is differentiable at every point. -/
theorem mdifferentiableAt_outCollar (q : EuclideanHalfSpace 1 × N.carrier) :
    MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar q :=
  (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp)) q

/-- The differential of the inclusion of the outgoing end is the differential of the out-collar
on the vectors tangent to the slice `{0} × N`. -/
theorem mfderiv_outEnd_apply (y : N.carrier) (v : EuclideanSpace ℝ (Fin m)) :
    mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd y v = W.outCollarDeriv y (0, v) := by
  have hιs : ContMDiff (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun y : N.carrier => (Manifold.halfLineMk 0, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hι : MDifferentiableAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m))
      (fun y : N.carrier => (Manifold.halfLineMk 0, y)) y :=
    (hιs.mdifferentiable (by simp)) y
  have hd : mfderiv (𝓡 m) (𝓡∂ (m + 1))
      (fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y)) y =
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (Manifold.halfLineMk 0, y)).comp
        (mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : N.carrier => (Manifold.halfLineMk 0, y)) y) :=
    mfderiv_comp y (W.mdifferentiableAt_outCollar _) hι
  change mfderiv (𝓡 m) (𝓡∂ (m + 1))
    (fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y)) y v = _
  rw [hd, mfderiv_prod_right]
  rfl

/-- The differential of the out-collar at `(0, y)` is bijective. -/
theorem bijective_outCollarDeriv (y : N.carrier) : Function.Bijective (W.outCollarDeriv y) := by
  unfold outCollarDeriv
  rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe
    (W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, y)) (by simp)]
  exact ContinuousLinearEquiv.bijective _

/-- **The positive frame given by a positive frame of the outgoing end.**  For a positive basis
`b` of the tangent space of `N` at `y`, the vectors `dc (-e, 0), dc (0, b_1), …, dc (0, b_m)`,
with `dc` the differential of the out-collar at `(0, y)` and `e` the unit vector of the half
line, form a positive basis of the tangent space of `W` at the point `W.outEnd y`: the out-collar
reverses the product orientation, in which `(e, 0), (0, b_1), …, (0, b_m)` is positive. -/
theorem exists_basis_outCollarDeriv (y : N.carrier)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡 m) y))
    (hb : b.orientation = N.orientation.toFun y) :
    ∃ C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
        (TangentSpace (𝓡∂ (m + 1)) (W.outEnd y)),
      C.orientation = W.orientation.toFun (W.outEnd y) ∧
        C (Fin.cast h 0) = W.outCollarDeriv y (-(EuclideanSpace.single 0 1), 0) ∧
          ∀ i, C (Fin.cast h i.succ) = W.outCollarDeriv y (0, b i) := by
  obtain ⟨A, hA, hor⟩ := W.reverses_outCollar (Manifold.halfLineMk 0, y)
  let β : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  have h₁ : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hβ : β ⟨0, by omega⟩ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simp [β]
  have hor' : Orientation.reindex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (finCongr A.finrank_eq)
      (Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))))
        A (Orientation.prod β.orientation (N.orientation.toFun y))) =
      -(W.orientation.toFun (W.outEnd y)) := hor
  rw [← hb] at hor'
  obtain ⟨C, hC, hC0, hCi⟩ := Orientation.exists_basis_of_map_prod_eq_neg
    (V₁ := EuclideanSpace ℝ (Fin 1)) (V₂ := EuclideanSpace ℝ (Fin m))
    (V₃ := EuclideanSpace ℝ (Fin (m + 1))) A β h₁ b (W.orientation.toFun (W.outEnd y)) hor' h
  refine ⟨C, hC, ?_, fun i => ?_⟩
  · exact hC0.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 1) => A (-v, 0)) hβ).trans (hA _))
  · exact (hCi i).trans (hA _)

/-- The points of the outgoing end are boundary points of the bordism. -/
theorem isBoundaryPoint_outEnd (y : N.carrier) : (𝓡∂ (m + 1)).IsBoundaryPoint (W.outEnd y) := by
  have h : W.outEnd y ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
    rw [W.boundary_eq]
    exact Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
  exact h

/-- **The collar direction points inward.**  Read in the preferred chart of `W` at the point
`W.outEnd y`, the image under the differential of the out-collar of the unit vector of the half
line has a positive coordinate `0`. -/
theorem outCollarDeriv_apply_zero_pos (y : N.carrier) :
    0 < (W.outCollarDeriv y (EuclideanSpace.single 0 1, 0)) 0 := by
  have hb := W.isBoundaryPoint_outEnd y
  refine lt_of_le_of_ne ?_ (fun h0 => ?_)
  · -- the path `t ↦ outCollar (t, y)` starts at a boundary point
    let γ : ℝ → EuclideanHalfSpace 1 × N.carrier := fun t => (Manifold.halfLineMk t, y)
    have hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 m)) γ (Set.Ici 0) 0
        (((ContinuousLinearMap.id ℝ ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
            (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) :=
      (Manifold.hasMFDerivWithinAt_halfLineMk le_rfl).prodMk (hasMFDerivWithinAt_const ..)
    have hc : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (γ 0)
        (W.outCollarDeriv y) := (W.mdifferentiableAt_outCollar _).hasMFDerivAt
    have hp := (hc.comp_hasMFDerivWithinAt (0 : ℝ) hγ).mono
      (Set.Ico_subset_Ici_self : Set.Ico (0 : ℝ) 1 ⊆ Set.Ici 0)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Set.Ico (0 : ℝ) 1) 0 :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Ico (0 : ℝ) 1 0 ⟨le_rfl, one_pos⟩)
    have h1 := Manifold.zero_le_mfderivWithin_apply_zero (ε := 1) one_pos
      hp.mdifferentiableWithinAt hb
    rw [hp.mfderivWithin hu] at h1
    have h2 : (W.outCollarDeriv y).comp (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
          (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) 1 =
        W.outCollarDeriv y (EuclideanSpace.single 0 1, 0) := by
      rw [ContinuousLinearMap.comp_apply]
      congr 1
      simp
    rw [← h2]
    exact h1
  · -- otherwise the differential of the collar would not be onto
    have hout : ∀ v : EuclideanSpace ℝ (Fin m), (W.outCollarDeriv y (0, v)) 0 = 0 := by
      intro v
      have h1 := Manifold.mfderiv_apply_zero_eq_zero (I := 𝓡 m) (j := W.outEnd) (x := y)
        ((W.contMDiff_outEnd.mdifferentiable (by simp)) y)
        (BoundarylessManifold.isInteriorPoint' y) hb v
      rw [W.mfderiv_outEnd_apply] at h1
      exact h1
    obtain ⟨u, hu⟩ := (W.bijective_outCollarDeriv y).2 (EuclideanSpace.single 0 1)
    have hdec : u = (u.1 0) • ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin m))) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))
        + (0, u.2) := by
      refine Prod.ext ?_ (by simp)
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have h2 : (W.outCollarDeriv y u) 0 = 0 := by
      rw [hdec, map_add, map_smul]
      simp [← h0, hout]
    rw [hu] at h2
    simp at h2


/-- The `k`-th vector of the frame of `W` given by a frame `p` of the outgoing end, as a point
of the tangent bundle of `W`: first the image `dc (-e, 0)` at the point `W.outEnd y` of the
vector pointing out of the collar, then the images of the vectors of `p` under the differential
of the inclusion of the outgoing end. -/
def outFrameVec
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation)
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) :
    TangentBundle (𝓡∂ (m + 1)) W.carrier :=
  Fin.cases (motive := fun _ => TangentBundle (𝓡∂ (m + 1)) W.carrier)
    (tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar
      ⟨(Manifold.halfLineMk 0, p.1.1), (-(EuclideanSpace.single 0 1), 0)⟩)
    (fun i => tangentMap (𝓡 m) (𝓡∂ (m + 1)) W.outEnd (p.1.2 i))
    (Fin.cast h.symm k)

/-- The first vector of `W.outFrameVec h p` is the image `dc (-e, 0)` of the vector pointing out
of the collar, at the point `W.outEnd y`. -/
theorem outFrameVec_zero
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation) :
    W.outFrameVec h p (Fin.cast h 0) =
      ⟨W.outEnd p.1.1, W.outCollarDeriv p.1.1 (-(EuclideanSpace.single 0 1), 0)⟩ := by
  unfold outFrameVec
  rw [Fin.cast_cast, Fin.cast_eq_self, Fin.cases_zero]
  rfl

/-- The later vectors of `W.outFrameVec h p` are the images of the vectors of the frame `p`
under the differential of the inclusion of the outgoing end. -/
theorem outFrameVec_succ
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    W.outFrameVec h p (Fin.cast h i.succ) =
      ⟨W.outEnd p.1.1, mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd p.1.1
        (Manifold.OrientedFrameBundle.vec p i)⟩ := by
  unfold outFrameVec
  rw [Fin.cast_cast, Fin.cast_eq_self, Fin.cases_succ]
  obtain ⟨b, hb, hv⟩ := p.2
  change tangentMap (𝓡 m) (𝓡∂ (m + 1)) W.outEnd (p.1.2 i) =
    ⟨W.outEnd p.1.1, mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd p.1.1 (p.1.2 i).2⟩
  rw [hv i]
  rfl

/-- The vectors `W.outFrameVec h p` form a positively oriented frame of `W` at the point
`W.outEnd y`. -/
theorem isOrientedFrame_outFrameVec
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation) :
    Manifold.IsOrientedFrame W.orientation (W.outEnd p.1.1, W.outFrameVec h p) := by
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨C, hC, hC0, hCi⟩ := W.exists_basis_outCollarDeriv p.1.1 h b hb
  refine ⟨C, hC, fun k => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = Fin.cast h l := ⟨Fin.cast h.symm k, by simp⟩
  refine Fin.cases ?_ (fun i => ?_) l
  · change W.outFrameVec h p (Fin.cast h 0) = ⟨W.outEnd p.1.1, C (Fin.cast h 0)⟩
    rw [outFrameVec_zero]
    exact congrArg _ hC0.symm
  · change W.outFrameVec h p (Fin.cast h i.succ) = ⟨W.outEnd p.1.1, C (Fin.cast h i.succ)⟩
    rw [outFrameVec_succ]
    have hvec : Manifold.OrientedFrameBundle.vec p i = b i := by
      change (p.1.2 i).2 = b i
      rw [hv i]
    rw [hvec]
    exact congrArg _ ((W.mfderiv_outEnd_apply p.1.1 (b i)).trans (hCi i).symm)


/-- The vector `(-e, 0)` at the point `(0, y)` of the collar depends continuously on `y`. -/
theorem continuous_collarVector (N : ClosedOrientedManifold m) :
    Continuous fun y : N.carrier =>
      (⟨(Manifold.halfLineMk 0, y), (-(EuclideanSpace.single 0 1), 0)⟩ :
        TangentBundle ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier)) := by
  have h1 : Continuous fun y : N.carrier =>
      ((⟨Manifold.halfLineMk 0, -(EuclideanSpace.single 0 1)⟩ :
        TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)),
        (Bundle.zeroSection (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) y :
          TangentBundle (𝓡 m) N.carrier)) :=
    continuous_const.prodMk
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 m) : N.carrier → Type _)
        (IB := 𝓡 m) (n := 0)).continuous
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1)
    (I' := 𝓡 m) (M' := N.carrier) (n := 0)).continuous.comp h1

/-- **The frame map of the outgoing end.**  The map from the oriented frame bundle of the
outgoing end `N` of a bordism `W` to the oriented frame bundle of `W`: the frame
`(e_1, …, e_m)` at `y` goes to the frame `(ν, dj e_1, …, dj e_m)` at the point `j y` of the
boundary, with `j` the inclusion of the outgoing end and `ν` the image of the vector pointing out
of the collar. -/
def outFrame
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :
    C(Manifold.OrientedFrameBundle N.orientation, Manifold.OrientedFrameBundle W.orientation) where
  toFun p := ⟨(W.outEnd p.1.1, W.outFrameVec h p), W.isOrientedFrame_outFrameVec h p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (W.outEnd.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun k => ?_)
    unfold outFrameVec
    refine Fin.cases ?_ (fun i => ?_) (Fin.cast h.symm k)
    · exact ((W.isLocalDiffeomorph_outCollar.contMDiff.continuous_tangentMap (by simp)).comp
        (continuous_collarVector N)).comp (continuous_fst.comp continuous_subtype_val)
    · exact (W.contMDiff_outEnd.continuous_tangentMap (by simp)).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))


/-- The first vector of the frame `W.outFrame h p`. -/
theorem vec_outFrame_zero
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation) :
    Manifold.OrientedFrameBundle.vec (W.outFrame h p) (Fin.cast h 0) =
      W.outCollarDeriv p.1.1 (-(EuclideanSpace.single 0 1), 0) :=
  congrArg (fun q : TangentBundle (𝓡∂ (m + 1)) W.carrier =>
    (q.2 : EuclideanSpace ℝ (Fin (m + 1)))) (W.outFrameVec_zero h p)

/-- The later vectors of the frame `W.outFrame h p`. -/
theorem vec_outFrame_succ
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    Manifold.OrientedFrameBundle.vec (W.outFrame h p) (Fin.cast h i.succ) =
      mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd p.1.1 (Manifold.OrientedFrameBundle.vec p i) :=
  congrArg (fun q : TangentBundle (𝓡∂ (m + 1)) W.carrier =>
    (q.2 : EuclideanSpace ℝ (Fin (m + 1)))) (W.outFrameVec_succ h p i)

/-- The first vector of the frame `W.outFrame h p` points outward. -/
theorem isOutwardPointing_vec_outFrame
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation) :
    Manifold.IsOutwardPointing (𝓡∂ (m + 1)) (W.outFrame h p).1.1
      (Manifold.OrientedFrameBundle.vec (W.outFrame h p) (Fin.cast h 0)) := by
  refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
    ⟨W.isBoundaryPoint_outEnd p.1.1, ?_⟩
  rw [vec_outFrame_zero]
  have h1 : ((-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), (0 : EuclideanSpace ℝ (Fin m))) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
      -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) := by
    rw [Prod.neg_mk, neg_zero]
  rw [h1, map_neg, PiLp.neg_apply, neg_neg_iff_pos]
  exact W.outCollarDeriv_apply_zero_pos p.1.1

/-- The frame map of the outgoing end carries rotation loops to rotation loops. -/
theorem outFrame_rotationLoop
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : Manifold.OrientedFrameBundle N.orientation)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) (hij : i ≠ j) (z : Circle) :
    W.outFrame h (Manifold.OrientedFrameBundle.rotationLoop p i j hij z) =
      Manifold.OrientedFrameBundle.rotationLoop (W.outFrame h p) (Fin.cast h i.succ)
        (Fin.cast h j.succ) (fun e => hij (Fin.succ_injective _ (Fin.cast_injective h e))) z := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun k => ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = Fin.cast h l := ⟨Fin.cast h.symm k, by simp⟩
  change W.outFrameVec h (Manifold.OrientedFrameBundle.rotationLoop p i j hij z) (Fin.cast h l) =
    ⟨W.outEnd p.1.1, Manifold.OrientedFrameBundle.rotatedVec (W.outFrame h p) (Fin.cast h i.succ)
      (Fin.cast h j.succ) z (Fin.cast h l)⟩
  refine Fin.cases ?_ (fun l => ?_) l
  · rw [outFrameVec_zero]
    unfold Manifold.OrientedFrameBundle.rotatedVec
    rw [if_neg (fun e => Fin.succ_ne_zero i (Fin.cast_injective h e).symm),
      if_neg (fun e => Fin.succ_ne_zero j (Fin.cast_injective h e).symm), vec_outFrame_zero]
    rfl
  · rw [outFrameVec_succ]
    change (⟨W.outEnd p.1.1, mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd p.1.1
      (Manifold.OrientedFrameBundle.rotatedVec p i j z l)⟩ : TangentBundle _ _) = _
    congr 1
    unfold Manifold.OrientedFrameBundle.rotatedVec
    have hl : ∀ a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))),
        Fin.cast h l.succ = Fin.cast h a.succ ↔ l = a := fun a => by
      rw [(Fin.cast_injective h).eq_iff, Fin.succ_inj]
    simp only [hl]
    split_ifs
    · rw [map_add, map_smul, map_smul, vec_outFrame_succ, vec_outFrame_succ]
      rfl
    · rw [map_add, map_smul, map_smul, vec_outFrame_succ, vec_outFrame_succ]
      rfl
    · rw [vec_outFrame_succ]

/-- **The frame map of the outgoing end.**  For a bordism `W` with outgoing end `N` there is a
map `F` from the oriented frame bundle of `N` to that of `W` which sends a frame
`(e_1, …, e_m)` at `y` to a frame `(ν, dj e_1, …, dj e_m)` at `j y`, with `j` the inclusion of
the outgoing end and `ν` an outward pointing vector, and which carries the rotation loop of a
frame in the plane of `e_i` and `e_j` to the rotation loop of its image in the plane of `dj e_i`
and `dj e_j`. -/
theorem exists_boundaryFrame (W : BordismB M N) :
    ∃ (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
      (F : C(Manifold.OrientedFrameBundle N.orientation,
        Manifold.OrientedFrameBundle W.orientation)),
      (∀ p : Manifold.OrientedFrameBundle N.orientation,
        (F p).1.1 = W.outEnd p.1.1 ∧
          Manifold.IsOutwardPointing (𝓡∂ (m + 1)) (F p).1.1
            (Manifold.OrientedFrameBundle.vec (F p) (Fin.cast h 0)) ∧
          ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))), (F p).1.2 (Fin.cast h i.succ) =
            ⟨W.outEnd p.1.1, mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd p.1.1
              (Manifold.OrientedFrameBundle.vec p i)⟩) ∧
      ∀ (p : Manifold.OrientedFrameBundle N.orientation)
        (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) (hij : i ≠ j),
        F.comp (Manifold.OrientedFrameBundle.rotationLoop p i j hij) =
          Manifold.OrientedFrameBundle.rotationLoop (F p) (Fin.cast h i.succ) (Fin.cast h j.succ)
            (fun e => hij (Fin.succ_injective _ (Fin.cast_injective h e))) := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  exact ⟨h, W.outFrame h, fun p => ⟨rfl, W.isOutwardPointing_vec_outFrame h p,
    fun i => W.outFrameVec_succ h p i⟩,
    fun p i j hij => ContinuousMap.ext fun z => W.outFrame_rotationLoop h p i j hij z⟩


/-- **The spin boundary of a bordism from the empty manifold.**  Let `W` be a connected bordism
from the empty manifold to a connected manifold `N` of positive dimension.  There is a map `F` of
oriented frame bundles, from that of `N` to that of `W`, such that for every spin structure `τ`
of `W` some spin structure of `N` makes `N` the spin boundary of `W` by the inclusion of the
outgoing end and the map `F`: the pull-back of `τ` along `F`. -/
theorem exists_isBoundaryOf_outEnd [NeZero m] (W : BordismB M N) [IsEmpty M.carrier]
    [ConnectedSpace N.carrier] [ConnectedSpace W.carrier] :
    ∃ F : C(Manifold.OrientedFrameBundle N.orientation,
        Manifold.OrientedFrameBundle W.orientation),
      ∀ (p₀ : Manifold.OrientedFrameBundle N.orientation)
        (τ : Manifold.SpinStructureB W.orientation (F p₀)),
        ∃ σ : Manifold.SpinStructureB N.orientation p₀, σ.IsBoundaryOf W.outEnd F τ := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  refine ⟨W.outFrame h, fun p₀ τ => ?_⟩
  refine ⟨⟨τ.1.comp (FundamentalGroup.map (W.outFrame h) p₀), fun p i j hij g hg => ?_⟩, ?_⟩
  · rw [MonoidHom.comp_apply]
    have h1 := hg.map (W.outFrame h)
    have h2 : (W.outFrame h).comp (Manifold.OrientedFrameBundle.rotationLoop p i j hij) =
        Manifold.OrientedFrameBundle.rotationLoop (W.outFrame h p) (Fin.cast h i.succ)
          (Fin.cast h j.succ) (fun e => hij (Fin.succ_injective _ (Fin.cast_injective h e))) :=
      ContinuousMap.ext fun z => W.outFrame_rotationLoop h p i j hij z
    rw [h2] at h1
    exact τ.2 _ _ _ _ _ h1
  · refine ⟨W.contMDiff_outEnd.of_le (by simp), W.isClosedEmbedding_outCollar_zero.isEmbedding,
      ?_, ⟨h, fun p => ⟨rfl, W.isOutwardPointing_vec_outFrame h p,
        fun i => W.outFrameVec_succ h p i⟩, fun x q _ _ => ?_⟩, fun _ => rfl⟩
    · -- the boundary of `W` is the outgoing end, the incoming end being empty
      have hin : W.inCollar '' {p | p.1.1 0 = 0} = ∅ := by
        rw [Set.image_eq_empty]
        exact Set.eq_empty_of_forall_notMem fun p _ => IsEmpty.false p.2
      rw [W.boundary_eq, W.image_outCollar_zero, hin, Set.empty_union]
      rfl
    · exact Manifold.OrientedFrameBundle.exists_proj_eq N.orientation
        (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos m) x

end BordismB
