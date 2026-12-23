/-
The complex connection for which a changed trivialisation is parallel near the boundary.
-/
import Canon.Lemmas.Bordism.P1.TwistField

/-!
# A connection for a changed trivialisation

Let the outward normal and the frame `τ` be parallel near the boundary for a connection `∇`, and let
the p₁-structure `β` be `g τ` for a map `g` to the automorphisms of `ℂ³`.  The connection `∇`
changed by the real part of `g⁻¹ dg`, with the imaginary part of this form as imaginary part, makes
the trivialisation by the outward normal and `β` parallel near the boundary.

## Main results

* `BordismB.cov_eq_frame`: the connection in a parallel frame.
* `BordismB.isParallelP1_twist`: the changed connection.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

/-- The derivative of a linear map applied to a vector, both depending on a point. -/
theorem mvfderiv_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace H Q] {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {B : Q → V →L[ℝ] V'} {f : Q → V} {q : Q}
    (hB : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V') B q) (hf : MDifferentiableAt I 𝓘(ℝ, V) f q)
    (v : TangentSpace I q) :
    mvfderiv I (fun p => B p (f p)) q v = B q (mvfderiv I f q v) + mvfderiv I B q v (f q) := by
  have h : HasMFDerivAt I 𝓘(ℝ, V') (fun p => B p (f p)) q
      (show E →L[ℝ] V' from (B q).comp (show E →L[ℝ] V from mvfderiv I f q) +
        (show E →L[ℝ] V →L[ℝ] V' from mvfderiv I B q).flip (f q)) := by
    refine ⟨hB.continuousAt.clm_apply hf.continuousAt, ?_⟩
    have h := hB.hasMFDerivAt.2.clm_apply hf.hasMFDerivAt.2
    simpa using! h
  exact DFunLike.congr_fun h.mfderiv v

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {g : M → ComplexEnd 3}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

/-- The components of a vector in the frame along the collar. -/
theorem collarFrameMap_ringInverse {q : W.carrier} (hq : q ∈ range W.collar)
    (w : TangentSpace boundingCorners q) :
    collarFrameMap W τ q (Ring.inverse (collarFrameMap W τ q) w) = w := by
  obtain ⟨u, hu⟩ := (bijective_collarFrameMap W τ hq).2 w
  rw [← hu, ringInverse_apply (isUnit_of_bijective (bijective_collarFrameMap W τ hq))]

/-- **The connection in a parallel frame** differentiates the components. -/
theorem cov_eq_frame
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {δ : ℝ} (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {s : (q : W.carrier) → TangentSpace boundingCorners q} {p : EuclideanHalfSpace 1 × M}
    (hp : p.1.1 0 < δ)
    (hs : ContMDiffAt boundingCorners boundingCorners.tangent ∞
      (fun q => (⟨q, s q⟩ : TangentBundle boundingCorners W.carrier)) (W.collar p))
    (v : TangentSpace boundingCorners (W.collar p)) :
    cov s (W.collar p) v = collarFrameMap W τ (W.collar p) (mvfderiv boundingCorners
      (fun q => Ring.inverse (collarFrameMap W τ q) (s q)) (W.collar p) v) := by
  revert v
  set q := W.collar p
  intro v
  set f : W.carrier → BoundingModel := fun q => Ring.inverse (collarFrameMap W τ q) (s q)
  have hq : q ∈ (extChartAt boundingCorners q).source := mem_extChartAt_source q
  have hf : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞ f q :=
    contMDiffAt_frame_inverse W hτ hs
  have hfield : ∀ᶠ y in 𝓝 q, s y = tangentCoordChange boundingCorners q y y
      (frameCoord W τ q y (f y)) := by
    filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) q,
      (isOpen_range_collar W).mem_nhds (mem_range_self p)] with y hy hy'
    exact (collarFrameMap_ringInverse W hy' (s y)).symm.trans (frameField_eq_coord W hy (f y))
  have hS := contMDiffAt_frameCoord W hτ hq
  have h1 := cov_apply_coordinates cov hq
    (f := fun y => frameCoord W τ q y (f y))
    ((hS.clm_apply hf).mdifferentiableAt (by simp)) hfield (hs.mdifferentiableAt (by simp)) v
  have hself : ∀ w : BoundingModel, tangentCoordChange boundingCorners q q q w = w := fun w =>
    tangentCoordChange_self hq
  have e1 : tangentCoordChange boundingCorners q q q
      (cov s q (tangentCoordChange boundingCorners q q q v)) = cov s q v :=
    (congrArg (fun w : BoundingModel => tangentCoordChange boundingCorners q q q (cov s q w))
      (hself v)).trans (hself _)
  refine (e1.symm.trans h1).trans ?_
  have hdiff : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : W.carrier → F},
      ContMDiffAt boundingCorners 𝓘(ℝ, F) ∞ h q →
      DifferentiableWithinAt ℝ (h ∘ (extChartAt boundingCorners q).symm) (range boundingCorners)
        (extChartAt boundingCorners q q) := fun {F} _ _ {h} hh => by
    refine (MDifferentiableAt.comp_mdifferentiableWithinAt (extChartAt boundingCorners q q) ?_
      (mdifferentiableWithinAt_extChartAt_symm
        ((extChartAt boundingCorners q).map_source hq))).differentiableWithinAt
    rw [(extChartAt boundingCorners q).left_inv hq]
    exact hh.mdifferentiableAt (by simp)
  have h2 := ((hdiff hS).hasFDerivWithinAt.clm_apply (hdiff hf).hasFDerivWithinAt).fderivWithin
    (boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range q
      ((extChartAt boundingCorners q).map_source hq)))
  have h3 := frameCoord_parallel W hτ hpar hp hq v
  have h4 := mvfderiv_tangentCoordChange hq (hf.mdifferentiableAt (by simp)) v
  have h5 : fderivWithin ℝ
        ((fun y => frameCoord W τ q y (f y)) ∘ (extChartAt boundingCorners q).symm)
        (range boundingCorners) (extChartAt boundingCorners q q) v =
      frameCoord W τ q q (fderivWithin ℝ (f ∘ (extChartAt boundingCorners q).symm)
        (range boundingCorners) (extChartAt boundingCorners q q) v) +
      fderivWithin ℝ (frameCoord W τ q ∘ (extChartAt boundingCorners q).symm)
        (range boundingCorners) (extChartAt boundingCorners q q) v (f q) := by
    refine (congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L v) h2).trans ?_
    simp only [Function.comp_apply, (extChartAt boundingCorners q).left_inv hq]
    rfl
  have h6 : fderivWithin ℝ (frameCoord W τ q ∘ (extChartAt boundingCorners q).symm)
      (range boundingCorners) (extChartAt boundingCorners q q) v (f q) +
      connectionForm cov q (extChartAt boundingCorners q q) v (frameCoord W τ q q (f q)) = 0 :=
    DFunLike.congr_fun h3 (f q)
  rw [h5, add_assoc, h6, add_zero, ← h4]
  exact (hself _).trans (congrArg (fun w : BoundingModel => collarFrameMap W τ q
    (mvfderiv boundingCorners f q w)) (hself v))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates of a vector of the model space, the normal one first. -/
theorem modelCoord_eq_cons (v : BoundingModel) :
    modelCoord v = Fin.cons (v.1 0 : ℂ) fun i => (v.2 i : ℂ) := by
  funext i
  rw [modelCoord_apply, boundingBasis, Basis.repr_reindex_apply]
  cases i using Fin.cases with
  | zero =>
    rw [show (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 from
      (Equiv.symm_apply_eq _).2 rfl, Basis.prod_repr_inl]
    rfl
  | succ k =>
    rw [show (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm k.succ = Sum.inr k from
      (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.add_comm k.val 1)), Basis.prod_repr_inr]
    rfl

/-- The coordinates of a vector in the changed trivialisation. -/
theorem collarValue_eq_twistLift {β : P1Lift o 0}
    (hβ : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)),
      β.toFun x (0, τ x v) = g x fun i => (v i : ℂ))
    (p : EuclideanHalfSpace 1 × M) (w : TangentSpace boundingCorners (W.collar p)) :
    collarValue W β p w = twistLift W g (W.collar p)
      (modelCoord (Ring.inverse (collarFrameMap W τ (W.collar p)) w)) := by
  set a := Ring.inverse (collarFrameMap W τ (W.collar p)) w with ha
  have h1 : mfderiv boundingCorners boundingCorners W.collar p (productFrameMap τ p a) = w := by
    rw [← collarFrameMap_collar, ha, collarFrameMap_ringInverse W (mem_range_self p)]
  have h2 : (mfderiv boundingCorners boundingCorners W.collar p).inverse w =
      productFrameMap τ p a := by
    rw [← h1, ← (W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp),
      ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  rw [twistLift, collarLift_collar, modelCoord_eq_cons, extendEnd_apply, ← hβ]
  show (Fin.cons (-((show BoundingModel from (mfderiv boundingCorners boundingCorners
    W.collar p).inverse w).1 0 : ℂ)) (β.toFun p.2 (0, (show BoundingModel from
      (mfderiv boundingCorners boundingCorners W.collar p).inverse w).2)) : Fin 4 → ℂ) = _
  rw [h2, productFrameMap_apply]
  simp

/-- **The connection for a changed trivialisation.** -/
theorem isParallelP1_twist [CompactSpace M]
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
    (hgc : ∀ x, Commute (mulI 3) (g x)) {δ : ℝ} (hδ : 0 < δ)
    (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {β : P1Lift o 0} (hβ : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)),
      β.toFun x (0, τ x v) = g x fun i => (v i : ℂ)) :
    IsParallelP1 W β (addBilinear cov (twistField W τ g Complex.reCLM δ))
      (twistField W τ g Complex.imCLM δ) := by
  refine ⟨δ / 3, by linarith, fun s hs p u hp => ?_⟩
  set q := W.collar p with hq
  set v := mfderiv boundingCorners boundingCorners W.collar p u with hv
  set f : W.carrier → BoundingModel := fun y => Ring.inverse (collarFrameMap W τ y) (s y)
  have hf : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞ f q :=
    contMDiffAt_frame_inverse W hτ (hs q)
  have hT := contMDiffAt_twistLift W hg p
  have hcut : collarCut W δ q = 1 := by
    rw [hq, collarCut, collarLift_collar, collarStep_eq_zero hδ hp.le, sub_zero]
  have hleft : mfderiv boundingCorners 𝓘(ℝ, Fin 4 → ℂ)
      (fun y => collarValue W β y (s (W.collar y))) p u =
      twistLift W g q (modelCoord (mvfderiv boundingCorners f q v)) +
        mvfderiv boundingCorners (twistLift W g) q v (modelCoord (f q)) := by
    have hfun : (fun y => collarValue W β y (s (W.collar y))) =
        (fun y => twistLift W g y (modelCoord (f y))) ∘ W.collar :=
      funext fun y => collarValue_eq_twistLift W hβ y (s (W.collar y))
    have hm : ContMDiffAt boundingCorners 𝓘(ℝ, Fin 4 → ℂ) ∞ (fun y => modelCoord (f y)) q :=
      modelCoord.contDiff.comp_contMDiffAt hf
    have hH : MDifferentiableAt boundingCorners 𝓘(ℝ, Fin 4 → ℂ)
        (fun y => twistLift W g y (modelCoord (f y))) (W.collar p) :=
      (hT.clm_apply hm).mdifferentiableAt (by simp)
    have h1 := DFunLike.congr_fun (mfderiv_comp p hH
      (W.isLocalDiffeomorph_collar.mdifferentiable (by simp) p)) u
    have h2 := mvfderiv_clm_apply (hT.mdifferentiableAt (by simp))
      (hm.mdifferentiableAt (by simp)) v
    have h3 : mvfderiv boundingCorners (fun y => modelCoord (f y)) q v =
        modelCoord (mvfderiv boundingCorners f q v) :=
      DFunLike.congr_fun (modelCoord.hasFDerivAt.hasMFDerivAt.comp q
        (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
    rw [hfun]
    refine h1.trans (h2.trans ?_)
    rw [h3]
  have hright : ∀ w : BoundingModel, collarValue W β p (collarFrameMap W τ q w) =
      twistLift W g q (modelCoord w) := fun w =>
    (collarValue_eq_twistLift W hβ p _).trans (congrArg (fun a => twistLift W g q (modelCoord a))
      (ringInverse_apply (isUnit_of_bijective (bijective_collarFrameMap W τ (mem_range_self p))) w))
  have hcov : addBilinear cov (twistField W τ g Complex.reCLM δ) s q v =
      collarFrameMap W τ q (mvfderiv boundingCorners f q v +
        partEnd Complex.reCLM (twistForm W g q v) (f q)) := by
    rw [addBilinear_apply, twistField_apply, hcut, cov_eq_frame W hτ hpar (by linarith) (hs q),
      one_smul]
    exact (map_add (collarFrameMap W τ q) _ _).symm
  have hB : twistField W τ g Complex.imCLM δ q v (s q) =
      collarFrameMap W τ q (partEnd Complex.imCLM (twistForm W g q v) (f q)) := by
    rw [twistField_apply, hcut, one_smul]
  have hI : ∀ c : Fin 4 → ℂ, Complex.I • twistLift W g q c = twistLift W g q (Complex.I • c) := by
    intro c
    have h : Commute (mulI 4) (twistLift W g q) := by
      rw [hq, twistLift, collarLift_collar]
      exact commute_extendEnd (hgc p.2)
    simpa only [mul_apply_eq_comp, mulI_apply] using DFunLike.congr_fun h.eq c
  have hθ : twistLift W g q (twistForm W g q v (modelCoord (f q))) =
      mvfderiv boundingCorners (twistLift W g) q v (modelCoord (f q)) :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel_left _
      (show ComplexEnd 4 from mvfderiv boundingCorners (twistLift W g) q v)
      (isUnit_twistLift W hgu p)) (modelCoord (f q))
  refine hleft.trans (Eq.symm ?_)
  refine (congrArg₂ (fun a b : Fin 4 → ℂ => a + Complex.I • b)
    ((congrArg (collarValue W β p) hcov).trans (hright _))
    ((congrArg (collarValue W β p) hB).trans (hright _))).trans ?_
  rw [hI, ← map_add, map_add modelCoord, add_assoc, ← hθ, ← map_add]
  congr 2
  exact modelCoord_add_modelCoord _

end BordismB

end
