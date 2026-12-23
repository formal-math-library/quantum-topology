import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.DiscEmbedding

/-!
# Embeddings of the ball as framed discs

Every framed embedding of the ball in the framed manifold of an open subset of a framed
submanifold is that of a unique framed disc, and a continuous family of embeddings comes from a
jointly continuous family of discs.

## Main results

* `Canon.FramedDisc.exists_toEmb1_eq`, `Canon.FramedDisc.toEmb1_injective`;
* `Canon.FramedDisc.continuous_uncurry_toFun`, `Canon.FramedDisc.continuous_uncurry_homotopy`.
-/

open Topology Set TopologicalSpace
open scoped ContDiff unitInterval
open FactorizationHomology (Inf Piece Emb1 GLn toInf flatBall ballHomeomorph padCLM)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The matrix of an invertible linear map of `ℝ^n`. -/
def unitMatrix (u : GLn n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' ((u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

theorem unitMatrix_mulVec (u : GLn n) (v : Fin n → ℝ) :
    (unitMatrix u).mulVec v = (u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v := by
  simp [unitMatrix]

theorem unitMatrix_one : unitMatrix (1 : GLn n) = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
  simp [unitMatrix_mulVec]

theorem det_unitMatrix_ne_zero (u : GLn n) : (unitMatrix u).det ≠ 0 := by
  refine IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 ?_)
  refine Matrix.mulVec_injective_iff_isUnit.1 fun v w h ↦ ?_
  simp only [unitMatrix_mulVec] at h
  have := congrArg ((u⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) h
  simpa [← mul_apply_eq_comp] using this

theorem matrixUnit_unitMatrix (u : GLn n) :
    matrixUnit (unitMatrix u) (det_unitMatrix_ne_zero u) = u :=
  Units.ext (ContinuousLinearMap.ext fun v ↦ by rw [matrixUnit_apply, unitMatrix_mulVec])

theorem unitMatrix_matrixUnit (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det ≠ 0) :
    unitMatrix (matrixUnit A h) = A :=
  Matrix.ext_iff_mulVec.2 fun v ↦ by rw [unitMatrix_mulVec, matrixUnit_apply]

theorem continuous_unitMatrix : Continuous (unitMatrix : GLn n → _) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [unitMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact (continuous_apply i).comp (Units.continuous_val.clm_apply continuous_const)

end FactorizationHomology

namespace Canon.FramedDisc

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {U : Opens M.carrier}
  (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

theorem toEmb1_injective :
    Function.Injective fun d : FramedDisc M U ↦ d.toEmb1 L hL := fun d d' h ↦ by
  refine FramedDisc.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun ⟨x, t⟩ ↦ ?_)
  · have := DFunLike.congr_fun (congrArg Emb1.map h) (ballHomeomorph n x)
    rw [toEmb1_map_apply, toEmb1_map_apply, Homeomorph.symm_apply_apply] at this
    exact (M.openPieceHomeomorph L hL U).injective this
  · have := congrArg FactorizationHomology.unitMatrix
      (DFunLike.congr_fun (congrArg Emb1.path h) (ballHomeomorph n x, t))
    rw [toEmb1_path_apply, toEmb1_path_apply, FactorizationHomology.unitMatrix_matrixUnit,
      FactorizationHomology.unitMatrix_matrixUnit, Homeomorph.symm_apply_apply] at this
    exact this

/-- Every embedding of the ball in an open piece is that of a framed disc. -/
theorem exists_toEmb1_eq
    (e : Emb1 (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n)
      (Sum.inr (M.openPiece L hL U))) :
    ∃ d : FramedDisc M U, d.toEmb1 L hL = e := by
  let f : C(Disc n, U) :=
    ⟨fun x ↦ (M.openPieceHomeomorph L hL U).symm (e.map (ballHomeomorph n x)),
      (M.openPieceHomeomorph L hL U).symm.continuous.comp
        (e.map.continuous.comp (ballHomeomorph n).continuous)⟩
  let H : C(Disc n × I, Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun q ↦ FactorizationHomology.unitMatrix (e.path (ballHomeomorph n q.1, q.2)),
      FactorizationHomology.continuous_unitMatrix.comp (e.path.continuous.comp
        (((ballHomeomorph n).continuous.comp continuous_fst).prodMk continuous_snd))⟩
  -- the chart of the embedding at the standard parametrisation of the ball
  let eqv := EuclideanSpace.equiv (Fin n) ℝ
  let g : flatBall n → (FactorizationHomology.FramedManifold.ball n).support := fun y ↦
    ballHomeomorph n ⟨eqv.symm y.1, y.2⟩
  obtain ⟨s, f', hf', hg⟩ := e.2.2.2 0 (flatBall n) (fun y ↦ ((0 : Fin 0 → ℝ), y)) g
    (FactorizationHomology.isOpen_flatBall n) (contDiff_const.prodMk contDiff_id).contDiffOn
    fun y ↦ by
      rw [FactorizationHomology.toInf_zero]
      exact (FactorizationHomology.ballHomeomorph_coe _).trans
        (Prod.ext rfl (eqv.apply_symm_apply y.1))
  let N := max r s
  let J : E →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) := (padCLM r N n).comp L
  have hJi : ∀ p, toInf N n (J p) = toInf r n (L p) := fun p ↦
    FactorizationHomology.toInf_padCLM (le_max_left r s) _
  have hJ : Function.Injective J := fun p q h ↦ hL (FactorizationHomology.toInf_injective r n
    ((hJi p).symm.trans ((congrArg (toInf N n) h).trans (hJi q))))
  obtain ⟨R₀, hR₀⟩ := LinearMap.exists_leftInverse_of_injective
    (J : E →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ))
    (LinearMap.ker_eq_bot.2 hJ)
  let R : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] E := R₀.toContinuousLinearMap
  have hkey : ∀ (p : E) (q : (Fin s → ℝ) × (Fin n → ℝ)), toInf r n (L p) = toInf s n q →
      R (padCLM s N n q) = p := fun p q h ↦ by
    have hpq : padCLM s N n q = J p := FactorizationHomology.toInf_injective N n (by
      rw [FactorizationHomology.toInf_padCLM (le_max_right r s), hJi, h])
    rw [hpq]
    exact DFunLike.congr_fun hR₀ p
  have hx : ∀ x : Disc n, eqv x.1 ∈ flatBall n := fun x ↦ by
    show eqv.symm (eqv x.1) ∈ Metric.ball 0 1
    rw [eqv.symm_apply_apply]
    exact x.2
  have hgx : ∀ x : Disc n, g ⟨eqv x.1, hx x⟩ = ballHomeomorph n x := fun x ↦
    congrArg (ballHomeomorph n) (Subtype.ext (eqv.symm_apply_apply x.1))
  have hmap : ∀ x : Disc n, e.map (ballHomeomorph n x) = M.openPieceHomeomorph L hL U (f x) :=
    fun x ↦ ((M.openPieceHomeomorph L hL U).apply_symm_apply _).symm
  have hval : ∀ x : Disc n, ((f x).1 : E) = R (padCLM s N n (f' (eqv x.1))) := fun x ↦ by
    refine (hkey _ _ ?_).symm
    have h := (hg ⟨eqv x.1, hx x⟩).1
    rw [hgx] at h
    exact (congrArg Subtype.val (hmap x)).symm.trans h
  let F : EuclideanSpace ℝ (Fin n) → E := fun z ↦
    discExtend (fun x (_ : PUnit.{1}) ↦ ((f x).1 : E)) (z, PUnit.unit)
  have hF : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      F z = R (padCLM s N n (f' (eqv z))) := fun z hz ↦
    (discExtend_coe _ ⟨z, hz⟩ _).trans (hval ⟨z, hz⟩)
  have hsm : ContDiffOn ℝ ∞ F (Metric.ball 0 1) :=
    ((R.comp (padCLM s N n)).contDiff.comp_contDiffOn (hf'.comp eqv.contDiff.contDiffOn
      fun z hz ↦ hx ⟨z, hz⟩)).congr hF
  have hd : ∀ (x : Disc n) (v : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ F x.1 v = M.frameMap (f x).1 ((H (x, 1)).mulVec v.ofLp) := fun x v ↦ by
    have hf'd : HasFDerivAt f' (fderiv ℝ f' (eqv x.1)) (eqv x.1) :=
      ((hf'.contDiffAt ((FactorizationHomology.isOpen_flatBall n).mem_nhds (hx x))).differentiableAt
        (by simp)).hasFDerivAt
    have hFd : HasFDerivAt F (((R.comp (padCLM s N n)).comp (fderiv ℝ f' (eqv x.1))).comp
        (eqv : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))) x.1 :=
      (((R.comp (padCLM s N n)).hasFDerivAt.comp _ hf'd).comp x.1
        eqv.hasFDerivAt).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds x.2) fun z hz ↦ hF z hz)
    rw [hFd.fderiv]
    refine hkey _ _ ?_
    have h0 : HasFDerivAt (fun y : Fin n → ℝ ↦ ((0 : Fin 0 → ℝ), y))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
        (eqv x.1) := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h := (hg ⟨eqv x.1, hx x⟩).2 (eqv v) (eqv v) ?_
    · rw [hgx] at h
      change ((e.map (ballHomeomorph n x) : Inf n), toInf s n (fderiv ℝ f' (eqv x.1) (eqv v)),
        _) ∈ (M.openPiece L hL U).graph at h
      rw [hmap] at h
      have h' := (M.mem_openPiece_iff L hL U (f x) _ _).1 h
      exact (congrArg (fun w ↦ toInf r n (L (M.frameMap (f x).1 w)))
        (FactorizationHomology.unitMatrix_mulVec _ _)).trans h'.symm
    · rw [h0.fderiv, FactorizationHomology.toInf_zero]
      refine FactorizationHomology.mem_graph_ball_iff.2 ⟨⟨?_, rfl, rfl⟩, ?_⟩
      · exact congrArg Prod.fst (FactorizationHomology.ballHomeomorph_coe _)
      · show ((ballHomeomorph n ⟨eqv.symm (eqv x.1), _⟩ : Inf n)).2 ∈ flatBall n
        rw [FactorizationHomology.ballHomeomorph_coe]
        show eqv.symm (eqv (eqv.symm (eqv x.1))) ∈ Metric.ball 0 1
        simp
  refine ⟨{
    toFun := f
    homotopy := H
    smooth := hsm
    injective := (M.openPieceHomeomorph L hL U).symm.injective.comp
      (e.injective_map.comp (ballHomeomorph n).injective)
    det_ne_zero := fun q ↦ FactorizationHomology.det_unitMatrix_ne_zero _
    homotopy_zero := fun x ↦ by
      show FactorizationHomology.unitMatrix (e.path (ballHomeomorph n x, 0)) = 1
      rw [show e.path (ballHomeomorph n x, 0) = 1 from e.2.2.1 _]
      exact FactorizationHomology.unitMatrix_one
    homotopy_one := fun x a ↦ by
      rw [show fderiv ℝ _ x.1 (EuclideanSpace.single a 1) = _ from
        hd x (EuclideanSpace.single a 1), M.frameMap_apply]
      refine Finset.sum_congr rfl fun b _ ↦ congrArg (· • _) ?_
      simp [Matrix.mulVec, dotProduct] },
    Emb1.ext (ContinuousMap.ext fun p ↦ ?_) (ContinuousMap.ext fun ⟨p, t⟩ ↦ ?_)⟩
  · rw [toEmb1_map_apply]
    exact ((M.openPieceHomeomorph L hL U).apply_symm_apply _).trans
      (congrArg e.map ((ballHomeomorph n).apply_symm_apply p))
  · rw [toEmb1_path_apply]
    refine Eq.trans ?_ (congrArg (fun q ↦ e.path (q, t)) ((ballHomeomorph n).apply_symm_apply p))
    exact FactorizationHomology.matrixUnit_unitMatrix _

variable {L hL} {T : Type*} [TopologicalSpace T] {d : T → FramedDisc M U}

/-- A continuous family of embeddings has jointly continuous discs. -/
theorem continuous_uncurry_toFun (h : Continuous fun t ↦ (d t).toEmb1 L hL) :
    Continuous fun q : T × Disc n ↦ (d q.1).toFun q.2 := by
  refine ((M.openPieceHomeomorph L hL U).symm.continuous.comp
    ((ContinuousMap.continuous_uncurry_of_continuous ⟨_, (Emb1.continuous_map _ _).comp h⟩).comp
      (continuous_fst.prodMk ((ballHomeomorph n).continuous.comp continuous_snd)))).congr fun q ↦ ?_
  show (M.openPieceHomeomorph L hL U).symm (((d q.1).toEmb1 L hL).map (ballHomeomorph n q.2)) = _
  rw [toEmb1_map_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- A continuous family of embeddings has jointly continuous homotopies of framings. -/
theorem continuous_uncurry_homotopy (h : Continuous fun t ↦ (d t).toEmb1 L hL) :
    Continuous fun q : T × (Disc n × I) ↦ (d q.1).homotopy q.2 := by
  have : LocallyCompactSpace (Disc n) :=
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).locallyCompactSpace
  have : LocallyCompactSpace (FactorizationHomology.FramedManifold.ball n).support :=
    (ballHomeomorph n).symm.isClosedEmbedding.locallyCompactSpace
  refine (FactorizationHomology.continuous_unitMatrix.comp
    ((ContinuousMap.continuous_uncurry_of_continuous ⟨_, (Emb1.continuous_path _ _).comp h⟩).comp
      (continuous_fst.prodMk (((ballHomeomorph n).continuous.comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))))).congr
    fun q ↦ ?_
  show FactorizationHomology.unitMatrix
    (((d q.1).toEmb1 L hL).path (ballHomeomorph n q.2.1, q.2.2)) = _
  rw [toEmb1_path_apply, FactorizationHomology.unitMatrix_matrixUnit, Homeomorph.symm_apply_apply]

end Canon.FramedDisc
