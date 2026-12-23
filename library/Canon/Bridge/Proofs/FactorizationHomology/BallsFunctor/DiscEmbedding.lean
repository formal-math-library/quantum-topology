import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Ball
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.OpenPiece
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscLocalInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Framed discs in a framed submanifold as embeddings of the ball

A disc in an open subset of a framed submanifold, smooth, injective and with a homotopy of
framings given by invertible matrices, is a framed embedding of the ball in the framed manifold of
the open subset.

## Main definitions and results

* `FactorizationHomology.matrixUnit`: an invertible matrix as an invertible linear map.
* `Canon.FramedDisc`: a disc with its homotopy of framings, and `Canon.FramedDisc.toEmb1`.
* `Canon.FramedDisc.continuous_toEmb1`: continuity in a parameter.
-/

open Topology Set TopologicalSpace
open scoped ContDiff unitInterval
open FactorizationHomology (Inf Piece Emb1 GLn toInf flatBall ballHomeomorph BallMap scalarPower)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A matrix as a continuous linear map of `ℝ^n`. -/
def matrixCLM : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap

theorem matrixCLM_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixCLM A v = A.mulVec v := by
  simp [matrixCLM, Matrix.toLin'_apply]

/-- An invertible matrix as an invertible linear map. -/
def matrixUnit (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det ≠ 0) : GLn n where
  val := matrixCLM A
  inv := matrixCLM A⁻¹
  val_inv := ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, matrixCLM_apply,
      matrixCLM_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit h),
      Matrix.one_mulVec]
    rfl
  inv_val := ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, matrixCLM_apply,
      matrixCLM_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit h),
      Matrix.one_mulVec]
    rfl

theorem matrixUnit_apply (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det ≠ 0) (v : Fin n → ℝ) :
    ((matrixUnit A h : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = A.mulVec v :=
  matrixCLM_apply A v

theorem matrixUnit_one : matrixUnit (1 : Matrix (Fin n) (Fin n) ℝ) (by simp) = 1 :=
  Units.ext (ContinuousLinearMap.ext fun v ↦ by simp [matrixUnit_apply])

theorem continuous_matrixUnit {X : Type*} [TopologicalSpace X] {A : X → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x, (A x).det ≠ 0) (hA : Continuous A) :
    Continuous fun x ↦ matrixUnit (A x) (h x) := by
  have hc : Continuous (matrixCLM : Matrix (Fin n) (Fin n) ℝ → _) :=
    LinearMap.continuous_of_finiteDimensional _
  refine Units.continuous_iff.2 ⟨hc.comp hA, hc.comp (continuous_iff_continuousAt.2 fun x ↦ ?_)⟩
  refine ((continuousAt_matrix_inv _ ?_).comp hA.continuousAt)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (h x)

end FactorizationHomology

namespace Canon

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A disc in an open subset of a framed submanifold with a homotopy of framings by invertible
matrices, from the standard framing to the one pulled back along the disc. -/
@[ext]
structure FramedDisc (M : FramedSubmanifold n E) (U : Opens M.carrier) where
  /-- The map of points. -/
  toFun : C(Disc n, U)
  /-- The homotopy of framings. -/
  homotopy : C(Disc n × I, Matrix (Fin n) (Fin n) ℝ)
  smooth : ContDiffOn ℝ ∞
    (fun e ↦ discExtend (fun x (_ : PUnit.{1}) ↦ ((toFun x).1 : E)) (e, PUnit.unit))
    (Metric.ball 0 1)
  injective : Function.Injective toFun
  det_ne_zero : ∀ q, (homotopy q).det ≠ 0
  homotopy_zero : ∀ x, homotopy (x, 0) = 1
  homotopy_one : ∀ (x : Disc n) a,
    fderiv ℝ (fun e ↦ discExtend (fun x (_ : PUnit.{1}) ↦ ((toFun x).1 : E)) (e, PUnit.unit)) x.1
        (EuclideanSpace.single a 1) =
      ∑ b, homotopy (x, 1) b a • M.vec (toFun x).1 b

namespace FramedDisc

variable {M : FramedSubmanifold n E} {U : Opens M.carrier} (d : FramedDisc M U)

/-- The disc as a constant family of discs in the manifold. -/
def family : FramedEmbeddingFamily M 1 0 where
  toFun _ x _ := (d.toFun x).1
  homotopy := d.homotopy.comp ⟨fun q ↦ (q.1.1.2, q.2), by fun_prop⟩
  smooth _ := Bordism.isSmoothAlongFibres_iff_forall.2 fun k ↦
    (Bordism.IsContDiffAlongFibres.of_contDiffOn Metric.isOpen_ball
      (d.smooth.of_le (mod_cast le_top))).mono fun _ hq ↦ hq
  injective _ p q h := Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (d.injective (Subtype.ext h))
  det_ne_zero q := d.det_ne_zero _
  homotopy_zero p := d.homotopy_zero _
  homotopy_one _ x _ a := d.homotopy_one x a

/-- A framed disc is an open map. -/
theorem isOpenEmbedding : IsOpenEmbedding d.toFun := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap d.toFun.continuous d.injective
    (IsOpenMap.of_nhds_le fun x V hV ↦ ?_)
  let s : TopologicalSimplex 0 := Classical.arbitrary _
  obtain ⟨W, ψ, hW, hxW, hψ, hinv⟩ := d.family.exists_localInverse 0 x s
  obtain ⟨h₀, hψx⟩ := hinv (d.toFun x).1 hxW
  have hx : (⟨ψ ((d.toFun x).1 : E), h₀⟩ : Disc n) = x := d.injective (Subtype.ext hψx)
  have hcW : ContinuousOn ψ W := fun e he ↦
    (hψ.1 (e, PUnit.unit) ⟨he, mem_univ _⟩).continuousAt.continuousWithinAt
  have hT : {p : U | (p.1 : E) ∈ W} ∈ 𝓝 (d.toFun x) :=
    (hW.preimage (continuous_subtype_val.comp continuous_subtype_val)).mem_nhds hxW
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.1 (Filter.mem_map.1 hV)
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  have hc : ContinuousAt (fun p : U ↦ ψ (p.1 : E)) (d.toFun x) :=
    ContinuousAt.comp (g := ψ) (hcW.continuousAt (hW.mem_nhds hxW))
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hψO : {p : U | ψ (p.1 : E) ∈ O'} ∈ 𝓝 (d.toFun x) := by
    refine hc.preimage_mem_nhds (hO'.mem_nhds ?_)
    show (⟨ψ ((d.toFun x).1 : E), h₀⟩ : Disc n).1 ∈ O'
    rw [hx]
    exact hxO
  refine Filter.mem_of_superset (Filter.inter_mem hT hψO) ?_
  rintro p ⟨hp, hpO⟩
  obtain ⟨h, he⟩ := hinv p.1 hp
  have h' : d.toFun ⟨ψ (p.1 : E), h⟩ = p := Subtype.ext he
  exact h' ▸ hOV hpO

variable (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- The map of the points of the ball. -/
def pointMap : C((FactorizationHomology.FramedManifold.ball n).support,
    (M.openPiece L hL U).support) :=
  ⟨fun p ↦ M.openPieceHomeomorph L hL U (d.toFun ((ballHomeomorph n).symm p)),
    (M.openPieceHomeomorph L hL U).continuous.comp
      (d.toFun.continuous.comp (ballHomeomorph n).symm.continuous)⟩

/-- The paths of invertible maps. -/
def pathMap : C((FactorizationHomology.FramedManifold.ball n).support × I, GLn n) :=
  ⟨fun p ↦ FactorizationHomology.matrixUnit (d.homotopy ((ballHomeomorph n).symm p.1, p.2))
      (d.det_ne_zero _),
    FactorizationHomology.continuous_matrixUnit _ (d.homotopy.continuous.comp
      (((ballHomeomorph n).symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩

/-- The derivative of a disc in the framing. -/
theorem fderiv_apply (x : Disc n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun e ↦ discExtend (fun x (_ : PUnit.{1}) ↦ ((d.toFun x).1 : E)) (e, PUnit.unit))
        x.1 v =
      M.frameMap (d.toFun x).1 (Matrix.mulVec (d.homotopy (x, 1)) v.ofLp) := by
  rw [M.frameMap_apply]
  exact d.family.fibreDeriv_apply 0 x (Classical.arbitrary _) v

theorem isEmb1 : FactorizationHomology.IsEmb1
    (Sum.inr (FactorizationHomology.FramedManifold.ball n))
    (Sum.inr (M.openPiece L hL U)) (d.pointMap L hL) (d.pathMap) := by
  let F : EuclideanSpace ℝ (Fin n) → E := fun e ↦
    discExtend (fun x (_ : PUnit.{1}) ↦ ((d.toFun x).1 : E)) (e, PUnit.unit)
  let Ψ : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
  refine FactorizationHomology.isEmb1_ball ((M.openPieceHomeomorph L hL U).isOpenEmbedding.comp
    (d.isOpenEmbedding.comp (ballHomeomorph n).symm.isOpenEmbedding))
    (fun p ↦ ?_) (r := r) (f := fun x ↦ L (F (Ψ x)))
    (L.contDiff.comp_contDiffOn (d.smooth.comp Ψ.contDiff.contDiffOn fun x hx ↦ hx)) fun p ↦ ?_
  · simp only [pathMap, ContinuousMap.coe_mk, d.homotopy_zero]
    exact FactorizationHomology.matrixUnit_one
  · set x := (ballHomeomorph n).symm p with hx
    have hΨ : Ψ p.1.2 = x.1 := (FactorizationHomology.ballHomeomorph_symm_coe p).symm
    have hval : F (Ψ p.1.2) = ((d.toFun x).1 : E) := by
      rw [hΨ]
      exact discExtend_coe _ _ _
    have hpt : (d.pointMap L hL p : Inf n) = toInf r n (L (d.toFun x).1) := rfl
    refine ⟨hpt.trans (congrArg (fun e ↦ toInf r n (L e)) hval.symm), fun v ↦ ?_⟩
    have hd : HasFDerivAt F (fderiv ℝ F x.1) (Ψ p.1.2) := by
      rw [hΨ]
      exact ((d.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds x.2)).differentiableAt
        (by simp)).hasFDerivAt
    have hd' : HasFDerivAt (fun y ↦ L (F (Ψ y))) (L.comp ((fderiv ℝ F x.1).comp Ψ)) p.1.2 :=
      L.hasFDerivAt.comp p.1.2 (hd.comp p.1.2 Ψ.hasFDerivAt)
    rw [hd'.fderiv]
    refine (M.mem_openPiece_iff L hL U (d.toFun x) _ _).2 ?_
    refine congrArg (fun e ↦ toInf r n (L e)) ?_
    refine (d.fderiv_apply x (Ψ v)).trans (congrArg (M.frameMap _) ?_)
    exact (FactorizationHomology.matrixUnit_apply _ (d.det_ne_zero (x, 1)) v).symm

/-- A framed disc as a framed embedding of the ball. -/
def toEmb1 : Emb1 (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n)
    (Sum.inr (M.openPiece L hL U)) :=
  ⟨(d.pointMap L hL, d.pathMap), d.isEmb1 L hL⟩

theorem toEmb1_map_apply (p : (FactorizationHomology.FramedManifold.ball n).support) :
    (d.toEmb1 L hL).map p = M.openPieceHomeomorph L hL U (d.toFun ((ballHomeomorph n).symm p)) :=
  rfl

theorem toEmb1_path_apply (p : (FactorizationHomology.FramedManifold.ball n).support) (t : I) :
    (d.toEmb1 L hL).path (p, t) = FactorizationHomology.matrixUnit
      (d.homotopy ((ballHomeomorph n).symm p, t)) (d.det_ne_zero _) :=
  rfl

theorem range_toEmb1_map : Set.range (d.toEmb1 L hL).map =
    M.openPieceHomeomorph L hL U '' Set.range d.toFun := by
  rw [← Set.range_comp]
  exact (ballHomeomorph n).symm.surjective.range_comp (M.openPieceHomeomorph L hL U ∘ d.toFun)

/-- A family of framed discs is continuous if its maps and homotopies are jointly continuous. -/
theorem continuous_toEmb1 {T : Type*} [TopologicalSpace T] {d : T → FramedDisc M U}
    (hf : Continuous fun q : T × Disc n ↦ (d q.1).toFun q.2)
    (hh : Continuous fun q : T × (Disc n × I) ↦ (d q.1).homotopy q.2) :
    Continuous fun t ↦ (d t).toEmb1 L hL :=
  Emb1.continuous_of_uncurry
    ((M.openPieceHomeomorph L hL U).continuous.comp (hf.comp
      (continuous_fst.prodMk ((ballHomeomorph n).symm.continuous.comp continuous_snd))))
    (FactorizationHomology.continuous_matrixUnit (X := T ×
      ((FactorizationHomology.FramedManifold.ball n).support × I))
      (A := fun q ↦ (d q.1).homotopy ((ballHomeomorph n).symm q.2.1, q.2.2))
      (fun q ↦ (d q.1).det_ne_zero _) (hh.comp (continuous_fst.prodMk
      (((ballHomeomorph n).symm.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))))

/-- A disc after an affine map of the ball. -/
theorem toEmb1_comp_ballAffine (ρ : BallMap n) (d' : FramedDisc M U)
    (hf : ∀ x, d'.toFun x = d.toFun (ρ.apply x))
    (hh : ∀ x (t : I), d'.homotopy (x, t) = ρ.1.2 ^ (t : ℝ) • d.homotopy (ρ.apply x, t)) :
    (d.toEmb1 L hL).comp (Emb1.ballAffine ρ) = d'.toEmb1 L hL := by
  refine Emb1.ext (ContinuousMap.ext fun p ↦ ?_) (ContinuousMap.ext fun ⟨p, t⟩ ↦ ?_)
  · rw [Emb1.comp_map, ContinuousMap.comp_apply, Emb1.ballAffine_map_apply, toEmb1_map_apply,
      toEmb1_map_apply, Homeomorph.symm_apply_apply, hf]
  · refine Units.ext (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [Emb1.comp_path_apply, Emb1.ballAffine_path_apply, toEmb1_path_apply, toEmb1_path_apply,
      Units.val_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      FactorizationHomology.scalarPower_apply, map_smul, FactorizationHomology.matrixUnit_apply,
      FactorizationHomology.matrixUnit_apply, hh, Emb1.ballAffine_map_apply,
      Homeomorph.symm_apply_apply, Matrix.smul_mulVec]

/-- A disc followed by the inclusion in a larger open subset. -/
theorem openPieceIncl_comp_toEmb1 {V : Opens M.carrier} (h : U ≤ V) (d' : FramedDisc M V)
    (hf : ∀ x, (d'.toFun x).1 = (d.toFun x).1) (hh : ∀ q, d'.homotopy q = d.homotopy q) :
    (M.openPieceIncl L hL h).comp (d.toEmb1 L hL) = d'.toEmb1 L hL := by
  refine Emb1.ext (ContinuousMap.ext fun p ↦ ?_) (ContinuousMap.ext fun ⟨p, t⟩ ↦ ?_)
  · refine Subtype.ext (congrArg (fun e ↦ toInf r n (L e)) ?_)
    exact congrArg Subtype.val (hf ((ballHomeomorph n).symm p)).symm
  · rw [Emb1.comp_path_apply, toEmb1_path_apply, toEmb1_path_apply]
    simp only [hh]
    exact one_mul _

end FramedDisc

namespace FramedEmbeddingFamily

variable {M : FramedSubmanifold n E} {k l : ℕ} (j : FramedEmbeddingFamily M k l)

theorem continuous_toFun (i : Fin k) :
    Continuous fun q : Disc n × TopologicalSimplex l ↦ j.toFun i q.1 q.2 := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  have h := (j.smooth i).continuousOn.comp_continuous
    (f := fun q : Disc n × TopologicalSimplex l ↦ (q.1.1, q.2)) (by fun_prop)
    fun q ↦ ⟨q.1.2, mem_univ _⟩
  exact h.congr fun q ↦ discExtend_coe _ q.1 q.2

end FramedEmbeddingFamily

end Canon
