import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramingGraph
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.RectilinearFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The open ball as a framed manifold

The open unit ball of the Euclidean norm, at the origin of `ℝ^∞`, is a framed manifold.  An
embedding of it into a piece is given by a map of points with a smooth chart on the ball, and its
affine maps into itself are framed embeddings, by the paths of scalar matrices.

## Main definitions and results

* `FactorizationHomology.FramedManifold.ball`, `ballHomeomorph`.
* `FactorizationHomology.isEmb1_ball`: embeddings of the ball in a piece.
* `FactorizationHomology.Emb1.ballAffine`, with `ballAffine_comp`, `ballAffine_id`,
  `continuous_ballAffine`.
-/

open Topology Set
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The points of `ℝ^n` of Euclidean norm less than one. -/
def flatBall (n : ℕ) : Set (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm ⁻¹' Metric.ball 0 1

theorem isOpen_flatBall (n : ℕ) : IsOpen (flatBall n) :=
  Metric.isOpen_ball.preimage (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- The open unit ball of `ℝ^n` as a framed manifold. -/
def FramedManifold.ball (n : ℕ) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict {y | y.2 ∈ flatBall n}
    ((isOpen_flatBall n).preimage continuous_snd)

theorem mem_graph_ball_iff {y u : Inf n} {w : Fin n → ℝ} :
    (y, u, w) ∈ (FramedManifold.ball n).graph ↔
      (y.1 = 0 ∧ u.1 = 0 ∧ w = u.2) ∧ y.2 ∈ flatBall n :=
  Iff.rfl

/-- The points of the ball as those of the framed manifold. -/
def ballHomeomorph (n : ℕ) : Canon.Disc n ≃ₜ (FramedManifold.ball n).support where
  toFun x := ⟨(0, EuclideanSpace.equiv (Fin n) ℝ x.1), 0, 0, ⟨rfl, rfl, (map_zero _).symm⟩,
    show (EuclideanSpace.equiv (Fin n) ℝ).symm _ ∈ Metric.ball 0 1 by
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm y.1.2, by
    obtain ⟨_, _, -, h⟩ := y.2; exact h⟩
  left_inv x := Subtype.ext ((EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x.1)
  right_inv y := Subtype.ext (Prod.ext (by obtain ⟨_, _, h, -⟩ := y.2; exact h.1.symm)
    ((EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply y.1.2))
  continuous_toFun := (continuous_const.prodMk ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp
    continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

theorem ballHomeomorph_coe (x : Canon.Disc n) :
    (ballHomeomorph n x : Inf n) = (0, EuclideanSpace.equiv (Fin n) ℝ x.1) := rfl

theorem ballHomeomorph_symm_coe (y : (FramedManifold.ball n).support) :
    ((ballHomeomorph n).symm y).1 = (EuclideanSpace.equiv (Fin n) ℝ).symm y.1.2 := rfl

/-- A map from the ball with a smooth chart whose differential is the end of the paths is a
framed embedding, if it is an open embedding. -/
theorem isEmb1_ball {Q : Piece n} {j : C((FramedManifold.ball n).support, Q.pts)}
    {γ : C((FramedManifold.ball n).support × I, GLn n)} (ho : IsOpenEmbedding j)
    (h0 : ∀ p, γ (p, 0) = 1) {r : ℕ} {f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)}
    (hf : ContDiffOn ℝ ∞ f (flatBall n))
    (hj : ∀ p : (FramedManifold.ball n).support, Q.incl (j p) = toInf r n (f p.1.2) ∧
      ∀ v : Fin n → ℝ, (Q.incl (j p), toInf r n (fderiv ℝ f p.1.2 v),
        (γ (p, 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) ∈ Q.graph) :
    IsEmb1 (Sum.inr (FramedManifold.ball n)) Q j γ := by
  refine ⟨ho, h0, fun s U g g' hU hg hgg' ↦ ?_⟩
  have hsnd : ∀ y : U, (g y).2 = (g' y).1.2 := fun y ↦ (congrArg Prod.snd (hgg' y)).symm
  have hmem : ∀ y ∈ U, (g y).2 ∈ flatBall n := fun y hy ↦ by
    rw [hsnd ⟨y, hy⟩]
    obtain ⟨_, _, -, h⟩ := (g' ⟨y, hy⟩).2
    exact h
  refine ⟨r, fun y ↦ f (g y).2, hf.comp hg.snd hmem, fun y ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hj (g' y)
  rw [← hsnd y] at h₁ h₂
  refine ⟨h₁, fun v w hw ↦ ?_⟩
  have hw' : w = (fderiv ℝ g y v).2 := (mem_graph_ball_iff.1 hw).1.2.2
  have hd₁ : HasFDerivAt f (fderiv ℝ f (g y).2) (g y).2 :=
    (((hf _ (hmem y y.2)).contDiffAt ((isOpen_flatBall n).mem_nhds (hmem y y.2))).differentiableAt
      (by simp)).hasFDerivAt
  have hd₂ : HasFDerivAt g (fderiv ℝ g y) y.1 :=
    (((hg _ y.2).contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (fun y ↦ f (g y).2) y.1 = _ from (hd₁.comp y.1 hd₂.snd).fderiv, hw']
  exact h₂ _

/-- The invertible map that multiplies by the power `t` of a positive number `c`. -/
def scalarPower (c : ℝ) (hc : 0 < c) (t : ℝ) : GLn n :=
  Units.map (algebraMap ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).toMonoidHom
    (Units.mk0 (c ^ t) (Real.rpow_pos_of_pos hc t).ne')

theorem scalarPower_apply (c : ℝ) (hc : 0 < c) (t : ℝ) (v : Fin n → ℝ) :
    ((scalarPower c hc t : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = c ^ t • v := by
  simp [scalarPower, Algebra.algebraMap_eq_smul_one]

theorem scalarPower_zero (c : ℝ) (hc : 0 < c) : scalarPower (n := n) c hc 0 = 1 :=
  Units.ext (ContinuousLinearMap.ext fun v ↦ by simp [scalarPower_apply])

theorem scalarPower_one (t : ℝ) : scalarPower (n := n) 1 one_pos t = 1 :=
  Units.ext (ContinuousLinearMap.ext fun v ↦ by simp [scalarPower_apply])

theorem scalarPower_mul (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    scalarPower (n := n) c hc t * scalarPower d hd t = scalarPower (c * d) (mul_pos hc hd) t :=
  Units.ext (ContinuousLinearMap.ext fun v ↦ by
    simp [scalarPower_apply, smul_smul, Real.mul_rpow hc.le hd.le, mul_comm])

theorem continuous_scalarPower {X : Type*} [TopologicalSpace X] {c : X → ℝ}
    (hc : ∀ x, 0 < c x) {t : X → ℝ} (hcc : Continuous c) (htc : Continuous t) :
    Continuous fun x ↦ scalarPower (n := n) (c x) (hc x) (t x) := by
  refine (ContinuousMonoidHom.mk (algebraMap ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).toMonoidHom
    (continuous_algebraMap ℝ _)).continuous.units_map.comp ?_
  refine Units.continuous_iff.2 ⟨hcc.rpow htc fun x ↦ Or.inl (hc x).ne', ?_⟩
  exact (hcc.rpow htc fun x ↦ Or.inl (hc x).ne').inv₀
    fun x ↦ (Real.rpow_pos_of_pos (hc x) (t x)).ne'

/-- The admissible centres and radii of affine maps of the ball into itself. -/
abbrev BallMap (n : ℕ) : Type :=
  {p : EuclideanSpace ℝ (Fin n) × ℝ // 0 < p.2 ∧ ‖p.1‖ + p.2 ≤ 1}

namespace BallMap

/-- The affine map of the disc. -/
def apply (ρ : BallMap n) (x : Canon.Disc n) : Canon.Disc n :=
  ⟨ρ.1.1 + ρ.1.2 • x.1, mem_ball_zero_iff.2 (by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ρ.2.1]
    nlinarith [ρ.2.2, ρ.2.1, mem_ball_zero_iff.1 x.2])⟩

theorem apply_coe (ρ : BallMap n) (x : Canon.Disc n) :
    (ρ.apply x).1 = ρ.1.1 + ρ.1.2 • x.1 := rfl

theorem continuous_apply : Continuous fun q : BallMap n × Canon.Disc n ↦ q.1.apply q.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- The map of points. -/
def map (ρ : BallMap n) : C((FramedManifold.ball n).support, (FramedManifold.ball n).support) :=
  ⟨fun p ↦ ballHomeomorph n (ρ.apply ((ballHomeomorph n).symm p)),
    (ballHomeomorph n).continuous.comp (continuous_apply.comp
      (continuous_const.prodMk (ballHomeomorph n).symm.continuous))⟩

/-- The paths of scalar matrices. -/
def path (ρ : BallMap n) : C((FramedManifold.ball n).support × I, GLn n) :=
  ⟨fun p ↦ scalarPower ρ.1.2 ρ.2.1 p.2,
    continuous_scalarPower (fun _ ↦ ρ.2.1) continuous_const
      (continuous_subtype_val.comp continuous_snd)⟩

theorem isOpenEmbedding_apply (ρ : BallMap n) : IsOpenEmbedding ρ.apply := by
  have h : IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin n) ↦ ρ.1.1 + ρ.1.2 • x :=
    ((Homeomorph.smulOfNeZero ρ.1.2 ρ.2.1.ne').trans (Homeomorph.addLeft ρ.1.1)).isOpenEmbedding
  have ho : IsOpenEmbedding fun x : Canon.Disc n ↦ ρ.1.1 + ρ.1.2 • x.1 :=
    h.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  refine IsOpenEmbedding.of_comp _ Metric.isOpen_ball.isOpenEmbedding_subtypeVal ho

theorem isEmb1 (ρ : BallMap n) :
    IsEmb1 (Sum.inr (FramedManifold.ball n)) (Sum.inr (FramedManifold.ball n)) ρ.map ρ.path := by
  refine isEmb1_ball ((ballHomeomorph n).isOpenEmbedding.comp
    (ρ.isOpenEmbedding_apply.comp (ballHomeomorph n).symm.isOpenEmbedding))
    (fun p ↦ scalarPower_zero _ ρ.2.1) (r := 0)
    (f := fun x ↦ (0, EuclideanSpace.equiv (Fin n) ℝ ρ.1.1 + ρ.1.2 • x))
    (contDiffOn_const.prodMk (contDiffOn_const.add (contDiffOn_id.const_smul _))) fun p ↦ ?_
  have hval : Piece.incl (Sum.inr (FramedManifold.ball n) : Piece n) (ρ.map p) =
      toInf 0 n (0, EuclideanSpace.equiv (Fin n) ℝ ρ.1.1 + ρ.1.2 • p.1.2) := by
    rw [toInf_zero]
    change (ballHomeomorph n (ρ.apply _) : Inf n) = _
    rw [ballHomeomorph_coe, apply_coe, ballHomeomorph_symm_coe, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨hval, fun v ↦ ?_⟩
  have hd : HasFDerivAt
      (fun x : Fin n → ℝ ↦ ((0 : Fin 0 → ℝ), EuclideanSpace.equiv (Fin n) ℝ ρ.1.1 + ρ.1.2 • x))
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod (ρ.1.2 • ContinuousLinearMap.id ℝ _)) p.1.2 :=
    (hasFDerivAt_const _ _).prodMk
      (((hasFDerivAt_id (𝕜 := ℝ) p.1.2).fun_const_smul ρ.1.2).const_add _)
  rw [hd.fderiv]
  refine mem_graph_ball_iff.2 ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hval, toInf_zero]
  · rw [toInf_zero]
  · rw [toInf_snd]
    change ((scalarPower ρ.1.2 ρ.2.1 ((1 : I) : ℝ) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = _
    simp [scalarPower_apply]
  · obtain ⟨_, _, -, h⟩ := (ρ.map p).2
    exact h

end BallMap

namespace Emb1

/-- An affine map of the ball into itself as a framed embedding. -/
def ballAffine (ρ : BallMap n) :
    Emb1 (Sum.inr (FramedManifold.ball n) : Piece n) (Sum.inr (FramedManifold.ball n)) :=
  ⟨(ρ.map, ρ.path), ρ.isEmb1⟩

theorem ballAffine_map_apply (ρ : BallMap n) (p : (FramedManifold.ball n).support) :
    (ballAffine ρ).map p = ballHomeomorph n (ρ.apply ((ballHomeomorph n).symm p)) := rfl

theorem ballAffine_path_apply (ρ : BallMap n) (p : (FramedManifold.ball n).support) (t : I) :
    (ballAffine ρ).path (p, t) = scalarPower ρ.1.2 ρ.2.1 t := rfl

theorem ballAffine_id :
    ballAffine (n := n) ⟨(0, 1), one_pos, by simp⟩ = Emb1.id _ :=
  ext (ContinuousMap.ext fun p ↦ by
      refine (congrArg (ballHomeomorph n) (Subtype.ext ?_)).trans
        ((ballHomeomorph n).apply_symm_apply p)
      simp [BallMap.apply_coe])
    (ContinuousMap.ext fun p ↦ scalarPower_one _)

theorem ballAffine_comp (ρ κ τ : BallMap n) (hc : τ.1.1 = κ.1.1 + κ.1.2 • ρ.1.1)
    (hr : τ.1.2 = κ.1.2 * ρ.1.2) : (ballAffine κ).comp (ballAffine ρ) = ballAffine τ := by
  refine ext (ContinuousMap.ext fun p ↦ ?_) (ContinuousMap.ext fun ⟨p, t⟩ ↦ ?_)
  · rw [comp_map, ContinuousMap.comp_apply, ballAffine_map_apply, ballAffine_map_apply,
      ballAffine_map_apply, Homeomorph.symm_apply_apply]
    refine congrArg (ballHomeomorph n) (Subtype.ext ?_)
    simp [BallMap.apply_coe, hc, hr, smul_add, smul_smul, add_assoc]
  · rw [comp_path_apply, ballAffine_path_apply, ballAffine_path_apply, ballAffine_path_apply,
      scalarPower_mul]
    simp only [hr]

/-- A family of embeddings of pieces is continuous if its maps and paths are jointly
continuous. -/
theorem continuous_of_uncurry {P Q : Piece n} {T : Type*} [TopologicalSpace T] {e : T → Emb1 P Q}
    (hm : Continuous fun q : T × P.pts ↦ (e q.1).map q.2)
    (hp : Continuous fun q : T × (P.pts × I) ↦ (e q.1).path q.2) : Continuous e :=
  Continuous.subtype_mk ((ContinuousMap.continuous_of_continuous_uncurry _ hm).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ hp)) _

theorem continuous_ballAffine : Continuous (ballAffine : BallMap n → _) :=
  continuous_of_uncurry
    ((ballHomeomorph n).continuous.comp (BallMap.continuous_apply.comp
      (continuous_fst.prodMk ((ballHomeomorph n).symm.continuous.comp continuous_snd))))
    (continuous_scalarPower (fun q ↦ q.1.2.1)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

end Emb1

end FactorizationHomology
