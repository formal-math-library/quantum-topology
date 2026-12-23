/-
Framed points used as models in tests: two points with equal and with opposite signs, and
framed points over a point of the real line.
-/
import Canon.Geometry.Manifold.Bordism.Corners.Duality

/-!
# Framed points as test models, and the sign of a path of linear isomorphisms

The objects `+ ⊔ +` and `+ ⊔ -` of the framed bordism category of dimension one: two points,
each with a framing of `ℝ¹`, the standard one at both points or the standard one at the first
point and the opposite one at the second.  They are the test objects for notions that compare
tangential structures point by point.

Framed points over the real line: the framing of a finite set of framed points, read as a
tangential structure for the trivial bundle over `ℝ` whose map to `ℝ` is constant.  Moving the
constant gives a family of structures whose maps to the base change.

## Main definitions

* `Bordism.OrthoFramedPoints.plusPlus`, `Bordism.OrthoFramedPoints.plusMinus`,
  `Bordism.OrthoFramedPoints.minusPlus`: the objects `+ ⊔ +`, `+ ⊔ -` and `- ⊔ +`.
* `Bordism.OrthoFramedPoints.plusMinusSign`: the sign of the framing of `+ ⊔ -` at a point.
* `Bordism.OrthoFramedPoints.framingOver`: the framing of framed points, over a real number.

## Main results

* `LinearEquiv.det_symm_comp_pos`: along a path of linear isomorphisms onto a finite-dimensional
  space the determinant of `(F 0)⁻¹ ∘ F 1` is positive.
* `Bordism.OrthoFramedPoints.framing_fiberEquiv_one`: the framing of framed points in dimension
  one, in coordinates.
* `Bordism.OrthoFramedPoints.continuous_framing_fiberEquiv`: the framing is continuous as a map
  from the total space of the inflated tangent bundle to `ℝ^ℓ`.
-/

namespace LinearEquiv

/-- Along a path `F` of linear isomorphisms onto a finite-dimensional space, continuous on every
vector, the determinant of `(F 0)⁻¹ ∘ F 1` is positive. -/
theorem det_symm_comp_pos {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    [FiniteDimensional ℝ W] (F : unitInterval → V ≃ₗ[ℝ] W)
    (hF : ∀ v, Continuous fun t => F t v) :
    0 < LinearMap.det ((F 0).symm.toLinearMap ∘ₗ (F 1).toLinearMap) := by
  classical
  let b := Module.finBasis ℝ W
  let G : unitInterval → W →ₗ[ℝ] W := fun t => (F t).toLinearMap ∘ₗ (F 0).symm.toLinearMap
  have hconj : ∀ t, LinearMap.det ((F 0).symm.toLinearMap ∘ₗ (F t).toLinearMap) =
      LinearMap.det (G t) := fun t => by
    rw [← LinearMap.det_conj ((F 0).symm.toLinearMap ∘ₗ (F t).toLinearMap) (F 0)]
    congr 1
    ext w
    simp [G]
  have hd : Continuous fun t => LinearMap.det (G t) := by
    have hM : Continuous fun t => LinearMap.toMatrix b b (G t) := by
      refine continuous_matrix fun i j => ?_
      simp only [LinearMap.toMatrix_apply]
      exact ((b.coord i).continuous_of_finiteDimensional).comp (hF ((F 0).symm (b j)))
    exact hM.matrix_det.congr fun t => LinearMap.det_toMatrix b (G t)
  have hne : ∀ t, LinearMap.det (G t) ≠ 0 := fun t =>
    ((F 0).symm.trans (F t)).isUnit_det'.ne_zero
  have h0 : LinearMap.det (G 0) = 1 := by
    have hG : G 0 = LinearMap.id := by
      ext w
      simp [G]
    rw [hG, LinearMap.det_id]
  rw [hconj 1]
  by_contra hneg
  have hlt : LinearMap.det (G 1) < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hne 1)
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hd
    ⟨hlt.le, by rw [h0]; exact zero_le_one⟩
  exact hne t ht

end LinearEquiv

namespace Bordism

namespace OrthoFramedPoints

open Manifold Bundle Matrix Module
open scoped ContDiff

/-- Two points, each with the standard framing of `ℝ¹`: the object `+ ⊔ +` of `Bord_1`. -/
def plusPlus : OrthoFramedPoints (Fin 1) := ⟨Bool, fun _ => 1⟩

/-- Two points, the point `true` with the standard framing of `ℝ¹` and the point `false` with
the opposite one: the object `+ ⊔ -` of `Bord_1`. -/
def plusMinus : OrthoFramedPoints (Fin 1) :=
  ⟨Bool, fun b => if b then 1 else reflectLastFrame 0⟩

/-- The framing of `+ ⊔ +` at either point is the identification of the trivial summand with
`ℝ¹`. -/
theorem plusPlus_fiberEquiv (x : plusPlus.PointSpace)
    (v : TangentSpace (modelWithCornersEuclideanQuadrant 0) x ×
      EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    (plusPlus.framing.fiberEquiv x v : EuclideanSpace ℝ (Fin 1)) = pointTrivialEquiv 1 v.2 := by
  ext i
  fin_cases i
  show ((↑(1 : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
    (EuclideanSpace.equiv (Fin 1) ℝ (pointTrivialEquiv 1 v.2))) 0 = pointTrivialEquiv 1 v.2 0
  rw [OneMemClass.coe_one, Matrix.one_mulVec]
  rfl

/-- The sign of the framing of `+ ⊔ -` at a point: the entry of its frame, a `1 × 1` matrix. -/
noncomputable def plusMinusSign (y : plusMinus.PointSpace) : ℝ :=
  (plusMinus.frame y : Matrix (Fin 1) (Fin 1) ℝ) 0 0

/-- The sign is `1` at one of the two points. -/
theorem exists_plusMinusSign_eq_one : ∃ y : plusMinus.PointSpace, plusMinusSign y = 1 :=
  ⟨true, by simp [plusMinusSign, plusMinus]⟩

/-- The sign is `-1` at one of the two points. -/
theorem exists_plusMinusSign_eq_neg_one : ∃ y : plusMinus.PointSpace, plusMinusSign y = -1 :=
  ⟨false, by simp [plusMinusSign, plusMinus, reflectLastFrame]⟩

/-- The framing of framed points in dimension one at a point is the identification of the trivial
summand with `ℝ¹` times the entry of the frame of the point, a `1 × 1` matrix. -/
theorem framing_fiberEquiv_one (P : OrthoFramedPoints (Fin 1)) (y : P.PointSpace)
    (w : TangentSpace (modelWithCornersEuclideanQuadrant 0) y ×
      EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    (P.framing.fiberEquiv y w : EuclideanSpace ℝ (Fin 1)) =
      (P.frame y : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • pointTrivialEquiv 1 w.2 := by
  ext i
  fin_cases i
  show ((↑(P.frame y) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
    (EuclideanSpace.equiv (Fin 1) ℝ (pointTrivialEquiv 1 w.2))) 0 =
    (P.frame y : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * pointTrivialEquiv 1 w.2 0
  simp [Matrix.mulVec, dotProduct]

/-- The framing of `+ ⊔ -` at a point is the identification of the trivial summand with `ℝ¹`
times the sign of the point. -/
theorem plusMinus_fiberEquiv (y : plusMinus.PointSpace)
    (w : TangentSpace (modelWithCornersEuclideanQuadrant 0) y ×
      EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    (plusMinus.framing.fiberEquiv y w : EuclideanSpace ℝ (Fin 1)) =
      plusMinusSign y • pointTrivialEquiv 1 w.2 :=
  framing_fiberEquiv_one plusMinus y w

/-- Two points, the point `true` with the opposite framing of `ℝ¹` and the point `false` with
the standard one: the object `- ⊔ +` of `Bord_1`. -/
def minusPlus : OrthoFramedPoints (Fin 1) :=
  ⟨Bool, fun b => if b then reflectLastFrame 0 else 1⟩

/-- The swap of the two points carries the frames of `+ ⊔ -` to the frames of `- ⊔ +`. -/
theorem minusPlus_frame_not (b : Bool) : minusPlus.frame (!b) = plusMinus.frame b := by
  cases b <;> rfl

/-- The sign of a point of `+ ⊔ -` has square `1`. -/
theorem plusMinusSign_mul_self (y : plusMinus.PointSpace) :
    plusMinusSign y * plusMinusSign y = 1 := by
  rcases Bool.eq_false_or_eq_true y with h | h
  · simp [plusMinusSign, plusMinus, h]
  · simp [plusMinusSign, plusMinus, reflectLastFrame, h]

/-- The framing of framed points is continuous as a map from the total space of the inflated
tangent bundle of the points to `ℝ^ℓ`. -/
theorem continuous_framing_fiberEquiv {ℓ : ℕ} (P : OrthoFramedPoints (Fin ℓ)) :
    Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 0) ×
        EuclideanSpace ℝ (Fin (ℓ - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
        ((TangentSpace (modelWithCornersEuclideanQuadrant 0) : P.PointSpace → Type _) ×ᵇ
          Trivial P.PointSpace
            (EuclideanSpace ℝ (Fin (ℓ - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))) =>
      (P.framing.fiberEquiv p.proj p.2 : EuclideanSpace ℝ (Fin ℓ)) :=
  ((Trivial.isInducing_toProd Unit (EuclideanSpace ℝ (Fin ℓ))).continuous.comp
    ((inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin ℓ))
      (Trivial Unit (EuclideanSpace ℝ (Fin ℓ))) P.framing.toFun).continuous.comp
        P.framing.continuous_toFun_total).snd).snd

/-- The framing of framed points as a tangential structure for the trivial bundle `ℝ × ℝ^ℓ` over
the real line: the map to `ℝ` is constant with value `c`, and the isomorphism at each point is
that of the framing. -/
noncomputable def framingOver {ℓ : ℕ} (P : OrthoFramedPoints (Fin ℓ)) (c : ℝ) :
    XStructure ℓ (Trivial ℝ (EuclideanSpace ℝ (Fin ℓ))) (modelWithCornersEuclideanQuadrant 0)
      P.PointSpace where
  toFun := ContinuousMap.const _ c
  fiberEquiv p := P.framing.fiberEquiv p
  continuous_toFun_total :=
    (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin ℓ))
      (Trivial ℝ (EuclideanSpace ℝ (Fin ℓ)))
      (ContinuousMap.const P.PointSpace c)).continuous_iff.2
        ((FiberBundle.continuous_proj _ _).prodMk
          ((Trivial.isInducing_toProd ℝ (EuclideanSpace ℝ (Fin ℓ))).continuous_iff.2
            (continuous_const.prodMk P.continuous_framing_fiberEquiv)))
  continuous_invFun_total := by
    have hP := (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin ℓ))
      (Trivial ℝ (EuclideanSpace ℝ (Fin ℓ))) (ContinuousMap.const P.PointSpace c)).continuous
    have hr : Continuous fun q : TotalSpace (EuclideanSpace ℝ (Fin ℓ))
        (⇑(ContinuousMap.const P.PointSpace c) *ᵖ (Trivial ℝ (EuclideanSpace ℝ (Fin ℓ)))) =>
        (⟨q.proj, q.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin ℓ))
          (⇑P.framing.toFun *ᵖ (Trivial Unit (EuclideanSpace ℝ (Fin ℓ))))) :=
      (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin ℓ))
        (Trivial Unit (EuclideanSpace ℝ (Fin ℓ))) P.framing.toFun).continuous_iff.2
          (hP.fst.prodMk
            ((Trivial.isInducing_toProd Unit (EuclideanSpace ℝ (Fin ℓ))).continuous_iff.2
              (continuous_const.prodMk
                ((Trivial.isInducing_toProd ℝ (EuclideanSpace ℝ (Fin ℓ))).continuous.comp
                  hP.snd).snd)))
    exact P.framing.continuous_invFun_total.comp hr

end OrthoFramedPoints

end Bordism
