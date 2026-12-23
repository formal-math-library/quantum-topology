/-
Moving a plane diagram by a rotation, a stretch of the two coordinates and a translation.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.StraightenCrossing

/-!
# Moving a plane diagram by an affine map

An affine map of the plane of positive determinant carries a plane diagram to a plane isotopic
diagram with the same parameters: every marking of a code by the first diagram is a marking by
the second.  The maps used here are composed of a rotation, a stretch of the two coordinates by
positive factors and a translation.

## Main definitions

* `Diagram.affineMove`, `Diagram.affineMoveDiffeo`: the affine map.
* `Diagram.PlaneDiagram.moveAffine`: the image of a diagram.

## Main results

* `Diagram.PlaneDiagram.planeIsotopic_moveAffine`: the image is plane isotopic to the diagram.
* `Diagram.PD.IsMarking.moveAffine`: markings are kept.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Diagram

/-- The affine map of the plane that rotates by `θ`, then multiplies the first coordinate by
`exp A` and the second by `exp B`, and then adds `c`. -/
def affineMove (A B θ : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[exp A * (cos θ * x 0 - sin θ * x 1) + c 0, exp B * (sin θ * x 0 + cos θ * x 1) + c 1]

/-- The first coordinate of a moved point. -/
theorem affineMove_apply_zero (A B θ : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    affineMove A B θ c x 0 = exp A * (cos θ * x 0 - sin θ * x 1) + c 0 := rfl

/-- The second coordinate of a moved point. -/
theorem affineMove_apply_one (A B θ : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    affineMove A B θ c x 1 = exp B * (sin θ * x 0 + cos θ * x 1) + c 1 := rfl

/-- The affine moves depend smoothly on their parameters and on the point. -/
theorem contDiff_affineMove_smul (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      affineMove (p.1 * A) (p.1 * B) (p.1 * θ) (p.1 • c) p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (contDiff_euclidean.1 contDiff_snd) 0
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (contDiff_euclidean.1 contDiff_snd) 1
  have hm : ∀ r : ℝ, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 * r :=
    fun r => contDiff_fst.mul contDiff_const
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((hm A).exp.mul (((hm θ).cos.mul h0).sub ((hm θ).sin.mul h1))).add (hm (c 0))
  · exact ((hm B).exp.mul (((hm θ).sin.mul h0).add ((hm θ).cos.mul h1))).add (hm (c 1))

/-- Each affine move is smooth. -/
theorem contDiff_affineMove (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (affineMove A B θ c) := by
  have h := (contDiff_affineMove_smul A B θ c).comp
    (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => ((1 : ℝ), x))
  simp only [Function.comp_def, one_mul, one_smul] at h
  exact h

/-- The affine move with all parameters zero is the identity. -/
theorem affineMove_zero (x : EuclideanSpace ℝ (Fin 2)) : affineMove 0 0 0 0 x = x := by
  ext i
  fin_cases i <;> simp [affineMove]

/-- The inverse of an affine move. -/
def affineMoveInv (A B θ : ℝ) (c y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[cos θ * (exp (-A) * (y 0 - c 0)) + sin θ * (exp (-B) * (y 1 - c 1)),
    -sin θ * (exp (-A) * (y 0 - c 0)) + cos θ * (exp (-B) * (y 1 - c 1))]

/-- The affine move with rotation angle `θ`, factors `exp A`, `exp B` and translation vector `c`,
as a diffeomorphism of the plane. -/
def affineMoveDiffeo (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      EuclideanSpace ℝ (Fin 2) where
  toFun := affineMove A B θ c
  invFun := affineMoveInv A B θ c
  left_inv x := by
    have hA : exp (-A) * exp A = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have hB : exp (-B) * exp B = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have hc := sin_sq_add_cos_sq θ
    ext i
    fin_cases i <;> simp [affineMove, affineMoveInv, ← mul_assoc, hA, hB]
    · linear_combination x 0 * hc
    · linear_combination x 1 * hc
  right_inv y := by
    have hA : exp A * exp (-A) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hB : exp B * exp (-B) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hc := sin_sq_add_cos_sq θ
    ext i
    fin_cases i <;> simp [affineMove, affineMoveInv]
    · linear_combination (exp A * exp (-A) * (y 0 - c 0)) * hc + (y 0 - c 0) * hA
    · linear_combination (exp B * exp (-B) * (y 1 - c 1)) * hc + (y 1 - c 1) * hB
  contMDiff_toFun := (contDiff_affineMove A B θ c).contMDiff
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [affineMoveInv] <;> fun_prop

/-- The diffeomorphism `affineMoveDiffeo` is the affine move. -/
theorem affineMoveDiffeo_apply (A B θ : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    affineMoveDiffeo A B θ c x = affineMove A B θ c x := rfl

/-- An affine move carries differences by its linear part. -/
theorem affineMove_sub (A B θ : ℝ) (c x y : EuclideanSpace ℝ (Fin 2)) :
    affineMove A B θ c x - affineMove A B θ c y = affineMove A B θ 0 (x - y) := by
  ext i
  fin_cases i <;> simp [affineMove] <;> ring

/-- An affine move commutes with affine combinations. -/
theorem affineMove_lineMap (A B θ : ℝ) (c x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    affineMove A B θ c (AffineMap.lineMap x y r) =
      AffineMap.lineMap (affineMove A B θ c x) (affineMove A B θ c y) r := by
  ext i
  fin_cases i <;> simp [affineMove, AffineMap.lineMap_apply_module] <;> ring

/-- The linear part of an affine move multiplies determinants by a positive number. -/
theorem planeDet_affineMove (A B θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (affineMove A B θ 0 u) (affineMove A B θ 0 v) =
      exp A * exp B * planeDet u v := by
  simp only [planeDet, affineMove_apply_zero, affineMove_apply_one, PiLp.zero_apply, add_zero]
  linear_combination exp A * exp B * (u 0 * v 1 - u 1 * v 0) * sin_sq_add_cos_sq θ

/-- The sign of a determinant is kept by the linear part of an affine move. -/
theorem planeDet_affineMove_pos_iff (A B θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    0 < planeDet (affineMove A B θ 0 u) (affineMove A B θ 0 v) ↔ 0 < planeDet u v := by
  rw [planeDet_affineMove, mul_pos_iff_of_pos_left (mul_pos (exp_pos A) (exp_pos B))]

namespace PlaneDiagram

variable {n : ℕ}

/-- The image of a plane diagram under an affine move, with the same parameters. -/
def moveAffine (D : PlaneDiagram n) (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) : PlaneDiagram n :=
  D.mapDiffeo (affineMoveDiffeo A B θ c)

/-- The points of a moved diagram. -/
theorem moveAffine_apply (D : PlaneDiagram n) (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (t : ℝ) : D.moveAffine A B θ c i t = affineMove A B θ c (D i t) := rfl

/-- The overcrossings of a moved diagram are those of the diagram. -/
theorem moveAffine_isOver (D : PlaneDiagram n) (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (t : ℝ) : (D.moveAffine A B θ c).IsOver i t ↔ D.IsOver i t := Iff.rfl

/-- The velocities of a moved diagram. -/
theorem deriv_moveAffine (D : PlaneDiagram n) (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (t : ℝ) :
    deriv (D.moveAffine A B θ c i) t = affineMove A B θ 0 (deriv (D i) t) := by
  have h := ((D.contDiff i).differentiable (by simp) t).hasDerivAt
  have h0 := (Knot.hasDerivAt_euclidean_iff.1 h) 0
  have h1 := (Knot.hasDerivAt_euclidean_iff.1 h) 1
  refine HasDerivAt.deriv (f := fun u => affineMove A B θ c (D i u))
    (Knot.hasDerivAt_euclidean_iff.2 fun k => ?_)
  fin_cases k
  · have e : affineMove A B θ 0 (deriv (D i) t) 0 =
        exp A * (cos θ * deriv (D i) t 0 - sin θ * deriv (D i) t 1) := by
      simp [affineMove_apply_zero]
    show HasDerivAt (fun u => affineMove A B θ c (D i u) 0)
      (affineMove A B θ 0 (deriv (D i) t) 0) t
    rw [e]
    exact (((h0.const_mul (cos θ)).sub (h1.const_mul (sin θ))).const_mul (exp A)).add_const (c 0)
  · have e : affineMove A B θ 0 (deriv (D i) t) 1 =
        exp B * (sin θ * deriv (D i) t 0 + cos θ * deriv (D i) t 1) := by
      simp [affineMove_apply_one]
    show HasDerivAt (fun u => affineMove A B θ c (D i u) 1)
      (affineMove A B θ 0 (deriv (D i) t) 1) t
    rw [e]
    exact (((h0.const_mul (sin θ)).add (h1.const_mul (cos θ))).const_mul (exp B)).add_const (c 1)

/-- A point of a moved diagram is a crossing exactly if it is the image of a crossing. -/
theorem moveAffine_mem_crossings_iff (D : PlaneDiagram n) (A B θ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    affineMove A B θ c x ∈ (D.moveAffine A B θ c).crossings ↔ x ∈ D.crossings := by
  constructor
  · rintro ⟨i, j, s, t, h1, h2, h3⟩
    exact ⟨i, j, s, t, (affineMoveDiffeo A B θ c).injective h1,
      (affineMoveDiffeo A B θ c).injective h2, h3⟩
  · rintro ⟨i, j, s, t, h1, h2, h3⟩
    exact ⟨i, j, s, t, congrArg (affineMove A B θ c) h1, congrArg (affineMove A B θ c) h2, h3⟩

/-- The crossings of a moved diagram are the images of the crossings. -/
theorem crossings_moveAffine (D : PlaneDiagram n) (A B θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    (D.moveAffine A B θ c).crossings = affineMove A B θ c '' D.crossings := by
  ext x
  constructor
  · rintro ⟨i, j, s, t, h1, h2, h3⟩
    exact ⟨D i s, ⟨i, j, s, t, rfl, (affineMoveDiffeo A B θ c).injective (h2.trans h1.symm), h3⟩,
      h1⟩
  · rintro ⟨y, hy, rfl⟩
    exact (D.moveAffine_mem_crossings_iff A B θ c y).2 hy

/-- A diagram is plane isotopic to its image under an affine move. -/
theorem planeIsotopic_moveAffine (D : PlaneDiagram n) (A B θ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) : D.PlaneIsotopic (D.moveAffine A B θ c) := by
  refine NumberedIsotopic.planeIsotopic
    ⟨fun _ => id, fun _ => isCircleReparam_id, ⟨inferInstance, inferInstance,
      fun σ => affineMoveDiffeo (σ * A) (σ * B) (σ * θ) (σ • c),
      contMDiff_line_prod_of_contDiff (contDiff_affineMove_smul A B θ c), ?_, ?_⟩,
      fun _ _ => Iff.rfl⟩
  · refine Diffeomorph.ext fun x => ?_
    show affineMove (0 * A) (0 * B) (0 * θ) ((0 : ℝ) • c) x = x
    rw [zero_mul, zero_mul, zero_mul, zero_smul, affineMove_zero]
  · funext x
    show affineMove (1 * A) (1 * B) (1 * θ) ((1 : ℝ) • c) (D x.1 x.2) =
      affineMove A B θ c (D x.1 x.2)
    rw [one_mul, one_mul, one_mul, one_smul]

end PlaneDiagram

/-- A marking of a code by a diagram is a marking by the image of the diagram under an affine
move. -/
theorem PD.IsMarking.moveAffine {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (h : P.IsMarking o D comp par) (A B θ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) : P.IsMarking o (D.moveAffine A B θ c) comp par := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, fun d => ⟨congrArg (affineMove A B θ c) (h2 d).1, (h2 d).2⟩, h3, fun d => ?_,
    ?_, fun d hd => ?_, ?_⟩
  · rw [h4 d, PlaneDiagram.deriv_moveAffine, PlaneDiagram.deriv_moveAffine,
      planeDet_affineMove_pos_iff]
  · rw [PlaneDiagram.crossings_moveAffine]
    exact ((affineMoveDiffeo A B θ c).injective.injOn.bijOn_image (s := D.crossings)).comp h5
  · obtain ⟨δ, hδ, h8, h9⟩ := h6 d hd
    exact ⟨δ, hδ, h8, fun ϑ hϑ hm =>
      h9 ϑ hϑ ((D.moveAffine_mem_crossings_iff A B θ c _).1 hm)⟩
  · rw [h7]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact forall_congr' fun t =>
      not_congr (D.moveAffine_mem_crossings_iff A B θ c (D i t)).symm

end Diagram
