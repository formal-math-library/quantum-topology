/-
Coordinates of six-space across a vector of the threefold.
-/
import Canon.Lemmas.BareCurves.HitSheet
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Manifold.SignedZeros.Graph
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Coordinates across a vector

## Main results

* `BareCurves.acrossL`: coordinates of six-space near a threefold, which split off the plane normal
  to a vector `a` in the normal space.
* `BareCurves.IsTube.det_acrossL_pos`: they keep the orientation.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace Knot
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The quarter turn of a double space. -/
private theorem det_quarterTurn_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < ((-ContinuousLinearMap.snd ℝ E E).prod (.fst ℝ E E)).det := by
  let A : E × E →L[ℝ] E × E := (ContinuousLinearMap.fst ℝ E E - .snd ℝ E E).prod (.snd ℝ E E)
  let A' : E × E →L[ℝ] E × E := (ContinuousLinearMap.fst ℝ E E + .snd ℝ E E).prod (.snd ℝ E E)
  let B : E × E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E ∘L .fst ℝ E E).prod
    (ContinuousLinearMap.id ℝ E ∘L .snd ℝ E E - (-ContinuousLinearMap.id ℝ E) ∘L .fst ℝ E E)
  have hB : B.det = 1 := by
    rw [SignedZeros.det_triangular]
    simp [ContinuousLinearMap.det]
  have h1 : (-ContinuousLinearMap.snd ℝ E E).prod (.fst ℝ E E) = A.comp (B.comp A) := by
    ext x <;> simp [A, B]
  have h2 : A.det * A'.det = 1 := by
    have h3 : A.comp A' = .id ℝ (E × E) := by
      ext x <;> simp [A, A']
    exact (map_mul LinearMap.det _ _).symm.trans ((congrArg ContinuousLinearMap.det h3).trans
      LinearMap.det_id)
  have h3 : (A.comp (B.comp A)).det = A.det * (B.det * A.det) :=
    (map_mul LinearMap.det _ _).trans (congrArg _ (map_mul LinearMap.det _ _))
  rw [h1, h3, hB, one_mul]
  exact mul_self_pos.2 (left_ne_zero_of_mul_eq_one h2)

/-- The coordinates of a vector in the frame `c × a, c, a`. -/
def frameCoord (a c : R3) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[⟪y, cross c a⟫_ℝ, ⟪y, c⟫_ℝ, ⟪y, a⟫_ℝ]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun b x => by ext i; fin_cases i <;> simp [inner_smul_left] }

/-- The determinant of the frame. -/
theorem det_frameCoord (a c : R3) : (frameCoord a c).det = ⟪cross c a, cross c a⟫_ℝ := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three,
    inner_eq_three (cross c a)]
  simp [frameCoord, LinearMap.toMatrix_apply, inner_eq_three, cross]
  ring

/-- Coordinates across and along the vector `a`, with the points of the threefold. -/
def acrossL (a v : R3) : R3 × R3 →L[ℝ] Room :=
  -joined.comp (((frameCoord a (cross a v)).comp (.snd ℝ R3 R3)).prod (.fst ℝ R3 R3))

/-- The coordinates across the vector. -/
theorem acrossL_apply (a v : R3) (x : R3 × R3) : acrossL a v x =
    -(!₂[⟪x.2, cross (cross a v) a⟫_ℝ, ⟪x.2, cross a v⟫_ℝ], stacked (⟪x.2, a⟫_ℝ, x.1)) := rfl

/-- They reverse the orientation. -/
theorem det_acrossL_neg {a v : R3} (h : cross a v ≠ 0) : (halves.comp (acrossL a v)).det < 0 := by
  let G : R3 × R3 →L[ℝ] R3 × R3 := ((frameCoord a (cross a v)).comp (.fst ℝ R3 R3)).prod
    ((-ContinuousLinearMap.id ℝ R3).comp (.snd ℝ R3 R3) - (0 : R3 →L[ℝ] R3).comp (.fst ℝ R3 R3))
  have h1 : halves.comp (acrossL a v) =
      G.comp ((-ContinuousLinearMap.snd ℝ R3 R3).prod (.fst ℝ R3 R3)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    show halves (-joined (frameCoord a (cross a v) x.2, x.1)) = _
    rw [map_neg, halves_joined]
    simp [G]
  have h2 : (-ContinuousLinearMap.id ℝ R3).det = -1 := by
    have h3 : ((-ContinuousLinearMap.id ℝ R3 : R3 →L[ℝ] R3) : R3 →ₗ[ℝ] R3) =
        (-1 : ℝ) • LinearMap.id := by
      ext x
      simp
    rw [ContinuousLinearMap.det, h3, LinearMap.det_smul, finrank_euclideanSpace_fin,
      LinearMap.det_id]
    norm_num
  have h3 : (halves.comp (acrossL a v)).det = G.det * _ :=
    (congrArg ContinuousLinearMap.det h1).trans (map_mul LinearMap.det _ _)
  have h4 : 0 < (frameCoord a (cross a v)).det := by
    have h5 : a ≠ 0 := by
      rintro rfl
      exact h (by ext i; fin_cases i <;> simp [cross])
    have h6 := mul_pos (real_inner_self_pos.2 h) (real_inner_self_pos.2 h5)
    rw [det_frameCoord, inner_cross_cross, inner_cross_left]
    linarith
  rw [h3, SignedZeros.det_triangular, h2]
  exact mul_neg_of_neg_of_pos (by linarith) det_quarterTurn_pos

/-- The coordinates depend smoothly on both vectors. -/
theorem contDiff_acrossL : ContDiff ℝ ∞ fun q : R3 × R3 => acrossL q.1 q.2 := by
  rw [contDiff_clm_apply_iff]
  intro x
  have h1 : ContDiff ℝ ∞ fun q : R3 × R3 => cross q.1 q.2 :=
    contDiff_cross contDiff_fst contDiff_snd
  have h2 := contDiff_cross h1 contDiff_fst
  have h3 : ContDiff ℝ ∞ fun q : R3 × R3 => frameCoord q.1 (cross q.1 q.2) x.2 := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.inner ℝ h2
    · exact contDiff_const.inner ℝ h1
    · exact contDiff_const.inner ℝ contDiff_fst
  exact (joined.contDiff.comp (h3.prodMk contDiff_const)).neg

/-- The coordinates are coordinates. -/
theorem acrossL_injective {a v : R3} (h : cross a v ≠ 0) : Injective (acrossL a v) :=
  Injective.of_comp (f := halves)
    (LinearMap.equivOfDetNeZero _ (det_acrossL_neg h).ne).injective

/-- With the coordinates along the threefold, they keep the orientation. -/
theorem IsTube.det_acrossL_pos {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room} {P : Set U}
    {Θ : Room → R3 × R3} {O : Set Room} (hT : IsTube j N P Θ O) {x : Room} (hx : x ∈ O) {a v : R3}
    (h : cross a v ≠ 0) : 0 < ((acrossL a v).comp (fderiv ℝ Θ x)).det := by
  let e : Room ≃ₗ[ℝ] R3 × R3 := LinearEquiv.ofLinearMap halves joined
    (LinearMap.ext halves_joined) (LinearMap.ext joined_halves)
  have h1 : ((acrossL a v).comp (fderiv ℝ Θ x)).det =
      ((halves.comp (acrossL a v)).comp ((fderiv ℝ Θ x).comp joined)).det :=
    (LinearMap.det_conj ((acrossL a v).comp (fderiv ℝ Θ x)).toLinearMap e).symm
  rw [h1]
  exact (mul_pos_of_neg_of_neg (det_acrossL_neg h) (hT.det_neg x hx)).trans_eq
    (map_mul LinearMap.det _ _).symm

end BareCurves
