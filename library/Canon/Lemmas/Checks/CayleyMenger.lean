/-
The volume of a Euclidean tetrahedron from its edge lengths.
-/
import Canon.Lemmas.SixJ.EuclideanTetrahedron

/-!
# Euclidean, flat and Minkowskian tetrahedra

Six lengths whose first three satisfy the strict triangle inequalities are the edge lengths of a
tetrahedron in Euclidean space, in the plane or in Minkowski space. Which of the three occurs is
decided by the sign of one polynomial in the lengths, the Cayley–Menger determinant, and in the
Euclidean case this determinant is `288` times the square of the volume.

## Main definitions

* `Checks.cayleyMenger`: the Cayley–Menger matrix of six edge lengths.
* `Checks.squaredLength`: the quadratic form `x² + y² + ε z²`.

## Main results

* `Checks.det_cayleyMenger_eq_volume_sq`: the determinant is `288 V²`.
* `Checks.exists_squaredLength_eq`: the lengths are realised in the space of the form whose `ε` is
  the sign of the determinant, in a plane if the determinant is zero.
* `Checks.exists_volume_pos_iff`: there is a Euclidean tetrahedron of positive volume with the
  given lengths exactly when the determinant is positive.
-/

noncomputable section

open Tetrahedron

namespace Checks

/-- The Cayley–Menger matrix of six edge lengths: the squares of the distances of four points,
bordered by ones. -/
def cayleyMenger (l : Fin 6 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 1, 1, 1;
     1, 0, l 2 ^ 2, l 1 ^ 2, l 3 ^ 2;
     1, l 2 ^ 2, 0, l 0 ^ 2, l 4 ^ 2;
     1, l 1 ^ 2, l 0 ^ 2, 0, l 5 ^ 2;
     1, l 3 ^ 2, l 4 ^ 2, l 5 ^ 2, 0]

/-- The Cayley–Menger determinant is eight times the Gram determinant of the edges at a vertex. -/
theorem det_cayleyMenger (l : Fin 6 → ℝ) : (cayleyMenger l).det = SixJ.gramDet l := by
  simp [cayleyMenger, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, SixJ.gramDet,
    SixJ.twiceDotUX, SixJ.twiceDotUY, SixJ.twiceDotXY]
  ring

/-- The quadratic form `x² + y² + ε z²`: Euclidean for `ε = 1`, Minkowskian for `ε = -1`. -/
def squaredLength (ε : SignType) (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + ε * v 2 ^ 2

variable {l : Fin 6 → ℝ}

/-- Six lengths with a proper first face are those of four points in Euclidean, flat or Minkowski
space, according to the sign of the Cayley–Menger determinant. -/
theorem exists_squaredLength_eq (h0 : l 0 < l 1 + l 2) (h1 : l 1 < l 2 + l 0)
    (h2 : l 2 < l 0 + l 1) :
    ∃ p : Fin 4 → Fin 3 → ℝ,
      (∀ e, squaredLength (SignType.sign (cayleyMenger l).det)
        (p (edgeEnds e).1 - p (edgeEnds e).2) = l e ^ 2) ∧
      ((cayleyMenger l).det = 0 → ∀ i, p i 2 = 0) ∧
      ((cayleyMenger l).det ≠ 0 → AffineIndependent ℝ p) := by
  have hl0 : 0 < l 0 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = SixJ.twiceDotUX l / (2 * l 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = SixJ.twiceDotUY l / (2 * l 0) := ⟨_, rfl⟩
  have hc : 0 < l 2 ^ 2 - b ^ 2 := by
    have : l 2 ^ 2 - b ^ 2 = (l 0 + l 1 + l 2) * (l 1 + l 2 - l 0) * (l 2 + l 0 - l 1) *
        (l 0 + l 1 - l 2) / (4 * l 0 ^ 2) := by
      rw [hb, SixJ.twiceDotUX]
      field_simp
      ring
    rw [this]
    have e0 : 0 < l 1 + l 2 - l 0 := by linarith
    have e1 : 0 < l 2 + l 0 - l 1 := by linarith
    have e2 : 0 < l 0 + l 1 - l 2 := by linarith
    have e3 : 0 < l 0 + l 1 + l 2 := by linarith
    positivity
  obtain ⟨c, hc0, hcs⟩ : ∃ c, 0 < c ∧ c ^ 2 = l 2 ^ 2 - b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hc, Real.sq_sqrt hc.le⟩
  obtain ⟨f, hf⟩ : ∃ f, f * c = SixJ.twiceDotXY l / 2 - b * d :=
    ⟨_, div_mul_cancel₀ _ hc0.ne'⟩
  have eb : SixJ.twiceDotUX l = 2 * l 0 * b := by rw [hb]; field_simp
  have ed : SixJ.twiceDotUY l = 2 * l 0 * d := by rw [hd]; field_simp
  obtain ⟨D, hD⟩ : ∃ D, D = (cayleyMenger l).det := ⟨_, rfl⟩
  obtain ⟨z, hz, hz0⟩ : ∃ z, (SignType.sign D : ℝ) * z ^ 2 = l 4 ^ 2 - d ^ 2 - f ^ 2 ∧
      (z = 0 ↔ D = 0) := by
    refine ⟨√(|D| / (8 * l 0 ^ 2 * c ^ 2)), ?_, ?_⟩
    · rw [Real.sq_sqrt (by positivity), ← mul_div_assoc, sign_mul_abs, div_eq_iff (by positivity),
        hD, det_cayleyMenger, SixJ.gramDet, eb, ed]
      linear_combination (8 * l 0 ^ 2 * (f * c + SixJ.twiceDotXY l / 2 - b * d)) * hf +
        (-8 * l 0 ^ 2 * (l 4 ^ 2 - d ^ 2)) * hcs
    · rw [Real.sqrt_eq_zero (by positivity), div_eq_zero_iff, abs_eq_zero]
      simp [hl0.ne', hc0.ne']
  rw [← hD]
  refine ⟨![![b, c, 0], 0, ![l 0, 0, 0], ![d, f, z]], fun e => ?_, fun h => ?_, fun h => ?_⟩
  · rw [SixJ.twiceDotUX] at eb
    rw [SixJ.twiceDotUY] at ed
    rw [SixJ.twiceDotXY] at hf
    fin_cases e <;> simp [edgeEnds, squaredLength]
    · linear_combination hcs + eb
    · linear_combination hcs
    · linear_combination hcs + hz - 2 * hf
    · linear_combination hz
    · linear_combination hz + ed
  · rw [hz0.2 h]
    intro i
    fin_cases i <;> rfl
  · have hz1 : z ≠ 0 := fun h' => h (hz0.1 h')
    refine (affineIndependent_iff_of_fintype ℝ _).2 fun w hw hv => ?_
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    simp only [Fin.sum_univ_four] at hw hv
    have v0 := congrFun hv 0
    have v1 := congrFun hv 1
    have v2 := congrFun hv 2
    simp [hz1] at v0 v1 v2
    have w0 : w 0 = 0 := by simpa [v2, hc0.ne'] using v1
    have w2 : w 2 = 0 := by simpa [v2, w0, hl0.ne'] using v0
    have w1 : w 1 = 0 := by simpa [v2, w0, w2] using hw
    intro i
    fin_cases i <;> assumption

/-- **The Cayley–Menger formula**: the determinant is `288` times the square of the volume. -/
theorem det_cayleyMenger_eq_volume_sq (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (cayleyMenger fun e => dist (p (edgeEnds e).1) (p (edgeEnds e).2)).det =
      288 * euclideanVolume p ^ 2 := by
  set l : Fin 6 → ℝ := fun e => dist (p (edgeEnds e).1) (p (edgeEnds e).2)
  have h := SixJ.euclideanVolume_eq (p := p) (l := l) fun _ => rfl
  rw [det_cayleyMenger, h, SixJ.gramRoot, div_pow, Real.sq_sqrt]
  · ring
  · obtain ⟨e0, e2, e4, eux, euy, exy⟩ := SixJ.edge_products (p := p) (l := l) fun _ => rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three] at eux euy exy
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at e0 e2 e4
    have : SixJ.gramDet l / 8 = (Matrix.of ![(p 2 - p 1).ofLp, (p 0 - p 1).ofLp,
        (p 3 - p 1).ofLp]).det ^ 2 := by
      simp only [SixJ.gramDet, ← eux, ← euy, ← exy, ← e0, ← e2, ← e4]
      simp [Matrix.det_fin_three]
      ring
    rw [this]
    positivity

/-- Six lengths with a proper first face are those of a Euclidean tetrahedron of positive volume
exactly when the Cayley–Menger determinant is positive. -/
theorem exists_volume_pos_iff (hl : ∀ e, 0 ≤ l e) (h0 : l 0 < l 1 + l 2) (h1 : l 1 < l 2 + l 0)
    (h2 : l 2 < l 0 + l 1) :
    (∃ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e) ∧ 0 < euclideanVolume p) ↔
      0 < (cayleyMenger l).det := by
  constructor
  · rintro ⟨p, hp, hv⟩
    rw [show l = fun e => dist (p (edgeEnds e).1) (p (edgeEnds e).2) from
      funext fun e => (hp e).symm, det_cayleyMenger_eq_volume_sq]
    positivity
  · intro h
    obtain ⟨p, hp, -, -⟩ := exists_squaredLength_eq h0 h1 h2
    have hd : ∀ e, dist (WithLp.toLp 2 (p (edgeEnds e).1)) (WithLp.toLp 2 (p (edgeEnds e).2)) =
        l e := fun e => by
      rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (hl e)]
      have := hp e
      rw [sign_pos h, squaredLength] at this
      simp [Real.dist_eq, sq_abs, Fin.sum_univ_three] at this ⊢
      linear_combination this
    refine ⟨fun i => WithLp.toLp 2 (p i), hd, ?_⟩
    have := det_cayleyMenger_eq_volume_sq fun i => WithLp.toLp 2 (p i)
    rw [show (fun e => dist (WithLp.toLp 2 (p (edgeEnds e).1)) (WithLp.toLp 2 (p (edgeEnds e).2))) =
      l from funext hd] at this
    exact lt_of_le_of_ne ENNReal.toReal_nonneg fun h' => by
      rw [this, ← h'] at h
      simp at h

end Checks
