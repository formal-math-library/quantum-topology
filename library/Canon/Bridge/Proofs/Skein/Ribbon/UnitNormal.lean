import Canon.Lemmas.RibbonGraph.Tail.Cont
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# One normal for each side of a plane

The third vectors of the positive triples with given first two vectors, up to positive factors and
multiples of the first, have one representative which is orthogonal to the first vector and has
determinant one with the two.  It depends smoothly on the three vectors.

## Main definitions and results

* `RibbonGraphB.unitNormal`: the representative.
* `RibbonGraphB.exists_combination_unitNormal`: a vector is a combination of its representative
  and the first vector.
* `RibbonGraphB.contDiffAt_unitNormal`: it is smooth.
-/

open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The part of `w` orthogonal to `d`, multiplied by the square of the length of `d`. -/
def perpPart (d w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cross3 (cross3 d w) d

/-- The vector congruent to a multiple of `w` modulo `d` which is orthogonal to `d` and has
determinant `1` with `d` and `β`. -/
def unitNormal (d β w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (det3 d β (perpPart d w))⁻¹ • perpPart d w

theorem perpPart_combination (d w : ℝ × ℝ × ℝ) (b c : ℝ) :
    perpPart d (b • w + c • d) = b • perpPart d w := by
  simp only [perpPart, cross3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.smul_mk]
  ext <;> ring

theorem perpPart_eq (d w : ℝ × ℝ × ℝ) :
    perpPart d w = (d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2) • w +
      (-(d.1 * w.1 + d.2.1 * w.2.1 + d.2.2 * w.2.2)) • d := by
  ext <;> simp [perpPart, cross3] <;> ring

theorem det3_perpPart (d β w : ℝ × ℝ × ℝ) :
    det3 d β (perpPart d w) = (d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2) * det3 d β w := by
  simp only [perpPart, cross3, det3]
  ring

theorem sq_length_pos {d : ℝ × ℝ × ℝ} (hd : d ≠ 0) :
    0 < d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 := by
  by_contra h
  refine hd ?_
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
    nlinarith [sq_nonneg d.1, sq_nonneg d.2.1, sq_nonneg d.2.2]

/-- Multiples and multiples of the first vector do not change the representative. -/
theorem unitNormal_combination (d β w : ℝ × ℝ × ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    unitNormal d β (b • w + c • d) = unitNormal d β w := by
  rw [unitNormal, unitNormal, perpPart_combination, det3_smul_right, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hb, one_mul]

/-- The representative has determinant one with the two vectors. -/
theorem det3_unitNormal {d β w : ℝ × ℝ × ℝ} (h : 0 < det3 d β w) :
    det3 d β (unitNormal d β w) = 1 := by
  have hd : d ≠ 0 := by rintro rfl; simp [det3_zero_left] at h
  rw [unitNormal, det3_smul_right, inv_mul_cancel₀]
  rw [det3_perpPart]
  exact (mul_pos (sq_length_pos hd) h).ne'

/-- A vector of a positive triple is a combination of its representative, with a positive
coefficient, and the first vector. -/
theorem exists_combination_unitNormal {d β w : ℝ × ℝ × ℝ} (h : 0 < det3 d β w) :
    ∃ b > (0 : ℝ), ∃ c : ℝ, w = b • unitNormal d β w + c • d := by
  have hd : d ≠ 0 := by rintro rfl; simp [det3_zero_left] at h
  have hA := sq_length_pos hd
  have hD : 0 < det3 d β (perpPart d w) := det3_perpPart d β w ▸ mul_pos hA h
  refine ⟨det3 d β (perpPart d w) / (d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2), div_pos hD hA,
    (d.1 * w.1 + d.2.1 * w.2.1 + d.2.2 * w.2.2) / (d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2), ?_⟩
  rw [unitNormal, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hD.ne', perpPart_eq, smul_add,
    smul_smul, smul_smul, one_div, inv_mul_cancel₀ hA.ne', one_smul, add_assoc, ← add_smul,
    ← div_eq_inv_mul, ← add_div, neg_add_cancel, zero_div, zero_smul, add_zero]

/-- The representative depends smoothly on the three vectors. -/
theorem contDiffAt_unitNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d β w : E → ℝ × ℝ × ℝ} {x : E} (hd : ContDiffAt ℝ ∞ d x) (hβ : ContDiffAt ℝ ∞ β x)
    (hw : ContDiffAt ℝ ∞ w x) (h : det3 (d x) (β x) (w x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => unitNormal (d y) (β y) (w y)) x := by
  let Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun p => perpPart p.1 p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    ContDiff.cross3 (ContDiff.cross3 contDiff_fst contDiff_snd) contDiff_fst
  have hperp : ContDiffAt ℝ ∞ (fun y => perpPart (d y) (w y)) x :=
    hΦ.contDiffAt.comp x (hd.prodMk hw)
  let Ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun p => det3 p.1 p.2.1 p.2.2
  have hΨ : ContDiff ℝ ∞ Ψ := by
    simp only [Ψ, det3]
    fun_prop
  have hD : det3 (d x) (β x) (perpPart (d x) (w x)) ≠ 0 := by
    have hne : d x ≠ 0 := fun h0 => h (by rw [h0, det3_zero_left])
    rw [det3_perpPart]
    exact mul_ne_zero (sq_length_pos hne).ne' h
  exact ((hΨ.contDiffAt.comp x (hd.prodMk (hβ.prodMk hperp))).inv hD).smul hperp

end RibbonGraphB
