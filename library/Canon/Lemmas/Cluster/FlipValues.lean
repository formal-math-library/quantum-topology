/-
The vectors of a tropical seed at the vertices of the new triangles of a flip.
-/
import Canon.Lemmas.Cluster.FlipQuiver

/-!
# The tropical seed after a flip, at the points of the new triangles

After a flip of `T₁ = NSW` and `T₂ = SNE` the vertex at an inner point of the upper new triangle
carries the old vector of the same point of `T₂`; at a point of the side `z = 0` it carries that
and the old vectors of the row of `T₁` below it, and at a point of the new diagonal `y = 0` minus
the old vectors across the quadrilateral. The lower triangle is the same with `T₁`, `T₂`
exchanged.

* `Cluster.FlipSeed.IsFlipOf`: one seed is the flip of another.
* `Cluster.FlipSeed.IsFlipOf.upper`, `upper_side`, `upper_diagonal`, and the same for `lower`.
* `Cluster.FlipSeed.IsFlipOf.eq_of_side`: vertices off the quadrilateral or on its fixed sides.
-/

namespace Cluster

namespace FlipSeed

variable {I L : Type*} {m : ℕ}

/-- The value of a seed at the point with the first two weights `a`, `b` of a labelled triangle,
zero if there is no such point. -/
def pointSeed [Zero L] (S : I → L) (T : TriangleVertex m → I) (a b : ℕ) : L :=
  if h : a + b + (m - a - b) = m ∧ a < m ∧ b < m ∧ m - a - b < m then
    S (T (.of a b (m - a - b) h))
  else 0

/-- The value at a point. -/
theorem pointSeed_eq [Zero L] (S : I → L) (T : TriangleVertex m → I) {a b : ℕ}
    (p : TriangleVertex m) (ha : p.x = a) (hb : p.y = b) : pointSeed S T a b = S (T p) := by
  subst ha hb
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  rw [pointSeed, dif_pos (by omega)]
  congr 2
  ext <;> simp only
  omega

variable [AddCommGroup L]

/-- `S'` is the seed that the flip of the two triangles makes of `S`. -/
structure IsFlipOf (hm : 2 ≤ m) (T₁ T₂ : TriangleVertex m → I) (S S' : I → L) : Prop where
  inside : ∀ p, InQuad (m : ℤ) p →
    S' (quadVertex hm T₁ T₂ p) = after (S ∘ quadVertex hm T₁ T₂) m ((m : ℤ) - 1) p
  outside : ∀ z, (∀ p, InQuad (m : ℤ) p → quadVertex hm T₁ T₂ p ≠ z) → S' z = S z

variable {hm : 2 ≤ m} {T₁ T₂ : TriangleVertex m → I} {S S' : I → L}

/-- The point of the quadrilateral at a point of the upper new triangle. -/
theorem inQuad_upper (p : TriangleVertex m) :
    InQuad (m : ℤ) ((m : ℤ) - 2 * p.x, (p.z : ℤ) - p.x) := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  simp only [InQuad]
  omega

/-- The point of the quadrilateral at a point of the lower new triangle. -/
theorem inQuad_lower (p : TriangleVertex m) :
    InQuad (m : ℤ) (2 * (p.x : ℤ) - m, (p.x : ℤ) - p.z) := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  simp only [InQuad]
  omega

/-- A point of `T₁` is a point of the quadrilateral. -/
theorem quadVertex_first (p : TriangleVertex m) :
    quadVertex hm T₁ T₂ ((p.x : ℤ) - p.y - p.z, -(p.z : ℤ)) = T₁ p := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  rw [quadVertex, dif_pos (by simp only [InQuad]; omega), dif_pos (by simp only; omega)]
  congr 1
  ext <;> simp only <;> omega

/-- A point of `T₂` off the diagonal is a point of the quadrilateral. -/
theorem quadVertex_second (p : TriangleVertex m) (hp : 0 < p.z) :
    quadVertex hm T₁ T₂ ((p.y : ℤ) + p.z - p.x, (p.z : ℤ)) = T₂ p := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  rw [quadVertex, dif_pos (by simp only [InQuad]; omega), dif_neg (by simp only; omega)]
  congr 1
  ext <;> simp only <;> omega

/-- A point of the upper new triangle in the quadrilateral. -/
theorem quadVertex_upper (p : TriangleVertex m) :
    quadVertex hm T₁ T₂ ((m : ℤ) - 2 * p.x, (p.z : ℤ) - p.x) = Flip.upper T₁ T₂ p := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  rw [quadVertex, dif_pos (inQuad_upper p), Flip.upper]
  by_cases h : p.z ≤ p.x
  · rw [dif_pos h, dif_pos (by simp only; omega)]
    congr 1
    ext <;> simp only <;> omega
  · rw [dif_neg h, dif_neg (by simp only; omega)]
    congr 1
    ext <;> simp only <;> omega

/-- A point of the lower new triangle in the quadrilateral. -/
theorem quadVertex_lower (p : TriangleVertex m) :
    quadVertex hm T₁ T₂ (2 * (p.x : ℤ) - m, (p.x : ℤ) - p.z) = Flip.lower T₁ T₂ p := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  rw [quadVertex, dif_pos (inQuad_lower p), Flip.lower]
  by_cases h : p.x ≤ p.z
  · rw [dif_pos h, dif_pos (by simp only; omega)]
    congr 1
    ext <;> simp only <;> omega
  · rw [dif_neg h, dif_neg (by simp only; omega)]
    congr 1
    ext <;> simp only <;> omega

namespace IsFlipOf

variable (h : IsFlipOf hm T₁ T₂ S S')
include h

/-- An inner point of the upper triangle carries the old vector of `T₂` at that point. -/
theorem upper (p : TriangleVertex m) (hy : 0 < p.y) (hz : 0 < p.z) :
    S' (Flip.upper T₁ T₂ p) = pointSeed S T₂ p.x p.y := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  have key : after (S ∘ quadVertex hm T₁ T₂) m ((m : ℤ) - 1)
      ((m : ℤ) - 2 * p.x, (p.z : ℤ) - p.x) = S (T₂ p) := by
    rw [after, afterData]
    rcases Nat.eq_zero_or_pos p.x with hx | hx
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [value, segment, one_smul, Finset.sum_range_one, Function.comp_apply]
      congr 1
      rw [← quadVertex_second (hm := hm) (T₁ := T₁) (T₂ := T₂) p hz]
      congr 1
      ext <;> simp only <;> omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      simp only [value, segment, one_smul, Finset.sum_range_one, Function.comp_apply]
      congr 1
      rw [← quadVertex_second (hm := hm) (T₁ := T₁) (T₂ := T₂) p hz]
      congr 1
      ext <;> simp only <;> omega
  rw [← quadVertex_upper (hm := hm), h.inside _ (inQuad_upper p), key, pointSeed_eq S T₂ p rfl rfl]

/-- An inner point of the lower triangle carries the old vector of `T₁` at that point. -/
theorem lower (p : TriangleVertex m) (hy : 0 < p.y) (hz : 0 < p.z) :
    S' (Flip.lower T₁ T₂ p) = pointSeed S T₁ p.x p.y := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
  have key : after (S ∘ quadVertex hm T₁ T₂) m ((m : ℤ) - 1)
      (2 * (p.x : ℤ) - m, (p.x : ℤ) - p.z) = S (T₁ p) := by
    rw [after, afterData]
    rcases Nat.eq_zero_or_pos p.x with hx | hx
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [value, segment, one_smul, Finset.sum_range_one, Function.comp_apply]
      congr 1
      rw [← quadVertex_first (hm := hm) (T₁ := T₁) (T₂ := T₂) p]
      congr 1
      ext <;> simp only <;> omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [value, segment, one_smul, Finset.sum_range_one, Function.comp_apply]
      congr 1
      rw [← quadVertex_first (hm := hm) (T₁ := T₁) (T₂ := T₂) p]
      congr 1
      ext <;> simp only <;> omega
  rw [← quadVertex_lower (hm := hm), h.inside _ (inQuad_lower p), key, pointSeed_eq S T₁ p rfl rfl]

/-- A point of the side `z = 0` of the upper triangle carries the sum of the row of `T₁` up to
the diagonal. -/
theorem upper_side (p : TriangleVertex m) (hz : p.z = 0) :
    S' (Flip.upper T₁ T₂ p) = ∑ j ∈ Finset.range (p.x + 1), pointSeed S T₁ p.y j := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt
  rw [← quadVertex_upper (hm := hm), h.inside _ (inQuad_upper p), after,
    afterData, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [value, segment, one_smul, Function.comp_apply]
  refine Finset.sum_congr (by congr 1; omega) fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [pointSeed_eq S T₁ (.of p.y j (p.x - j) (by omega)) rfl rfl,
    ← quadVertex_first (hm := hm) (T₁ := T₁) (T₂ := T₂)]
  congr 2
  ext <;> simp only <;> omega

/-- A point of the side `z = 0` of the lower triangle carries the sum of the row of `T₂` up to
the diagonal. -/
theorem lower_side (hd : ∀ q r : TriangleVertex m, q.z = 0 → r.z = 0 → r.x = q.y → T₁ q = T₂ r)
    (p : TriangleVertex m) (hz : p.z = 0) :
    S' (Flip.lower T₁ T₂ p) = ∑ j ∈ Finset.range (p.x + 1), pointSeed S T₂ p.y j := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt
  rw [← quadVertex_lower (hm := hm), h.inside _ (inQuad_lower p), after,
    afterData, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [value, segment, one_smul, Function.comp_apply]
  have hlen : (max ((p.x : ℤ) - p.z) (-((p.x : ℤ) - p.z)) + 1).toNat = p.x + 1 := by omega
  rw [hlen, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [pointSeed_eq S T₂ (.of p.y j (p.x - j) (by omega)) rfl rfl]
  congr 1
  by_cases hj' : j < p.x
  · rw [← quadVertex_second (hm := hm) (T₁ := T₁) (T₂ := T₂) (.of p.y j (p.x - j) (by omega))
      (by simp only; omega)]
    congr 1
    ext <;> simp only <;> omega
  · rw [← hd (.of p.x p.y 0 (by omega)) (.of p.y j (p.x - j) (by omega)) rfl
      (by simp only; omega) rfl, ← quadVertex_first (hm := hm) (T₁ := T₁) (T₂ := T₂)]
    congr 1
    ext <;> simp only <;> omega

/-- A point of the new diagonal, seen in the upper triangle. -/
theorem upper_diagonal (p : TriangleVertex m) (hy : p.y = 0) :
    S' (Flip.upper T₁ T₂ p) = -((∑ j ∈ Finset.range p.x, pointSeed S T₁ p.z (j + 1)) +
      ∑ j ∈ Finset.range (p.z - 1), pointSeed S T₂ p.x (p.z - 1 - j)) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  rw [← quadVertex_upper (hm := hm), h.inside _ (inQuad_upper p), after,
    afterData, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [value, segment, neg_one_smul, Function.comp_apply]
  rw [show ((m : ℤ) - 1).toNat = p.x + (p.z - 1) by omega, Finset.sum_range_add]
  congr 2
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq S T₁ (.of p.z (j + 1) (p.x - (j + 1)) (by omega)) rfl rfl,
      ← quadVertex_first (hm := hm) (T₁ := T₁) (T₂ := T₂)]
    congr 2
    ext <;> simp only <;> omega
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq S T₂ (.of p.x (p.z - 1 - j) (j + 1) (by omega)) rfl rfl,
      ← quadVertex_second (hm := hm) (T₁ := T₁) (T₂ := T₂)
        (.of p.x (p.z - 1 - j) (j + 1) (by omega)) (Nat.succ_pos j)]
    congr 2
    ext <;> simp only <;> omega

/-- A point of the new diagonal, seen in the lower triangle. -/
theorem lower_diagonal (p : TriangleVertex m) (hy : p.y = 0) :
    S' (Flip.lower T₁ T₂ p) = -((∑ j ∈ Finset.range p.z, pointSeed S T₁ p.x (j + 1)) +
      ∑ j ∈ Finset.range (p.x - 1), pointSeed S T₂ p.z (p.x - 1 - j)) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  rw [← quadVertex_lower (hm := hm), h.inside _ (inQuad_lower p), after,
    afterData, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [value, segment, neg_one_smul, Function.comp_apply]
  rw [show ((m : ℤ) - 1).toNat = p.z + (p.x - 1) by omega, Finset.sum_range_add]
  congr 2
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq S T₁ (.of p.x (j + 1) (p.z - (j + 1)) (by omega)) rfl rfl,
      ← quadVertex_first (hm := hm) (T₁ := T₁) (T₂ := T₂)]
    congr 2
    ext <;> simp only <;> omega
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq S T₂ (.of p.z (p.x - 1 - j) (j + 1) (by omega)) rfl rfl,
      ← quadVertex_second (hm := hm) (T₁ := T₁) (T₂ := T₂)
        (.of p.z (p.x - 1 - j) (j + 1) (by omega)) (Nat.succ_pos j)]
    congr 2
    ext <;> simp only <;> omega

/-- A vertex that lies in the two old triangles at most on their sides `x = 0` is kept. -/
theorem eq_of_side {z : I} (h₁ : ∀ p, T₁ p = z → p.x = 0) (h₂ : ∀ p, T₂ p = z → p.x = 0) :
    S' z = S z := by
  by_cases hz : ∃ p, InQuad (m : ℤ) p ∧ quadVertex hm T₁ T₂ p = z
  · obtain ⟨⟨σ, x⟩, hp, rfl⟩ := hz
    rw [h.inside _ hp]
    have hfix : afterData (m : ℤ) ((m : ℤ) - 1) (σ, x) = (1, x, 1) := by
      have hσ : (σ = -(m : ℤ) ∧ x ≤ 0) ∨ (σ = (m : ℤ) ∧ 0 < x) := by
        simp only [quadVertex, dif_pos hp] at h₁ h₂
        simp only [InQuad] at hp
        by_cases hx : x ≤ 0
        · simp only [dif_pos hx] at h₁
          have := h₁ _ rfl
          dsimp only at this
          omega
        · simp only [dif_neg hx] at h₂
          have := h₂ _ rfl
          dsimp only at this
          omega
      simp only [InQuad] at hp
      rw [afterData, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    simp [after, hfix, value, segment]
  · exact h.outside z fun p hp hpz => hz ⟨p, hp, hpz⟩

end IsFlipOf

end FlipSeed

end Cluster
