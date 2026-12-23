import Canon.Lemmas.Knot.BridgeArc.Bounds

/-!
# The canonical bridge between two straight ends of strands

After the ends of the strands of a geometric braid have been straightened, a closing arc of a
knot in short-circuit position runs up a vertical segment over a slot of the box, outside the
box, and down a vertical segment over another slot. It is replaced by the canonical bridge of
`Knot.BridgeArc.bridgeCurve` between these two segments. This file defines the bridge as a
subset of space that depends only on the two slots, on the faces of the box that they belong to,
on the depth of the cut and on the level, and shows where it lies.

## Main definitions

* `Braid.ShortCircuitArc.endPoint k top d`: the point at the depth `d` of the vertical segment
  over the slot `k`, below the top or above the bottom of the box.
* `Braid.ShortCircuitArc.endDepth top p`: the depth of a point below the top or above the bottom.
* `Braid.ShortCircuitArc.arch δ c kP topP kQ topQ`: the canonical bridge.

## Main statements

* `Braid.ShortCircuitArc.arch_subset`: the canonical bridge lies over the two end segments,
  between the depths `δ / 2` and `δ`, and over the segment that joins their points of depth
  `δ / 2`, at levels between `0` and `c + 2`.
-/

open Set

namespace Braid

namespace ShortCircuitArc

/-- The point at the depth `d` of the straight end piece at the slot `k`, below the top
(`top = true`) or above the bottom (`top = false`) of the box. -/
def endPoint (k : ℝ) (top : Bool) (d : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[k, 0, if top then 1 - d else d]

/-- The depth of a point below the top (`top = true`) or above the bottom of the box. -/
def endDepth (top : Bool) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := if top then 1 - p 2 else p 2

@[simp] theorem endPoint_apply_zero (k : ℝ) (top : Bool) (d : ℝ) : endPoint k top d 0 = k := rfl

@[simp] theorem endPoint_apply_one (k : ℝ) (top : Bool) (d : ℝ) : endPoint k top d 1 = 0 := rfl

theorem endPoint_apply_two (k : ℝ) (top : Bool) (d : ℝ) :
    endPoint k top d 2 = if top then 1 - d else d := rfl

/-- The canonical bridge from the end piece `(kP, topP)` to the end piece `(kQ, topQ)`, cut at
the depth `δ`, with collars at the depth `δ / 2` and lifted by `c`: the image of the canonical
bridge between the two end pieces, clocked by their depths. -/
noncomputable def arch (δ c kP : ℝ) (topP : Bool) (kQ : ℝ) (topQ : Bool) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Knot.BridgeArc.bridgeCurve (fun ω => endPoint kP topP (-ω)) (endPoint kQ topQ)
    (-δ) (-(δ / 2)) (δ / 2) δ c '' Icc 0 5

/-- The coordinates of a point lifted in the direction of the second coordinate. -/
theorem add_smul_single_apply (q : EuclideanSpace ℝ (Fin 3)) (ℓ : ℝ) :
    (q + ℓ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = q 0 ∧
      (q + ℓ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = q 1 + ℓ ∧
      (q + ℓ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = q 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- **Where the canonical bridge lies**: over the two end pieces between the depths `δ / 2` and
`δ` and over the segment joining their points of depth `δ / 2`, at levels in `[0, c + 2]`. -/
theorem arch_subset {δ c kP kQ : ℝ} {topP topQ : Bool} (hδ : 0 < δ) (hc : 0 < c)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ arch δ c kP topP kQ topQ) :
    (0 ≤ p 1 ∧ p 1 ≤ c + 2) ∧
      ((∃ d ∈ Icc (δ / 2) δ, p 0 = kP ∧ p 2 = endPoint kP topP d 2) ∨
        (∃ d ∈ Icc (δ / 2) δ, p 0 = kQ ∧ p 2 = endPoint kQ topQ d 2) ∨
        ∃ θ ∈ Icc (0 : ℝ) 1, p 0 = (1 - θ) * kP + θ * kQ ∧
          p 2 = (1 - θ) * endPoint kP topP (δ / 2) 2 + θ * endPoint kQ topQ (δ / 2) 2) := by
  obtain ⟨v, -, rfl⟩ := hp
  have hl0 := Knot.BridgeArc.bridgeLift_nonneg hc.le v
  have hl1 := Knot.BridgeArc.bridgeLift_le hc.le v
  rcases le_or_gt v 2 with hv | hv
  · have s0 := Real.smoothTransition.nonneg v
    have s1 := Real.smoothTransition.le_one v
    have e : Knot.BridgeArc.bridgeCurve (fun ω => endPoint kP topP (-ω)) (endPoint kQ topQ)
        (-δ) (-(δ / 2)) (δ / 2) δ c v =
        endPoint kP topP (δ - δ / 2 * Real.smoothTransition v) +
          Knot.BridgeArc.bridgeLift c v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      rw [Knot.BridgeArc.bridgeCurve_of_le _ _ _ _ _ _ _ hv]
      congr 2
      ring
    obtain ⟨e0, e1, e2⟩ := add_smul_single_apply
      (endPoint kP topP (δ - δ / 2 * Real.smoothTransition v)) (Knot.BridgeArc.bridgeLift c v)
    rw [e, e0, e1, e2, endPoint_apply_one, zero_add]
    exact ⟨⟨hl0, by linarith⟩, Or.inl ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl, rfl⟩⟩
  · rcases le_or_gt v 4 with hv4 | hv4
    · have s0 := Real.smoothTransition.nonneg (v - 2)
      have s1 := Real.smoothTransition.le_one (v - 2)
      have e : Knot.BridgeArc.bridgeCurve (fun ω => endPoint kP topP (-ω)) (endPoint kQ topQ)
          (-δ) (-(δ / 2)) (δ / 2) δ c v =
          (endPoint kP topP (δ / 2) + Real.smoothTransition (v - 2) •
            (endPoint kQ topQ (δ / 2) - endPoint kP topP (δ / 2))) +
            Knot.BridgeArc.bridgeLift c v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        rw [Knot.BridgeArc.bridgeCurve_of_mem _ _ _ _ _ _ _ (by linarith) hv4, neg_neg]
      obtain ⟨e0, e1, e2⟩ := add_smul_single_apply
        (endPoint kP topP (δ / 2) + Real.smoothTransition (v - 2) •
          (endPoint kQ topQ (δ / 2) - endPoint kP topP (δ / 2))) (Knot.BridgeArc.bridgeLift c v)
      rw [e, e0, e1, e2]
      refine ⟨?_, Or.inr (Or.inr ⟨Real.smoothTransition (v - 2), ⟨s0, s1⟩, ?_, ?_⟩)⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, endPoint_apply_one,
          smul_eq_mul, sub_self, mul_zero, zero_add]
        exact ⟨hl0, by linarith⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, endPoint_apply_zero,
          smul_eq_mul]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
    · have s0 := Real.smoothTransition.nonneg (v - 4)
      have s1 := Real.smoothTransition.le_one (v - 4)
      have e : Knot.BridgeArc.bridgeCurve (fun ω => endPoint kP topP (-ω)) (endPoint kQ topQ)
          (-δ) (-(δ / 2)) (δ / 2) δ c v =
          endPoint kQ topQ (δ / 2 + (δ - δ / 2) * Real.smoothTransition (v - 4)) +
            Knot.BridgeArc.bridgeLift c v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        rw [Knot.BridgeArc.bridgeCurve_of_ge _ _ _ _ _ _ _ (by linarith)]
      obtain ⟨e0, e1, e2⟩ := add_smul_single_apply
        (endPoint kQ topQ (δ / 2 + (δ - δ / 2) * Real.smoothTransition (v - 4)))
        (Knot.BridgeArc.bridgeLift c v)
      rw [e, e0, e1, e2, endPoint_apply_one, zero_add]
      exact ⟨⟨hl0, by linarith⟩, Or.inr (Or.inl ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl, rfl⟩)⟩

end ShortCircuitArc

end Braid
