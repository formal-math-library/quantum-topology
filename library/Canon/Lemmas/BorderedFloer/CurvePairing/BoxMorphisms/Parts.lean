/-
The coefficient matrices of the structure of an arc system.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.EdgeMatrix
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Exchange

/-!
# Coefficient matrices of an arc system

The coefficient matrix between two sides joins the lower ends on the first side to the upper ends
on the second one.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.partEdge`: the arcs between two sides.
* `BorderedFloer.CurvePairing.shortcut`: the structure with the composite of the three short
  coefficients added at `ρ₁₂₃`.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist TorusAlgebra

/-- The composite of the three short coefficients, as a coefficient at `ρ₁₂₃`. -/
def shortcutPart {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) : Matrix G G TorusAlgebra :=
  ofParts 0 0 0 0 0 0 0 (block N.δ 2 3 * (block N.δ 1 2 * block N.δ 0 1))

/-- The structure with that composite added, for one without internal arrows. -/
def shortcut {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) (h₀ : block N.δ 0 0 = 0)
    (h₁ : block N.δ 1 1 = 0) : TypeD G where
  idem := N.idem
  δ := N.δ + shortcutPart N
  idem_mul_δ_mul_idem x y := by
    have h₃ : IsSupported N.idem N.idem (sideIdem 2) (sideIdem 3) (block N.δ 2 3) :=
      isSupported_block isCompatible_δ
    have h₂ : IsSupported N.idem N.idem (sideIdem 1) (sideIdem 2) (block N.δ 1 2) :=
      isSupported_block isCompatible_δ
    have h₁' : IsSupported N.idem N.idem (sideIdem 0) (sideIdem 1) (block N.δ 0 1) :=
      isSupported_block isCompatible_δ
    rw [show sideIdem 2 = 0 by decide, show sideIdem 3 = 1 by decide] at h₃
    rw [show sideIdem 1 = 1 by decide, show sideIdem 2 = 0 by decide] at h₂
    rw [show sideIdem 0 = 0 by decide, show sideIdem 1 = 1 by decide] at h₁'
    have h : IsSupported N.idem N.idem 0 1
        (block N.δ 2 3 * (block N.δ 1 2 * block N.δ 0 1)) := h₃.mul (h₂.mul h₁')
    rw [Matrix.add_apply, mul_add, add_mul, N.idem_mul_δ_mul_idem]
    congr 1
    exact ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts .zero .zero .zero .zero .zero .zero
      .zero h) x y
  δ_mul_δ := by
    obtain ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := block_δ_relations N
    simp only [h₀, h₁, Matrix.mul_zero, Matrix.zero_mul, zero_add] at r₅ r₆ r₇
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23, block_mul_02,
        block_mul_13, block_mul_03, shortcutPart, h₀, h₁, r₅, r₆, r₇]

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The arc from a lower end on one side to an upper end on another. -/
def partEdge (s t : Fin 4) (i : B.Pos) : Edge B.Pos n :=
  if B.idem i = sideIdem s then
    if (B.endpoint.symm (B.endWith i s)).2 = false ∧
        B.endSideAt ((B.endpoint.symm (B.endWith i s)).1, true) = t then
      some ((B.endpoint ((B.endpoint.symm (B.endWith i s)).1, true)).1,
        (B.link (B.endpoint.symm (B.endWith i s)).1).1)
    else none
  else none

/-- The arc at a lower end. -/
theorem partEdge_endpoint (p : B.Arc) :
    B.partEdge (B.endSideAt (p, false)) (B.endSideAt (p, true)) (B.endpoint (p, false)).1 =
      some ((B.endpoint (p, true)).1, (B.link p).1) := by
  have h : B.endpoint.symm (B.endWith (B.endpoint (p, false)).1 (B.endSideAt (p, false))) =
      (p, false) := by rw [endSideAt, B.endWith_side, Equiv.symm_apply_apply]
  have hidem : B.idem (B.endpoint (p, false)).1 = sideIdem (B.endSideAt (p, false)) :=
    (B.sideIdem_side _ _).symm
  simp [partEdge, h, hidem]

/-- An arc between two sides is one of the arcs. -/
theorem exists_of_partEdge_eq_some {s t : Fin 4} {i j : B.Pos}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (h : B.partEdge s t i = some (j, M)) :
    ∃ p, B.endSideAt (p, false) = s ∧ B.endSideAt (p, true) = t ∧
      (B.endpoint (p, false)).1 = i ∧ (B.endpoint (p, true)).1 = j ∧ M = (B.link p).1 := by
  rw [partEdge] at h
  split_ifs at h with hi he
  cases h
  refine ⟨_, ?_, he.2, ?_, rfl, rfl⟩
  · rw [show ((B.endpoint.symm (B.endWith i s)).1, false) = B.endpoint.symm (B.endWith i s) from
      Prod.ext rfl he.1.symm, endSideAt, Equiv.apply_symm_apply, B.side_endWith hi]
  · rw [show ((B.endpoint.symm (B.endWith i s)).1, false) = B.endpoint.symm (B.endWith i s) from
      Prod.ext rfl he.1.symm, Equiv.apply_symm_apply]
    rfl

/-- The coefficient matrices of the structure. -/
theorem block_δ {N : TypeD (B.Pos × Fin n)} (hN : B.IsDefined N) (s t : Fin 4) :
    CurveTwist.block N.δ s t = edgeMatrix (B.partEdge s t) := by
  ext ⟨i, c⟩ ⟨j, c'⟩
  rw [CurveTwist.block, Matrix.map_apply, hN.2, edgeMatrix_apply]
  rcases hE : B.partEdge s t i with - | ⟨j', M⟩
  · rw [Edge.row_none]
    refine Finset.sum_eq_zero fun p _ => if_neg ?_
    rintro ⟨rfl, rfl, -, rfl⟩
    exact absurd ((B.partEdge_endpoint p).symm.trans hE) (by simp)
  · rw [Edge.row_some]
    obtain ⟨p, rfl, rfl, rfl, rfl, rfl⟩ := B.exists_of_partEdge_eq_some hE
    rw [Finset.sum_eq_single p]
    · by_cases hj : j = (B.endpoint (p, true)).1
      · rw [if_pos hj, if_pos ⟨rfl, rfl, hj, rfl⟩]
      · rw [if_neg hj, if_neg fun h => hj h.2.2.1]
    · intro q _ hq
      refine if_neg fun h => hq ?_
      have e : B.endpoint (p, false) = B.endpoint (q, false) :=
        Prod.ext h.1 (B.eq_of_side_eq (by
          show B.endSideAt (p, false) = _
          rw [h.2.1]
          exact congrArg B.side (Prod.ext h.1.symm rfl)))
      exact (congrArg Prod.fst (B.endpoint.injective e)).symm
    · simp

/-- There are no internal arrows. -/
theorem block_δ_self {N : TypeD (B.Pos × Fin n)} (hN : B.IsDefined N) (s : Fin 4) :
    CurveTwist.block N.δ s s = 0 := by
  rw [B.block_δ hN]
  ext x y
  rw [edgeMatrix_apply]
  rcases hE : B.partEdge s s x.1 with - | ⟨j, M⟩
  · simp
  · obtain ⟨p, h₁, h₂, -⟩ := B.exists_of_partEdge_eq_some hE
    exact absurd (B.endSideAt_lt p) (by rw [h₁, h₂]; exact lt_irrefl _)

end ArcSystem

end BorderedFloer.CurvePairing
