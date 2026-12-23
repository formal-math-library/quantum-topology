/-
Dots on coded generators.
-/
import Canon.Bridge.Proofs.LevineZemke.PointOperator
import Canon.Knot.BallSurface.Proofs.Khovanov.CubeCode

/-!
# Dots on codes

The dot at a point sends a generator with `1` on the circle of the point to the one with `x`
there, and the others to zero.  On codes it clears the bits of that circle.

## Main results

* `FarFloer.HaydenSundberg.pointDot_codeChain`.
-/

noncomputable section

open Canon Canon.LinkHomology Function

namespace FarFloer.HaydenSundberg

/-- The terms of the dot at the point numbered `p` on a chain of valid codes. -/
def dotTerms (E n f p : ℕ) : List (Code × ℤ) → Option (List (Code × ℤ))
  | [] => some []
  | t :: ts =>
    if isValidCode E n f t.1 then
      (dotTerms E n f p ts).map
        ((if t.1.2.testBit p then [((t.1.1, clearBits t.1.2 (circleMask E n t.1.1 p)), t.2)]
          else []) ++ ·)
    else none

variable {R : Type*} [CommRing R]

/-- **The dot of a coded chain.** -/
theorem pointDot_codeChain {D : LinkDiagram} {E : ℕ}
    (hE : ReadsEdges D.toUnorientedDiagram E) (p : MarkedPoint D.toUnorientedDiagram) :
    ∀ {L L' : List (Code × ℤ)},
      dotTerms E D.numCrossings D.numFreeCircles (pointIndex p) L = some L' →
        pointDot R D p (codeChain R D.toUnorientedDiagram L) =
          codeChain R D.toUnorientedDiagram L'
  | [], L', h => by
    obtain rfl : [] = L' := Option.some.inj h
    rw [codeChain_eq_zero (L := []) rfl, map_zero]
  | t :: ts, L', h => by
    classical
    rw [dotTerms] at h
    split at h
    swap
    · simp at h
    next hv =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨L₂, h₂, rfl⟩ := h
    obtain ⟨g, hg, hsingle⟩ := exists_codeChain_singleton (R := R) hE hv
    rw [← List.singleton_append, codeChain_append, map_add, hsingle, map_smul,
      pointDot_codeChain hE p h₂, codeChain_append]
    congr 1
    funext g'
    obtain ⟨B', y⟩ := g'
    rw [Pi.smul_apply, pointDot_apply, smul_eq_mul]
    have ho := hg ▸ generatorCode_label g
    have hB := hg ▸ generatorCode_state g
    have hbit : t.1.2.testBit (pointIndex p) =
        decide (g.label (markedCircle p g.state) = .one) := ho.testBit_eq p
    obtain ⟨B, l⟩ := g
    by_cases hone : l (markedCircle p B) = .one
    · let g₁ : KhovanovGenerator D.toUnorientedDiagram :=
        ⟨B, update l (markedCircle p B) .x⟩
      have hcode : generatorCode g₁ =
          (t.1.1, clearBits t.1.2 (circleMask E D.numCrossings t.1.1 (pointIndex p))) := by
        refine Prod.ext ?_ (((generatorCode_label g₁).eq_iff
          (exists_pointIndex_eq D.toUnorientedDiagram) (clearBits_lt ho.lt)).2 fun z => ?_)
        · rw [← hg]
          rfl
        · rw [testBit_clearBits, ho.testBit_eq z, isCircleMask_circleMask hE hB p z]
          change _ = decide (update l (markedCircle p B) .x (D.circleOf B z) = .one)
          by_cases hz : D.circleOf B z = markedCircle p B
          · simp [hz, update_self, show markedCircle p B = D.circleOf B p from rfl]
          · simp [show D.circleOf B p = markedCircle p B from rfl, hz]
      rw [hbit, decide_eq_true hone, if_pos rfl]
      simp only [codeChain, coefficientOf, List.filter_cons, List.filter_nil, ← hcode,
        generatorCode_injective.eq_iff, decide_eq_true_eq]
      by_cases e : g₁ = ⟨B', y⟩
      · rw [if_pos e]
        obtain ⟨rfl, rfl⟩ : B = B' ∧ HEq (update l (markedCircle p B) KhovanovLabel.x) y := by
          simpa [g₁] using e
        simp [update_self, update_idem, hone.symm ▸ update_eq_self (markedCircle p B) l]
      · rw [if_neg e]
        simp only [List.map_nil, List.sum_nil, Int.cast_zero]
        split_ifs with hy
        · rw [Pi.single_apply, if_neg, mul_zero]
          intro e'
          obtain ⟨rfl, e'⟩ := KhovanovGenerator.mk.inj e'
          apply e
          simp only [g₁, ← eq_of_heq e', update_idem]
          rw [← hy, update_eq_self]
        · exact mul_zero _
    · rw [hbit, decide_eq_false hone]
      simp only [Bool.false_eq_true, if_false, codeChain, coefficientOf, List.filter_nil,
        List.map_nil, List.sum_nil, Int.cast_zero]
      split_ifs with hy
      · rw [Pi.single_apply, if_neg, mul_zero]
        intro e'
        obtain ⟨rfl, e'⟩ := KhovanovGenerator.mk.inj e'
        exact hone (by rw [← eq_of_heq e', update_self])
      · exact mul_zero _

end FarFloer.HaydenSundberg

end
