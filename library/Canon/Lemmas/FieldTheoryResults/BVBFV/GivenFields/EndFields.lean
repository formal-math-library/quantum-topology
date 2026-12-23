/-
Functionals of the fields at the right end of a segment.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.StateSymmetry
import Canon.Lemmas.FieldTheory.BVBFV.IntervalBoundary
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.Pairing
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualFactor

/-!
# Fields at one end of a segment

A segment has the `A`-representation at its left end, so a field that vanishes there is a field `𝔹`
at the right end.  States vanish on composite fields with two or more letters, as the letters
anticommute, and are determined by their values on copies of one field.

## Main definitions

* `FieldTheoryResults.BVBFV.GivenFields.endValue`: the value of a field at the right end.

## Main results

* `FieldTheoryResults.BVBFV.GivenFields.state_eq_zero_of_isLongWord`
* `FieldTheoryResults.BVBFV.GivenFields.apply_append_of_isRightField`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV
  QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GivenFields

variable {ρ : Type} {deg : ρ → ℕ}

section Words

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] {aPart : Set N}

/-- A composite field with two letters or more. -/
def IsLongWord : (compositeSpace 0 N Unit ρ aPart deg).Point → Prop
  | ⟨Sum.inl _, _⟩ => False
  | ⟨Sum.inr (_, I, _), _⟩ => 2 ≤ I.1.length

/-- **Functionals that are symmetric in the letters vanish on long words**, as the letters are
odd. -/
theorem eq_zero_of_isLongWord {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] [IsManifold (𝓡∂ (0 + 1)) ∞ M]
    {G : GaugeData 0 M N} {F : List (G.variables Unit).Point → StateRing} (hF : IsWordSymmetric G F)
    {l : List (G.variables Unit).Point} (hl : ∃ x ∈ l, IsLongWord x) : F l = 0 := by
  obtain ⟨⟨x | ⟨inA, ⟨_ | ⟨⟨⟩, _ | ⟨⟨⟩, v⟩⟩, h⟩, q⟩, α⟩, hx, hI⟩ := hl
  · exact hI.elim
  · exact absurd rfl h
  · exact absurd hI (Nat.not_succ_le_self 1)
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
    have h1 := hF pre post inA [] v () () q α
    have h2 : koszulSign StateRing (if inA then ((0 : ℕ) : ℤ) - 1 else 1)
        (if inA then ((0 : ℕ) : ℤ) - 1 else 1) = -1 := by
      cases inA <;> simp [koszulSign, Int.negOnePow_one]
    rw [h2, neg_one_mul, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

end Words

/-- The variables of a segment with the residual fields `ρ`. -/
abbrev SegmentPoint (deg : ρ → ℕ) : Type :=
  (compositeSpace 0 (interval leftEnd).N Unit ρ leftEnd deg).Point

/-- States vanish on composite fields with two letters or more. -/
theorem state_eq_zero_of_isLongWord {V : Interaction 0 (interval leftEnd).M Unit}
    (W : ResidualSpace (interval leftEnd)) {l : List (SegmentPoint W.deg)}
    (hl : ∃ x ∈ l, IsLongWord x) : W.state V l = 0 := by
  refine mul_eq_zero_of_marked (fun k hk => ?_) (fun k hk => eq_zero_of_isLongWord
    (isWordSymmetric_feynmanState V W.gaugeData W.deg_le _ _) hk) l hl
  obtain ⟨⟨x | x, α⟩, hx, h⟩ := hk
  · exact h.elim
  · exact isResidualOnly_exp_residualAction W k ⟨_, hx, by simp [CompositeIndex.block?]⟩

/-- A field that vanishes at the left end. -/
def IsRightField : SegmentPoint deg → Prop
  | ⟨Sum.inl _, _⟩ => False
  | ⟨Sum.inr (inA, _, q), α⟩ =>
      (show sideForms 0 Ends (bif inA then leftEnd else leftEndᶜ) q from α).1 (Sum.inl 0) = 0

/-- The value at the right end of a field with one letter. -/
def endValue : SegmentPoint deg → ℝ
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr (inA, I, q), α⟩ => if I.1.length ≤ 1 then
      (show sideForms 0 Ends (bif inA then leftEnd else leftEndᶜ) q from α).1 (Sum.inr 0) 0 else 0

/-- The field `𝔹` with the value one at the right end. -/
def rightField : sideForms 0 (interval leftEnd).N leftEndᶜ 0 :=
  ⟨IntervalBoundary.endFun 0 1, IntervalBoundary.isSmoothForm_endFun 0 1, fun z hz => by
    obtain ⟨z, rfl⟩ := not_not.1 hz
    exact ContinuousAlternatingMap.ext fun _ => rfl⟩

/-- The field `𝔸` with the value one at the left end. -/
def leftField : sideForms 0 (interval leftEnd).N leftEnd 0 :=
  ⟨IntervalBoundary.endFun 1 0, IntervalBoundary.isSmoothForm_endFun 1 0,
    fun _ hz => IntervalBoundary.endFun_eq_zero_right 1 hz⟩

/-- The field `𝔹` vanishes at the left end. -/
theorem rightField_eq_zero {z : (interval leftEnd).N} (hz : z ≠ (Sum.inr 0 : Ends)) :
    rightField.1 z = 0 :=
  rightField.2.2 z fun h => by
    rcases z with z | z
    exacts [h ⟨z, rfl⟩, hz (congrArg Sum.inr (Subsingleton.elim z 0))]

theorem rightField_apply {z : (interval leftEnd).N} (hz : z = (Sum.inr 0 : Ends)) :
    rightField.1 z 0 = 1 := by
  subst hz
  rfl

/-- The field `𝔸` vanishes at the right end. -/
theorem leftField_eq_zero {z : (interval leftEnd).N} (hz : z ≠ (Sum.inl 0 : Ends)) :
    leftField.1 z = 0 :=
  leftField.2.2 z fun ⟨x, hx⟩ => hz (hx.symm.trans (congrArg Sum.inl (Subsingleton.elim x 0)))

theorem leftField_apply {z : (interval leftEnd).N} (hz : z = (Sum.inl 0 : Ends)) :
    leftField.1 z 0 = 1 := by
  subst hz
  rfl

/-- The field `𝔹` with the value one at the right end, as a variable. -/
def rightPoint : SegmentPoint deg :=
  ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), rightField⟩

/-- The field `𝔸` with the value one at the left end, as a variable. -/
def leftPoint : SegmentPoint deg :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), leftField⟩

variable {f : List (SegmentPoint deg) → StateRing} (hf : f ∈ formalFunctionals _ StateRing)
  (hw : ∀ l, (∃ x ∈ l, IsLongWord x) → f l = 0)
include hf hw

/-- A field that vanishes at the left end is a multiple of one field, or does not count. -/
theorem apply_of_isRightField {x : SegmentPoint deg} (hx : IsRightField x)
    (pre post : List (SegmentPoint deg)) :
    f (pre ++ x :: post) = endValue x • f (pre ++ rightPoint :: post) := by
  obtain ⟨x | ⟨inA, I, q⟩, α⟩ := x
  · exact hx.elim
  change sideForms 0 Ends (bif inA then leftEnd else leftEndᶜ) q at α
  have hv : endValue (deg := deg) ⟨Sum.inr (inA, I, q), α⟩ =
    if I.1.length ≤ 1 then α.1 (Sum.inr 0) 0 else 0 := rfl
  by_cases hI : 2 ≤ I.1.length
  · rw [hv, if_neg (by omega), zero_smul]
    exact hw _ ⟨_, List.mem_append_right _ List.mem_cons_self, hI⟩
  rw [hv, if_pos (by omega)]
  have h0 : α.1 (Sum.inr 0) = 0 → f (pre ++ ⟨Sum.inr (inA, I, q), α⟩ :: post) =
      (α.1 (Sum.inr 0) 0 : ℝ) • f (pre ++ rightPoint :: post) := fun h => by
    obtain rfl : α = 0 := Subtype.ext (funext fun z => by
      rcases z with z | z
      · rw [Subsingleton.elim z 0]
        exact hx
      · rw [Subsingleton.elim z 0]
        exact h)
    exact (eq_zero_of_vector hf pre post _).trans (zero_smul _ _).symm
  rcases inA with _ | _
  · obtain ⟨_ | ⟨⟨⟩, _ | ⟨⟨⟩, v⟩⟩, h⟩ := I
    · exact absurd rfl h
    · rcases q with _ | q
      · have hα : α = (α.1 (Sum.inr 0) 0 : ℝ) • rightField := Subtype.ext (funext fun z =>
          ContinuousAlternatingMap.ext fun v => by
            obtain rfl : v = 0 := Subsingleton.elim _ _
            rcases z with z | z <;> obtain rfl := Subsingleton.elim z 0
            · exact (congrArg (fun β : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ => β 0) hx).trans
                (mul_zero _).symm
            · exact (mul_one _).symm)
        refine (congrArg (fun β : sideForms 0 (interval leftEnd).N leftEndᶜ 0 => f (pre ++
          ⟨Sum.inr (false, ⟨[()], h⟩, 0), β⟩ :: post)) hα).trans ?_
        exact hf.2.1 pre post rightPoint.1 _ rightPoint.2
      · exact h0 (ContinuousAlternatingMap.ext fun v => (α.1 (Sum.inr 0)).map_coord_zero 0
          (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
    · exact absurd (Nat.le_add_left 2 _) hI
  · exact h0 (α.2.2 _ fun ⟨_, h⟩ => Sum.inl_ne_inr h)

/-- **Fields that vanish at the left end count as copies of one field.** -/
theorem apply_append_of_isRightField (c : List (SegmentPoint deg)) (hc : ∀ x ∈ c, IsRightField x)
    (pre : List (SegmentPoint deg)) : f (pre ++ c) =
      (c.map endValue).prod • f (pre ++ List.replicate c.length rightPoint) := by
  induction c generalizing pre with
  | nil => exact (one_smul ℝ _).symm
  | cons x c ih =>
    have h := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) (pre ++ [rightPoint])
    simp only [List.append_assoc, List.singleton_append] at h
    rw [apply_of_isRightField hf hw (hc x List.mem_cons_self), h, smul_smul, List.map_cons,
      List.prod_cons, List.length_cons, List.replicate_succ]

end FieldTheoryResults.BVBFV.GivenFields
