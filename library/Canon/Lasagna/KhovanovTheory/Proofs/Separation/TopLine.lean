/-
The line on which the dotted annuli of the cables of a knot act onto.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Rows
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BareMap
import Canon.Lasagna.SphereProduct.Proofs.Shapes.StrandDot
import Canon.Lemmas.Lasagna.PairStrands

/-!
# The top line of the cables of a knot

For the cables of class `α` of a framed knot the separation of the two traces uses this: in
homological degree `0` nothing lies more than `c` above the number of strands, there is a line at
that height, the dotted annuli map the lines onto the lines, and on a single strand the dot maps
onto the line.

## Main definitions

* `Lasagna.cableSize k`: the number of strands.
* `Lasagna.Theory.IsTopLine A T x α c`: these properties.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

/-- The number of strands of a cable of a knot, as an integer. -/
def cableSize (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : ℤ := (k.1 0 : ℤ) + k.2 0

theorem cableSize_addPair (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    cableSize (addPair k 0) = cableSize k + 2 := by
  simp [cableSize, addPair]
  ring

/-- A cable of odd class is a single strand or has a pair to spare. -/
theorem cableSize_eq_one_or {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) :
    cableSize k.1 = 1 ∨ ∃ k' : Multiplicity α, k'.addPair 0 = k := by
  obtain ⟨⟨p, q⟩, h⟩ := k
  have h0 := h 0
  simp only at h0
  by_cases hp : p 0 = 0 ∨ q 0 = 0
  · left
    simp only [cableSize]
    rcases hp with hp | hp <;> rcases hα with hα | hα <;> omega
  · push Not at hp
    refine Or.inr ⟨⟨(p - Pi.single 0 1, q - Pi.single 0 1), fun i => ?_⟩, Subtype.ext ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        simp [Multiplicity.addPair, addPair]
        omega

variable {F : Type} [Field F] [CharZero F] (A : Theory.{0} F 2)
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L)
  (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))

/-- The map of an annulus born with one dot. -/
abbrev Theory.dottedBareMap (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    (⨁ d, A.space (cable T k) d) →ₗ[F] ⨁ d, A.space (cable T (addPair k 0)) d :=
  A.strandDot T (Strand.newPos k 0) x ∘ₗ A.bareMap T k 0

/-- **The cables of class `α` have a top line at height `c`** over their numbers of strands, onto
which dots and dotted annuli map. -/
structure Theory.IsTopLine (α : Fin 1 → ℤ) (c : ℤ) : Prop where
  /-- Nothing lies above the line. -/
  row_eq_bot : ∀ (k : Multiplicity α) (j : ℤ), cableSize k.1 + c < j →
    A.cableRow T k.1 j = ⊥
  /-- The line has dimension at most one. -/
  exists_smul : ∀ (k : Multiplicity α), ∀ v ∈ A.cableRow T k.1 (cableSize k.1 + c), v ≠ 0 →
    ∀ w ∈ A.cableRow T k.1 (cableSize k.1 + c), ∃ s : F, w = s • v
  /-- The line is not zero. -/
  ne_bot : ∀ k : Multiplicity α, A.cableRow T k.1 (cableSize k.1 + c) ≠ ⊥
  /-- The dotted annuli map the lines onto the lines. -/
  le_map : ∀ k : Multiplicity α, A.cableRow T (addPair k.1 0) (cableSize k.1 + 2 + c) ≤
    (A.cableRow T k.1 (cableSize k.1 + c)).map (A.dottedBareMap T x k.1)
  /-- The dot of a single strand is not zero towards the line. -/
  exists_dot_ne_zero : ∀ (k : Multiplicity α), cableSize k.1 = 1 → ∀ a : Strand k.1,
    ∃ v ∈ A.cableRow T k.1 (c - 1), A.strandDot T a x v ≠ 0

end Lasagna

end
