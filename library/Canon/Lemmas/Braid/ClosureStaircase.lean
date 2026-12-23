import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureSurgery

/-!
# The closure of the staircase word on five strands

The word `σ₀ σ₁ σ₂ σ₃` on five strands, and the word `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` of the inverses of
its letters, arise from the empty word on one strand by four stabilisations.  So their closed
braids are isotopic to the round unknot; the closure has one component, which crosses itself
four times, and its linking matrix is `(4)` or `(-4)`.  Hence the unknot with the framing `4` is
the framed closure of the first word and the unknot with the framing `-4` that of the second.

## Main results

* `Braid.exists_isClosedBraidFrom_staircase`: the closed braid is isotopic to the unknot.
* `Braid.isFramedClosure_staircase`: the unknot with the framing `4` or `-4` is the framed
  closure.
-/

open scoped Manifold ContDiff
open Metric

namespace Braid

open ReshetikhinTuraev ClosedBraid

/-- The closed braid of the word `σ₀ σ₁ σ₂ σ₃` on five strands, and of the word of the inverses
of its letters, is isotopic to the round unknot: the word arises from the empty word on one
strand by four stabilisations. -/
theorem exists_isClosedBraidFrom_staircase (b : Bool) :
    ∃ (f : Fin 1 → Fin 5)
      (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool)) f L₀ ∧
        Knot.unknot.IsotopicB L₀ := by
  obtain ⟨f₁, h₁⟩ := isClosedBraid_nil_unknot
  obtain ⟨L₂, h₂, i₂⟩ := h₁.exists_isotopic_stabilised (n := 1) ⟨0, by norm_num⟩ rfl b
  obtain ⟨L₃, h₃, i₃⟩ := h₂.exists_isotopic_stabilised (n := 2) ⟨1, by norm_num⟩ rfl b
  obtain ⟨L₄, h₄, i₄⟩ := h₃.exists_isotopic_stabilised (n := 3) ⟨2, by norm_num⟩ rfl b
  obtain ⟨L₅, h₅, i₅⟩ := h₄.exists_isotopic_stabilised (n := 4) ⟨3, by norm_num⟩ rfl b
  exact ⟨_, L₅, h₅, ((i₂.trans i₃).trans i₄).trans i₅⟩

/-- The closure of the word `σ₀ σ₁ σ₂ σ₃` on five strands, or of the word of the inverses of its
letters, has one component. -/
theorem component_staircase_eq (b : Bool) (a a' : Fin 5) :
    Component.mk ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool)) a =
      Component.mk [(0, b), (1, b), (2, b), (3, b)] a' := by
  revert b a a'
  decide

/-- The linking matrix of the closure of the word `σ₀ σ₁ σ₂ σ₃` on five strands is `(4)`, and
that of the word of the inverses of its letters is `(-4)`. -/
theorem linkingMatrix_staircase (b : Bool)
    (c : Component ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool))) :
    linkingMatrix ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool)) c c =
      if b then 4 else -4 := by
  revert b
  decide

/-- The round unknot with the framing `4` is the framed closure of the word `σ₀ σ₁ σ₂ σ₃` on five
strands, and the round unknot with the framing `-4` is the framed closure of the word of the
inverses of its letters: the component crosses itself four times. -/
theorem isFramedClosure_staircase (b : Bool) :
    IsFramedClosure ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => if b then 4 else -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [(0, b), (1, b), (2, b), (3, b)] 0) := by
  obtain ⟨f, L₀, hf, hiso⟩ := exists_isClosedBraidFrom_staircase b
  exact ⟨f, L₀, hf, Knot.Link.isotopic_toSphere_iff.2 hiso,
    fun c => component_staircase_eq b _ _, fun c => (linkingMatrix_staircase b _).symm⟩

end Braid
