/-
The traces of a shaded planar algebra as multiples of the empty diagram.
-/
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# Traces as multiples of the empty diagram

If a non-zero empty diagram spans the diagrams without marked points, a closed diagram is its trace
times the empty diagram, and no other number has this property.

## Main results

* `Checks.ShadedTrace.rightTrace_eq_iff`: the trace around the right.
* `Checks.ShadedTrace.leftTrace_eq_iff`: the trace around the left.
-/

namespace Checks.ShadedTrace

open ShadedPlanar

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {s : Bool} {n : ℕ}

/-- An element without marked points is its value times a spanning empty diagram, in this way
only. -/
theorem scalar_eq_iff (h₀ : O.empty s ≠ 0) (h : ∀ x : P (s, 0), ∃ c : ℂ, c • O.empty s = x)
    {x : P (s, 0)} {c : ℂ} : O.scalar s x = c ↔ c • O.empty s = x := by
  have hu : ∃! c : ℂ, c • O.empty s = x :=
    (h x).elim fun c hc => ⟨c, hc, fun d hd => smul_left_injective ℂ h₀ (hd.trans hc.symm)⟩
  rw [Operations.scalar, dif_pos hu]
  exact ⟨fun h => h ▸ hu.exists.choose_spec, fun h => hu.unique hu.exists.choose_spec h⟩

/-- The trace around the right is the number of times that the closed diagram contains the empty
one. -/
theorem rightTrace_eq_iff (h₀ : O.empty s ≠ 0) (h : ∀ x : P (s, 0), ∃ c : ℂ, c • O.empty s = x)
    {x : P (s, n)} {c : ℂ} :
    O.rightTrace x = c ↔ c • O.empty s = O.act (Picture.closeRight s n) fun _ => x :=
  scalar_eq_iff h₀ h

/-- The trace around the left is the number of times that the closed diagram contains the empty one
of its outer shading. -/
theorem leftTrace_eq_iff (h₀ : O.empty (shade s n) ≠ 0)
    (h : ∀ x : P (shade s n, 0), ∃ c : ℂ, c • O.empty (shade s n) = x) {x : P (s, n)} {c : ℂ} :
    O.leftTrace x = c ↔
      c • O.empty (shade s n) = O.act (Picture.closeLeft s n) fun _ => x :=
  scalar_eq_iff h₀ h

end Checks.ShadedTrace
