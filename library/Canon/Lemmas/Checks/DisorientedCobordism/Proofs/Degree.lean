/-
The degree of a smooth disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Euler

/-!
# The degree of a smooth disoriented surface

The degree of a dotted surface between links is its Euler characteristic less two for each dot.
The combinatorial type of a smooth disoriented surface has the degree of the surface.
-/

open AlgebraicTopology

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

/-- **The degree of a smooth dotted surface**, its Euler characteristic less two for each dot, is
that of its type. -/
theorem HasType.degree_eq {Y : DisorientedSurface S T} (h : M.HasType Y) :
    Y.degree = eulerCharacteristic M.carrier - 2 * ∑ᶠ R, (M.dots R : ℤ) := by
  rw [DisorientedSurface.degree, h.eulerChar_eq]
  obtain ⟨-, r, -, -, -, hr⟩ := h
  rw [← finsum_comp_equiv r, finsum_congr fun R => congrArg Nat.cast (hr R).2]

end ClarkMorrisonWalker.SmoothCobordism
