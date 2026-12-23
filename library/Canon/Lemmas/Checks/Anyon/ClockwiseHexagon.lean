import Canon.Anyon.Basic

/-!
# The hexagon equations and the direction of exchange

The second hexagon equation for an R-symbol is the first one for the R-symbol of the clockwise
exchanges.  So an R-symbol satisfies the two equations exactly when the clockwise one does.
-/

namespace Checks.Anyon

open _root_.Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}

/-- The clockwise exchanges satisfy the hexagon equations if the counterclockwise ones do. -/
theorem hexagon_clockwise (h : Hexagon N F R) : Hexagon N F fun a b c => (R b a c)⁻¹ :=
  ⟨fun a b c hc => ⟨(h.1 a b c hc).1, inv_ne_zero (h.1 b a c (h.1 a b c hc).1).2⟩, h.2.2,
    by simpa only [inv_inv] using h.2.1⟩

/-- **The hexagon equations do not depend on the direction of exchange.** -/
theorem hexagon_clockwise_iff : (Hexagon N F fun a b c => (R b a c)⁻¹) ↔ Hexagon N F R :=
  ⟨fun h => by simpa only [inv_inv] using hexagon_clockwise h, hexagon_clockwise⟩

end Checks.Anyon
