import Canon.Diagram.TriangleMove

/-!
# The place of a third Reidemeister move

Two codes of diagrams differ by a third Reidemeister move exactly when one of them is the other
after the move at some triangle, for some names of the crossings and darts.

## Main statements

* `Diagram.PD.isOmega3_iff_exists`
-/

namespace Diagram.PD

variable {D D' : PD}

/-- A strand is moved across a triangle exactly when the move is performed at some triangle. -/
theorem flipsTriangle_iff_exists : D.FlipsTriangle D' ↔
    ∃ (x y z : D.Dart) (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
      (Ψ : D.Dart → D'.Dart), D.IsOmega3At D' x y z e r Ψ := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, h₁, h₂, h₃, h, hl, e, r, he, ho⟩
    refine ⟨x, y, z, e, r, _, hxy, hyz, hxz, h₁, h₂, h₃, h, fun u => ho u.1 u.2, fun _ => rfl,
      fun u => (he _ _).trans ?_, hl.symm⟩
    simp only [Prod.mk.eta, flipEdge, Equiv.symm_apply_apply]
  · rintro ⟨x, y, z, e, r, Ψ, hxy, hyz, hxz, h₁, h₂, h₃, h, ho, hΨ, he, hl⟩
    refine ⟨x, y, z, hxy, hyz, hxz, h₁, h₂, h₃, h, hl.symm, e, r, fun c i => ?_,
      fun c i => ho (c, i)⟩
    have hu := he ((D.trianglePerm x y z).symm (c, i))
    rwa [hΨ, hΨ, Equiv.apply_symm_apply] at hu

/-- **The third Reidemeister move**: two codes differ by it exactly when one of them is the other
after the move at some triangle. -/
theorem isOmega3_iff_exists : D.IsOmega3 D' ↔
    (∃ x y z e r Ψ, D.IsOmega3At D' x y z e r Ψ) ∨ ∃ x y z e r Ψ, D'.IsOmega3At D x y z e r Ψ :=
  or_congr flipsTriangle_iff_exists flipsTriangle_iff_exists

end Diagram.PD
