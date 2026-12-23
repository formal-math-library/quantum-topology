import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra.Sanity

open CategoryTheory Coalgebra Groupoid
open scoped TensorProduct
noncomputable section
namespace CoalgebraSanity

/-- The defining equation of `lineConj`, for every groupoid `N` and every multiplicative line
bundle
`K` (no finiteness is bound): for `b ∈ L_{f⁻¹}`, `v = lineConj f b` satisfies
`⟨v, w⟩ = ⟨1_X, wb⟩` for all `w ∈ L_f`. This equation is unprinted: the page prints no `lineConj`.
Its p. 21 display gives the bar alone, `ā([T]) = \overline{a([T]^{-1})}`, which is unnumbered and
sits beside (3.28) and (3.29).
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 21, the unnumbered display
of the antiinvolution (proof of Theorem 3.21), for the bar alone.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem inner_lineConj {N : Type*} [Groupoid N] (K : Groupoid.MultiplicativeLineBundle N)
    {X Y : N} (f : X ⟶ Y) (b : K.line (Groupoid.inv f)) (w : K.line f) :
    inner ℂ (K.lineConj f b) w =
      inner ℂ (K.unit X) (K.mul (Groupoid.comp_inv f) (w ⊗ₜ b)) := by
  have : FiniteDimensional ℂ (K.line f) :=
    Module.finite_of_finrank_eq_succ (K.line f).finrank_eq_one
  have : CompleteSpace (K.line f) := FiniteDimensional.complete ℂ _
  exact InnerProductSpace.toDual_symm_apply

end CoalgebraSanity
end
