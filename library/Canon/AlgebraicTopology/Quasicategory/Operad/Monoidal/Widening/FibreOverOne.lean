import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal

noncomputable section

namespace WideningFibreOverOne

open CategoryTheory Limits Simplicial SSet Opposite

/-- The vertex `[n]` of `N(Δ)ᵒᵖ`. -/
abbrev deltaVertex (n : ℕ) : deltaOpNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋n⦌))

/-- The map `θ : Δ⁰ → N(Δ)ᵒᵖ` at the vertex `[1]`. -/
abbrev pointAtOne : (Δ[0] : SSet.{0}) ⟶ deltaOpNerve.{0} := const (deltaVertex 1)

/-- The construction at the instance: the fibre over `[1]` of `θ : Δ⁰ → N(Δ)ᵒᵖ` at `[1]` has a
vertex. -/
theorem fibreOverOne_pointAtOne_nonempty : Nonempty ((fibreOverOne pointAtOne) _⦋0⦌) :=
  ⟨yonedaEquiv (pullback.lift (𝟙 Δ[0]) (𝟙 Δ[0]) rfl)⟩

/-- No vertex of `Δ⁰` lies over `[0]`. Not proved here: that the
Segal clause for `n = 0` of a planar ∞-operad then fails and `θ` is not a planar ∞-operad. -/
theorem not_exists_vertex_over_zero :
    ¬ ∃ x : (Δ[0] : SSet.{0}) _⦋0⦌, pointAtOne.app _ x = deltaVertex 0 := by
  rintro ⟨x, hx⟩
  have h : op ⦋1⦌ = op ⦋0⦌ :=
    congrArg (fun z : deltaOpNerve.{0} _⦋0⦌ => z.down.obj 0) hx
  exact absurd (congrArg (fun a => a.unop.len) h) (by decide)

end WideningFibreOverOne
