import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal

noncomputable section

namespace WideningAssocSq

open CategoryTheory Limits Simplicial SSet Opposite

/-- The vertex `⟨n⟩` of `Assoc^⊗`. -/
abbrev assocVertex (n : ℕ) : assNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (show Assoc from n))

/-- The vertex `[n]` of `N(Δ)ᵒᵖ`. -/
abbrev deltaVertex (n : ℕ) : deltaOpNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋n⦌))

/-- The cut `N(Δ)ᵒᵖ → Assoc^⊗` constant at `⟨1⟩`. -/
abbrev constCut : deltaOpNerve.{0} ⟶ assNerve.{0} := const (assocVertex 1)

/-- The construction at the instance: `Assoc²` for the cut constant at `⟨1⟩` and
`E₁^⊗ = Assoc^⊗` has a vertex over `[2]` whose image in `Assoc^⊗` is `⟨1⟩`. -/
theorem assocSq_constCut_vertex :
    ∃ x : (assocSq constCut (𝟙 assNerve.{0})) _⦋0⦌,
      (pullback.fst _ _ : assocSq constCut (𝟙 assNerve.{0}) ⟶ _).app _ x = deltaVertex 2 ∧
      (pullback.snd _ _ : assocSq constCut (𝟙 assNerve.{0}) ⟶ _).app _ x = assocVertex 1 := by
  refine ⟨yonedaEquiv (pullback.lift (const (X := Δ[0]) (deltaVertex 2))
    (const (assocVertex 1)) ?_), ?_, ?_⟩
  · rw [comp_const, Category.comp_id]
  · rw [← yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
  · rw [← yonedaEquiv_comp, pullback.lift_snd, yonedaEquiv_const]

/-- The dropped hypothesis fails at the instance: the source's `Cut` sends `[2]` to `⟨2⟩`, the
constant cut sends it to `⟨1⟩`. -/
theorem constCut_app_ne :
    constCut.app _ (deltaVertex 2) ≠ assocVertex 2 := fun h => by
  have h₁ : (1 : ℕ) = 2 := congrArg (fun z : assNerve.{0} _⦋0⦌ => z.down.obj 0) h
  exact absurd h₁ (by decide)

end WideningAssocSq
