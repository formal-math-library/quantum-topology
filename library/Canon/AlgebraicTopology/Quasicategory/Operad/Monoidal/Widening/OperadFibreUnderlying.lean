import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal

noncomputable section

namespace WideningOperadFibreUnderlying

open CategoryTheory Limits Simplicial SSet

/-- The vertex `⟨1⟩` of `N(Fin∗)`, as a map `p : Δ⁰ → N(Fin∗)`. -/
abbrev pointAtOne : (Δ[0] : SSet.{0}) ⟶ finPointedNerve.{0} := const (finStarVertex 1)

/-- The based map `⟨1⟩ → ⟨0⟩` of `Fin∗`, sending everything to the base point. -/
def toZero : FinPointed.of 1 ⟶ FinPointed.of 0 := FinPointed.ofPartial fun _ => none

/-- The construction holds of the instance: `C = C^⊗ ×_{O^⊗} O` for `O^⊗ = N(Fin∗)` and
`p : Δ⁰ → N(Fin∗)` the vertex `⟨1⟩` has a vertex. -/
theorem operadFibreUnderlying_pointAtOne_nonempty :
    Nonempty ((operadFibreUnderlying (𝟙 finPointedNerve.{0}) pointAtOne) _⦋0⦌) :=
  ⟨yonedaEquiv (pullback.lift (𝟙 Δ[0])
    (pullback.lift pointAtOne (𝟙 Δ[0]) (by rw [Category.comp_id, Category.id_comp]))
    ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm))⟩

/-- The dropped hypothesis fails at the instance: `p : Δ⁰ → N(Fin∗)` at `⟨1⟩` is not a
coCartesian fibration (so not a coCartesian fibration of ∞-operads), since the edge
`⟨1⟩ → ⟨0⟩` has no lift: every edge of `Δ⁰` goes to the degenerate edge at `⟨1⟩`. -/
theorem not_isCocartesianFibration_pointAtOne : ¬ IsCocartesianFibration pointAtOne := by
  rintro ⟨-, h⟩
  obtain ⟨f, -, hf, -⟩ := h (stdSimplex.obj₀Equiv.symm 0) (finStarEdge toZero)
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have h₁ : (1 : ℕ) = 0 :=
    congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) hf
  exact absurd h₁ Nat.one_ne_zero

/-- A case that the source admits: for `p` the identity of `O^⊗` (a coCartesian fibration of
∞-operads whenever `O^⊗` is an ∞-operad), `C = O^⊗ ×_{O^⊗} O` is the underlying `O`. -/
theorem operadFibreUnderlying_id_isIso {O : SSet.{0}} (pO : O ⟶ finPointedNerve.{0}) :
    IsIso (pullback.snd _ _ : operadFibreUnderlying pO (𝟙 O) ⟶ underlyingCategory pO) :=
  inferInstance

end WideningOperadFibreUnderlying
