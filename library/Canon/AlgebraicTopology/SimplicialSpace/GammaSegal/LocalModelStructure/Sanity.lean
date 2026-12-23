import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.LocalModelStructure

namespace CategoryTheory.GammaObject

open Limits Opposite Simplicial HomotopicalAlgebra FinPointed

/-- The cofibrations of `PSh∆(Γ)^local` are exactly the monomorphisms of Γ-spaces: the
localisation keeps the cofibrations of the injective structure, the objectwise monomorphisms
(Proposition 2.2.2, p. 9; Notation 2.1.9).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, pdf p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem localModelStructure_cofibrations_eq_monomorphisms :
    localModelStructure.cofibrations = MorphismProperty.monomorphisms (GammaObject SSet.{0}) := by
  ext A B f
  exact (NatTrans.mono_iff_mono_app f).symm

/-- The localisation keeps the cofibrations of the injective structure on `PSh∆(Γ)`.
See more: Grady–Pavlov, Extended field theories are local, Proposition 2.2.2, pdf p. 9.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem localModelStructure_cofibrations_eq_injective :
    localModelStructure.cofibrations =
      (SimplicialPresheaf.injectiveModelStructure FinPointed).cofibrations :=
  rfl

/-- Every Segal map `t_{κ,ℓ} : Y_⟨κ⟩ ⊔_{Y_⟨0⟩} Y_⟨ℓ⟩ → Y_⟨κ+ℓ⟩` (2.2.6) is a weak equivalence of
`PSh∆(Γ)^local`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, pdf p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem localModelStructure_weakEquivalences_segalLocalizer (k l : ℕ) :
    localModelStructure.weakEquivalences (segalLocalizer k l) :=
  fun _ hZ => hZ.2 _
    ((MorphismProperty.sup_iff _ _ _).2 (Or.inl (MorphismProperty.ofHoms.mk (k, l))))

/-- The map `τ : ∅ → Y_⟨0⟩` (2.2.7) is a weak equivalence of `PSh∆(Γ)^local`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, pdf p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem localModelStructure_weakEquivalences_basepoint :
    localModelStructure.weakEquivalences (initial.to (representable.obj (op (of 0)))) :=
  fun _ hZ => hZ.2 _ ((MorphismProperty.sup_iff _ _ _).2 (Or.inr (MorphismProperty.ofHoms.mk ())))

/-- The map `τ : ∅ → Y_⟨0⟩` is a cofibration of `PSh∆(Γ)^local`,
with the weak equivalence above, an acyclic cofibration.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, pdf p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem localModelStructure_cofibrations_basepoint :
    localModelStructure.cofibrations (initial.to (representable.obj (op (of 0)))) := fun j => by
  refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun x => ?_
  exact PEmpty.elim (((initial.to ((Functor.const FinPointed).obj
    ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0}))).app j).app n x)

/-- The constant empty Γ-space is not fibrant in `PSh∆(Γ)^local`: `τ : ∅ → Y_⟨0⟩` is an acyclic
cofibration, and `Y_⟨0⟩` does not map to `∅`. The map `τ` forces the `0`th space to be
contractible (Definition 2.2.3(iii), p. 9).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, pdf p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem not_localModelStructure_fibrations_empty :
    ¬ localModelStructure.fibrations (terminal.from ((Functor.const FinPointed).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0}))) := by
  intro h
  have := h _ ⟨localModelStructure_cofibrations_basepoint,
    localModelStructure_weakEquivalences_basepoint⟩
  have sq : CommSq (initial.to ((Functor.const FinPointed).obj
        ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0})))
      (initial.to (representable.obj (op (of 0)))) (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  exact PEmpty.elim ((sq.lift.app (of 0)).app (op ⦋0⦌) (𝟙 (of 0) : of 0 ⟶ of 0))

/-- The terminal Γ-space (the point at every level) is fibrant in `PSh∆(Γ)^local`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, pdf p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem localModelStructure_fibrations_point :
    localModelStructure.fibrations
      (terminal.from ((Functor.const FinPointed).obj (Δ[0] : SSet.{0}))) := by
  have : IsIso (terminal.from ((Functor.const FinPointed).obj (Δ[0] : SSet.{0}))) :=
    ⟨⟨{ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
        naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
      NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
      terminal.hom_ext _ _⟩⟩
  exact fun _ _ _ _ => inferInstance

/-- `PSh∆(Γ)^local` is not the injective model structure on `PSh∆(Γ)`: the constant empty Γ-space
is injectively fibrant (an objectwise weak equivalence out of the empty simplicial set has an empty
target), but not fibrant after localising at `τ`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, pdf p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
theorem localModelStructure_ne_injective :
    localModelStructure ≠ SimplicialPresheaf.injectiveModelStructure FinPointed := by
  intro h
  have hkan : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0}) := by
    rw [SSet.KanComplex.iff]
    intro n i f _
    obtain ⟨j, hj⟩ := exists_ne i
    exact PEmpty.elim (SSet.yonedaEquiv (f j hj))
  have hinj : SimplicialPresheaf.injectiveFibrations FinPointed
      (terminal.from ((Functor.const FinPointed).obj
        ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0}))) := by
    intro A B i hi
    refine ⟨fun {t _} _ => ?_⟩
    have hB : ∀ j, B.obj j ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0}) :=
      fun j => ((hi.2 j) _ hkan).1 (t.app j) |>.choose
    let l : B ⟶ (Functor.const FinPointed).obj
        ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0}) :=
      { app := hB
        naturality := fun j _ _ => by
          ext n x
          exact PEmpty.elim ((hB j).app n x) }
    exact ⟨⟨{ l := l
              fac_left := by
                ext j n x
                exact PEmpty.elim ((t.app j).app n x)
              fac_right := terminal.hom_ext _ _ }⟩⟩
  have hfib := congrArg ModelStructureClasses.fibrations h
  exact not_localModelStructure_fibrations_empty (hfib ▸ hinj)

end CategoryTheory.GammaObject
