import Canon.AlgebraicTopology.ModelCategory.Equivariant.Topological
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory Limits

namespace RightExactGFunctorWidening

/-- The identity `G`-functor of any `G`-category `C_G` over `V` is right exact: it preserves every
tensor (its comparison is the tensor's own) and its restriction `GC ⥤ GC` is the identity up to
isomorphism. Taken at `V = T_G` and a bicomplete `C_G` this is a case of the printed notion.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, prose (before Theorem 3.10).
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_id (V : Type*) [Category V] [MonoidalCategory V] [MonoidalClosed V]
    (C : Type*) [EnrichedCategory V C] :
    EnrichedFunctor.IsRightExact V (EnrichedFunctor.id V C) := by
  refine ⟨fun v c T n ↦ ?_, ?_⟩
  · show IsIso (tensorComparison V (T.unit ≫ 𝟙 _) n)
    rw [Category.comp_id]
    exact T.isIso_comparison n
  · exact preservesFiniteColimits_of_natIso (EnrichedFunctor.forgetId V C).symm

/-- The discrete category on `Bool` as a `Type`-enriched ordinary category, with `C(X, Y)`
its hom-set and a map `X ⟶ Y` the point `* ⟶ C(X, Y)` at it.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, prose (before Theorem 3.10).

Catalogue: ht-def-right-exact-g-functor. -/
abbrev discreteBoolEnriched : EnrichedOrdinaryCategory Type (Discrete Bool) where
  toEnrichedCategory := enrichedCategoryTypeOfCategory (Discrete Bool)
  homEquiv :=
    { toFun := fun f ↦ ↾fun _ ↦ f
      invFun := fun φ ↦ φ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext; rfl }
  homEquiv_id _ := by ext; rfl
  homEquiv_comp _ _ := by ext; rfl

attribute [local instance] discreteBoolEnriched

/-- Fact (1), the instance: the identity `Set`-functor of `Discrete Bool` is right exact. It is
not degenerate in its clauses (not proved here): every nonempty set `v` has the tensor `v ⊗
c ≅ c`, which it
preserves, and the connected finite diagrams have colimits, which it preserves.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, prose (before Theorem 3.10).
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_id_discreteBool :
    EnrichedFunctor.IsRightExact Type (EnrichedFunctor.id Type (Discrete Bool)) :=
  isRightExact_id Type (Discrete Bool)

/-- Fact (2), the dropped assumption fails at the same instance: `Discrete Bool` is not a
bicomplete `Set`-category, since its underlying category has no initial object (an initial object
would map to both `true` and `false`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, prose (before Theorem 3.10).
Catalogue: ht-def-right-exact-g-functor. -/
theorem not_bicomplete_discreteBool :
    ¬ EnrichedOrdinaryCategory.Bicomplete Type (Discrete Bool) := fun h ↦ by
  have := h.hasColimits
  have h₁ := Discrete.eq_of_hom (initial.to (⟨true⟩ : Discrete Bool))
  have h₂ := Discrete.eq_of_hom (initial.to (⟨false⟩ : Discrete Bool))
  exact Bool.false_ne_true (h₂.symm.trans h₁)

end RightExactGFunctorWidening
