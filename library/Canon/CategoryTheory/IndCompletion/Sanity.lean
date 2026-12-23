/-
Tests for the ind-completion of a category.
-/
import Canon.CategoryTheory.IndCompletion
import Canon.PrTensor.IndCompletion.Sanity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Tests for the ind-completion of a category

* The ind-completion is Mathlib's category of ind-objects.  It contains `C` as a full
  subcategory, it has the colimits of small filtered diagrams, and each of its objects is the
  colimit of a small filtered diagram in `C`; when `C` has finite colimits it has all small
  colimits.
* Link with `PrTensor.IsIndCompletion`, and the universal property: the Yoneda embedding
  exhibits `IndCompletion C` as the ind-completion of `C`, the objects of `C` are compact in it,
  and a functor `I : C ⥤ M` exhibits `M` as the ind-completion of `C` exactly when an equivalence
  of `M` with `IndCompletion C` carries `I` to the Yoneda embedding.
* Example: the ind-completion of the category of finite-dimensional rational vector spaces is
  the category of all rational vector spaces, and the space `M₂(ℚ)` of matrices corresponds to
  the representable ind-object of `M₂(ℚ)`, whose endomorphisms are the linear endomorphisms of
  `M₂(ℚ)`.
* The ordered set `ℕ`: its ind-completion has filtered colimits, while `ℕ` has not, and the
  colimit of the sequence `0 → 1 → 2 → ⋯` in the ind-completion is not an object of `ℕ`.
* Not every presheaf is an ind-object: the ind-completion of the empty category is empty,
  although the empty category has a presheaf, and the empty presheaf on the category with one
  object is not an ind-object.
-/

namespace CategoryTheory.IndCompletionSanity

universe v u

open Limits Opposite

section General

variable {C : Type u} [Category.{v} C]

/-- The ind-completion is Mathlib's category of ind-objects. -/
theorem indCompletion_eq : IndCompletion C = Ind C :=
  rfl

/-- The ind-completion contains `C` as a full subcategory: the Yoneda embedding of `C` into it is
full and faithful. -/
theorem nonempty_fullyFaithful_yoneda :
    Nonempty (Ind.yoneda : C ⥤ IndCompletion C).FullyFaithful :=
  ⟨Ind.yoneda.fullyFaithful⟩

/-- The ind-completion has the colimits of all small filtered diagrams. -/
theorem hasFilteredColimits : HasFilteredColimits (IndCompletion C) :=
  inferInstance

/-- Each object of the ind-completion is the colimit of a small filtered diagram in `C`. -/
theorem exists_iso_colimit (X : IndCompletion C) :
    ∃ (I : Type v) (_ : SmallCategory I) (_ : IsFiltered I) (F : I ⥤ C),
      Nonempty (colimit (F ⋙ Ind.yoneda) ≅ X) :=
  ⟨X.presentation.I, inferInstance, inferInstance, X.presentation.F,
    ⟨Ind.colimitPresentationCompYoneda X⟩⟩

/-- The presheaf under an object of the ind-completion is an ind-object, and the presheaf under
an object of `C` is the representable presheaf. -/
theorem isIndObject_and_iso_yoneda (X : IndCompletion C) (c : C) :
    IsIndObject ((Ind.inclusion C).obj X) ∧
      Nonempty ((Ind.inclusion C).obj (Ind.yoneda.obj c) ≅ yoneda.obj c) :=
  ⟨Ind.isIndObject_inclusion_obj X, ⟨Ind.yonedaCompInclusion.app c⟩⟩

/-- When `C` has finite colimits, its ind-completion has all small colimits. -/
theorem hasColimits [HasFiniteColimits C] : HasColimits (IndCompletion C) :=
  inferInstance

end General

section Link

/-- **Link with `PrTensor.IsIndCompletion`.**  The Yoneda embedding exhibits `IndCompletion C`
as the ind-completion of `C`: it is full and faithful, the objects of `C` are compact in
`IndCompletion C`, which has filtered colimits, and every object is the colimit of a small
filtered diagram in `C`. -/
theorem isIndCompletion_yoneda (C : Type (u + 1)) [Category.{u} C] :
    PrTensor.IsIndCompletion (Ind.yoneda : C ⥤ IndCompletion C) :=
  PrTensor.isIndCompletion_indYoneda C

/-- The objects of `C` are compact in the ind-completion: the maps out of them commute with
filtered colimits. -/
theorem isFinitelyPresentable_yoneda_obj {C : Type (u + 1)} [Category.{u} C] (c : C) :
    IsFinitelyPresentable.{u} ((Ind.yoneda : C ⥤ IndCompletion C).obj c) :=
  (isIndCompletion_yoneda C).isFinitelyPresentable_obj c

/-- **The universal property.**  A functor `I : C ⥤ M` exhibits `M` as the ind-completion of
`C` exactly when an equivalence of `M` with `IndCompletion C` carries `I` to the Yoneda
embedding: the ind-completion is the only category obtained from `C` by freely adjoining
filtered colimits. -/
theorem isIndCompletion_iff_exists_equivalence {C : Type (u + 1)} [Category.{u} C]
    {M : Type (u + 1)} [Category.{u} M] (I : C ⥤ M) :
    PrTensor.IsIndCompletion I ↔
      ∃ E : M ≌ IndCompletion C, Nonempty (I ⋙ E.functor ≅ Ind.yoneda) :=
  PrTensor.isIndCompletion_iff_exists_equivalence_ind I

end Link

section Matrices

/-- **Example.**  The ind-completion of the category of finite-dimensional rational vector
spaces is the category of all rational vector spaces: an equivalence carries each
finite-dimensional space to its representable ind-object. -/
theorem exists_equivalence_moduleCat :
    ∃ E : ModuleCat.{0} ℚ ≌ IndCompletion (FGModuleCat.{0} ℚ),
      Nonempty (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) ⋙ E.functor ≅ Ind.yoneda) :=
  (isIndCompletion_iff_exists_equivalence _).1 (PrTensor.isIndCompletion_forget₂_fgModuleCat ℚ)

/-- **Example.**  The space `M₂(ℚ)` of matrices gives a representable ind-object of the category
of finite-dimensional rational vector spaces: its presheaf is the representable presheaf of
`M₂(ℚ)`, and its endomorphisms in the ind-completion correspond to the linear endomorphisms of
`M₂(ℚ)`. -/
theorem yoneda_matrices :
    Nonempty ((Ind.inclusion (FGModuleCat.{0} ℚ)).obj
        (Ind.yoneda.obj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ≅
      yoneda.obj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ∧
    Nonempty (((Ind.yoneda.obj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
          IndCompletion (FGModuleCat.{0} ℚ)) ⟶
        Ind.yoneda.obj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ≃
      (Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) :=
  ⟨⟨Ind.yonedaCompInclusion.app _⟩,
    ⟨Ind.yoneda.fullyFaithful.homEquiv.symm.trans
      ((ModuleCat.isFG ℚ).fullyFaithfulι.homEquiv.trans ModuleCat.homEquiv)⟩⟩

/-- Under an equivalence of the category of rational vector spaces with the ind-completion of
the finite-dimensional ones, the space `M₂(ℚ)` corresponds to its representable ind-object. -/
theorem exists_equivalence_matrices :
    ∃ E : ModuleCat.{0} ℚ ≌ IndCompletion (FGModuleCat.{0} ℚ),
      Nonempty (E.functor.obj (ModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ≅
        Ind.yoneda.obj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) := by
  obtain ⟨E, ⟨e⟩⟩ := exists_equivalence_moduleCat
  exact ⟨E, ⟨e.app (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))⟩⟩

end Matrices

section Nat

/-- The ordered set `ℕ` does not have the colimits of filtered diagrams: the sequence
`0 → 1 → 2 → ⋯` has no colimit, as no natural number is above all others. -/
theorem not_hasFilteredColimits_nat : ¬ HasFilteredColimits ℕ := by
  intro h
  have := h.HasColimitsOfShape ℕ
  have h1 : colimit (𝟭 ℕ) + 1 ≤ colimit (𝟭 ℕ) := leOfHom (colimit.ι (𝟭 ℕ) (colimit (𝟭 ℕ) + 1))
  omega

/-- **The ordered set `ℕ`.**  The ind-completion of `ℕ` has the colimits of filtered diagrams,
and `ℕ` has not: the ind-completion is not `ℕ` itself. -/
theorem hasFilteredColimits_nat :
    HasFilteredColimits (IndCompletion ℕ) ∧ ¬ HasFilteredColimits ℕ :=
  ⟨inferInstance, not_hasFilteredColimits_nat⟩

/-- The colimit of the sequence `0 → 1 → 2 → ⋯` in the ind-completion of `ℕ` is not an object of
`ℕ`. -/
theorem isEmpty_iso_colimit_nat (n : ℕ) :
    IsEmpty ((Ind.yoneda.obj n : IndCompletion ℕ) ≅ colimit (𝟭 ℕ ⋙ Ind.yoneda)) := by
  refine ⟨fun e => ?_⟩
  have h1 : n + 1 ≤ n := leOfHom (Ind.yoneda.fullyFaithful.preimage
    (colimit.ι (𝟭 ℕ ⋙ Ind.yoneda) (n + 1) ≫ e.inv))
  omega

end Nat

section Presheaves

/-- **Not every presheaf is an ind-object.**  The ind-completion of the empty category is empty:
a filtered diagram has an object.  The empty category has a presheaf, the empty one. -/
theorem isEmpty_indCompletion_empty : IsEmpty (IndCompletion (Discrete PEmpty.{1})) :=
  ⟨fun X => (X.presentation.F.obj (IsFiltered.nonempty (C := X.presentation.I)).some).as.elim⟩

/-- **Non-example.**  On the category with one object, the presheaf with no elements is not an
ind-object: it is not the presheaf under any object of the ind-completion. -/
theorem isEmpty_iso_empty_presheaf (X : IndCompletion (Discrete PUnit.{1})) :
    IsEmpty ((Ind.inclusion (Discrete PUnit.{1})).obj X ≅
      (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj PEmpty.{1}) := by
  refine ⟨fun e => ?_⟩
  have i : X.presentation.I := (IsFiltered.nonempty (C := X.presentation.I)).some
  exact PEmpty.elim ((X.presentation.ι.app i ≫ e.hom).app (op (X.presentation.F.obj i))
    (𝟙 (X.presentation.F.obj i)))

end Presheaves

end CategoryTheory.IndCompletionSanity
