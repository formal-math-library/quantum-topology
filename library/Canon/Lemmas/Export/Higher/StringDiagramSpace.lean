import Canon.Export.Higher.StringDiagram
import Canon.Lemmas.CobordismGeneral.Nerves.CategoricalPullback
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# The space of strings is a Segal space in two directions

The space of strings of string-diagram data is a Segal space in its second direction, by the Segal
condition on the data, and a complete one in its third, which is Rezk's classification diagram of
the category of strings.  Its components are the isomorphism classes of chains.

## Main definitions

* `Export.StringDiagram.isoNerveIso`
* `Export.StringDiagram.π₀SpaceEquiv`

## Main results

* `Export.StringDiagram.isSegalSpace_slice_one`
* `Export.StringDiagram.isSegalSpace_slice_two`
* `Export.StringDiagram.isCompleteSegalSpace_slice_two`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismGeneral.Nerves

namespace Export

/-- The nerves of the groupoids of chains of a fixed length in a simplicial category with the Segal
condition form a Segal space. -/
theorem isSegalSpace_chainGroupoidNerve (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u})
    (hC : ∀ m n, (segalFunctor C m n).IsEquivalence) (c : SimplexCategory) :
    IsSegalSpace (C.prod' ((Functor.const _).obj (op c)) ⋙ chainGroupoidNerve) := by
  refine ⟨fun n ↦ kanComplex_nerve_of_groupoid (Core (ComposableArrows (C.obj (op ⦋n⦌)) c.len)),
    fun m n ↦ ?_⟩
  exact (((isEquivalence_comparison_iff_isGlueSquare (subinterval_last_eq_zero C m n)).1
    (hC m n)).core_whiskeringRight (Fin (c.len + 1))).isHomotopyPullback_nerveMap

/-- The components of the nerve of the groupoid of objects of a category are the isomorphism classes
of objects. -/
def π₀NerveCoreEquiv (D : Type u) [Category.{u} D] :
    SSet.π₀ (nerve (Core D)) ≃ Quotient (isIsomorphicSetoid D) where
  toFun := SSet.π₀.lift (fun z ↦ Quotient.mk _ (nerveEquiv z).of) fun _ _ e ↦
    Quotient.sound ⟨(nerve.homEquiv e).iso⟩
  invFun := Quotient.lift (fun x ↦ SSet.π₀.mk (nerveEquiv.symm ⟨x⟩)) fun x y ⟨i⟩ ↦
    SSet.π₀.sound (nerve.edgeMk (show Core.mk x ⟶ Core.mk y from ⟨i⟩))
  left_inv z := by
    induction z with
    | mk z => exact congrArg SSet.π₀.mk (nerveEquiv.symm_apply_apply z)
  right_inv x := by
    induction x using Quotient.ind with
    | _ x => exact congrArg (fun y : Core D ↦ Quotient.mk _ y.of) (nerveEquiv.apply_symm_apply _)

namespace StringDiagram

variable (P : StringDiagram.{u}) (k : Fin 3 → SimplexCategory)

/-- The space of strings is a Segal space in the direction of strings. -/
theorem isSegalSpace_slice_one : IsSegalSpace (P.space.slice 1 k) :=
  (isSegalSpace_chainGroupoidNerve _ (P.isEquivalence_segalFunctor (op (k 0))) (k 2)).of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- In the direction of chains the space of strings is the classification diagram of a category. -/
def isoNerveIso : isoNerve (P.diagram.obj (op (k 0), op (k 1))) ≅ P.space.slice 2 k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {c c'} f ↦
    (Category.comp_id _).trans ((congrArg (fun F ↦ chainGroupoidNerve.map
      (X := (P.diagram.obj (op (k 0), op (k 1)), c)) (Y := (P.diagram.obj (op (k 0), op (k 1)), c'))
      (F, f)) (P.diagram.map_id _).symm).trans (Category.id_comp _).symm)

/-- The space of strings is a Segal space in the direction of chains. -/
theorem isSegalSpace_slice_two : IsSegalSpace (P.space.slice 2 k) :=
  (CobordismProgram.HalfDualizableTarget.isSegalSpace_classification _).of_iso (P.isoNerveIso k)

/-- In the direction of chains the space of strings is complete. -/
theorem isCompleteSegalSpace_slice_two (P : StringDiagram.{0}) :
    IsCompleteSegalSpace (P.space.slice 2 k) :=
  .of_iso (P.isoNerveIso k)
    (CobordismProgram.HalfDualizableTarget.isCompleteSegalSpace_classification _)

/-- The components of the space of strings at `([a], [b], [c])` are the isomorphism classes of
chains of length `c` of strings. -/
def π₀SpaceEquiv : SSet.π₀ (P.space.obj (op k)) ≃ Quotient (isIsomorphicSetoid
    (ComposableArrows (P.diagram.obj (op (k 0), op (k 1))) (k 2).len)) :=
  π₀NerveCoreEquiv _

end StringDiagram

end Export
