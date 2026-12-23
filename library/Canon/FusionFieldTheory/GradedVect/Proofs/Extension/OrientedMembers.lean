/-
The oriented bordisms as members with rows of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RegularKan
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RowMembers
import Canon.FusionFieldTheory.Proofs.Extension.BoundaryTransport

/-!
# Oriented bordisms as members with rows of curves

The oriented bordisms are Kan complexes at each index. Over one level and at one column they have
no critical points, so their rows are curves and their columns are constant up to weak
equivalence. So boundaries are transported along their pinned columns.

## Main definitions

* `FusionFieldTheory.Extension.orientedMembers`: the bordisms as members with rows of curves.

## Main results

* `FusionFieldTheory.Extension.mem_orientedRegular_column`: no critical points at a column.
* `FusionFieldTheory.Extension.isWeakEquivalence_oriented_column`: degeneracies of columns.
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open HigherBord Canon.Bordism
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Forgetting the last direction inverts the operators of that direction alone. -/
theorem isIso_forgetLast_cellMap (m a : ℕ) {b b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌) :
    IsIso (forgetLast.map (cellMap m (𝟙 ⦋a⦌) θ)) := by
  refine (isIso_prod_iff ..).2 ⟨inferInstanceAs (IsIso (𝟙 _)), ?_⟩
  have : IsIso (forgetLast.map (cellMap m (𝟙 ⦋a⦌) θ)).2.unop := (isIso_pi_iff _).2 fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact inferInstanceAs (IsIso (𝟙 ⦋a⦌))
  exact (isIso_op_iff (forgetLast.map (cellMap m (𝟙 ⦋a⦌) θ)).2.unop).2 this

/-- **Degeneracies of columns** act by weak equivalences on the oriented members. -/
theorem isWeakEquivalence_orientedRegular_cellMap (m a : ℕ) {b b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌) :
    HigherCat.IsWeakEquivalence (orientedRegular.toDiagram.map (cellMap m (𝟙 ⦋a⦌) θ)) :=
  have := isIso_forgetLast_cellMap m a θ
  isWeakEquivalence_orientedRegular_map _

/-- With one cut in the first direction every bordism is without critical points. -/
theorem mem_orientedRegular_column {m b : ℕ} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk m (cellIndex 0 b))).obj L) :
    orientedRegular.Mem z := fun p hp ↦ by
  let k : Fin 2 → ℕ := fun i ↦ (cellIndex 0 b i).len
  let σ : StructuredFamily (fieldStructure (structureClassType 2 (Signs 2))) _ k L.unop := z
  obtain ⟨h₁, h₂⟩ := σ.family.isBordismFamily_total.mem_box p hp 0
  intro w
  obtain ⟨e, he, hw⟩ :=
    σ.family.isBordismFamily_total.submersive p hp 0 0 ⟨h₁.le, h₂.le⟩ w
  exact ⟨e, he, fun j _ ↦ hw j (Fin.zero_le _)⟩

/-- The columns of oriented bordisms as members. -/
def columnMember (m b : ℕ) :
    (fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk m (cellIndex 0 b)) ⟶
      orientedRegular.toDiagram.obj (Local.Index.mk m (cellIndex 0 b)) where
  app _ := ↾fun z ↦ ⟨z, mem_orientedRegular_column z⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- At columns all oriented bordisms are without critical points. -/
theorem isIso_orientedRegular_ι_column (m b : ℕ) :
    IsIso (orientedRegular.ι.app (Local.Index.mk m (cellIndex 0 b))) :=
  ⟨columnMember m b, SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl,
    rfl⟩

/-- **Degeneracies of columns** are weak equivalences on all oriented bordisms. -/
theorem isWeakEquivalence_oriented_column (m : ℕ) {b b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌) :
    HigherCat.IsWeakEquivalence
      ((fieldBord (structureClassType 2 (Signs 2))).map (cellMap m (𝟙 ⦋0⦌) θ)) := by
  have := isIso_orientedRegular_ι_column m b
  have := isIso_orientedRegular_ι_column m b'
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
    (orientedRegular.ι.app (Local.Index.mk m (cellIndex 0 b)))) ?_
  rw [← orientedRegular.ι.naturality]
  exact (isWeakEquivalence_orientedRegular_cellMap m 0 θ).comp (isWeakEquivalence_of_isIso _)

/-- **The oriented members**: all oriented bordisms with their values under a map which is strict
on those over one level. -/
def orientedMembers {M : Local.Diagram 2} {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ M}
    {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ M}
    (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ) (m : ℕ) :
    RowMembers φ m where
  members := fieldBord (structureClassType 2 (Signs 2))
  value := G
  slice := rowCurves m
  slice_map θ := rowCurves_map m θ
  value_row a := (rowCurves_comp_curveCells h m a).symm
  kanComplex a b := Canon.kanComplex_fieldStructure (structureClassType 2 (Signs 2))
    (Bridge.toCanonGamma.obj (Local.Index.mk m (cellIndex a b)).1,
      (Local.Index.mk m (cellIndex a b)).2)
  isWeakEquivalence_column _ := isWeakEquivalence_oriented_column m _

end FusionFieldTheory.Extension
