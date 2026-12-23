/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.ConformalNets.EqualCategories
import Canon.Lemmas.FieldTheoryResults.ConcreteTwoCategory.FullMonoidalSubobject
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Operations
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart

/-!
# The 3-category of conformal nets with injective defects

A defect is asked to be injective on genuinely bicoloured intervals. The defects that are injective
on the white and the black intervals too are, with all sectors between them, a dicategory object in
symmetric monoidal categories, with the operations and coherence cells of the dicategory object of
all defects.

## Main results

* `FieldTheoryResults.ConformalNets.Defect.exists_fullPart_isFullyIsotonic`: these defects are the 1-cells of
  a full part.
* `FieldTheoryResults.ConformalNets.Defect.exists_dicategory_isFullyIsotonic`: they form a dicategory object.
-/

universe u v

open CategoryTheory StatementNotions.ConformalNets

namespace FieldTheoryResults

open ConcreteTwoCategory Dicategory

/-- A full subobject of an equal object. -/
theorem ConcreteTwoCategory.FullSubobject.exists_of_eq {K : ConcreteTwoCategory.{u, v}}
    {X Y : K.Obj} (h : X = Y) (S : FullSubobject Y) (hS : S.prop.IsClosedUnderIsomorphisms) :
    ∃ S' : FullSubobject X, S'.prop.IsClosedUnderIsomorphisms ∧
      ∀ x y, HEq x y → (S'.prop x ↔ S.prop y) := by
  subst h
  exact ⟨S, hS, fun x y e => by rw [eq_of_heq e]⟩

namespace ConformalNets

/-- The defects with all maps injective. -/
def isotonicDefects : ObjectProperty DefectObj := fun X => X.defect.net.IsFullyIsotonic

/-- The sectors between defects with all maps injective. -/
def isotonicSectors : ObjectProperty SectorObj := fun H =>
  H.upper.net.IsFullyIsotonic ∧ H.lower.net.IsFullyIsotonic

/-- Defects with all maps injective are closed under tensor products. -/
theorem isMonoidal_isotonicDefects (O : Operations) (T : SpatialTensor) :
    letI := T.monoidalDefect
    isotonicDefects.IsMonoidal := by
  obtain ⟨h, -, h', -⟩ := fullyIsotonic_defects_closed O T
  let := T.monoidalDefect
  exact { prop_unit := h _, prop_tensor := h' }

/-- Sectors between defects with all maps injective are closed under tensor products. -/
theorem isMonoidal_isotonicSectors (O : Operations) (T : SpatialTensor) :
    letI := T.monoidalSector
    isotonicSectors.IsMonoidal := by
  obtain ⟨h, -, h', -⟩ := fullyIsotonic_defects_closed O T
  let := T.monoidalSector
  exact { prop_unit := ⟨h _, h _⟩
          prop_tensor := fun H K hH hK => ⟨h' _ _ hH.1 hK.1, h' _ _ hH.2 hK.2⟩ }

variable {O : Operations} {T : SpatialTensor} {C : Dicategory smc.{1, 0}}

/-- The defects with all maps injective, also those of white and of black intervals, are the
1-cells of a full part of the dicategory object of conformal nets. -/
theorem Defect.exists_fullPart_isFullyIsotonic (hT : HasNetTensorCells T C.toCells)
    (hO : IsNetsDicategory O C.toTransformations) : ∃ P : FullPart C.toOperations,
      ∀ {A B : FiniteNet} (D : Defect A B) x, HEq x (⟨A, B, D⟩ : DefectObj) →
        (P.one.prop x ↔ D.net.IsFullyIsotonic) := by
  obtain ⟨hi, hc, -, hm, -⟩ := fullyIsotonic_defects_closed O T
  let := T.monoidalDefect
  let := T.symmetricDefect
  have := isMonoidal_isotonicDefects O T
  obtain ⟨S₁, hS₁, h₁⟩ := FullSubobject.exists_of_eq hT.eq.1.2.1
    (fullMonoidalSubobject isotonicDefects) ⟨fun e => hm e.hom⟩
  let := T.monoidalSector
  let := T.symmetricSector
  have := isMonoidal_isotonicSectors O T
  obtain ⟨S₂, -, h₂⟩ := FullSubobject.exists_of_eq hT.eq.1.2.2
    (fullMonoidalSubobject isotonicSectors) ⟨fun e h =>
      ⟨hm (SectorObj.upperFunctor.map e.hom) h.1, hm (SectorObj.lowerFunctor.map e.hom) h.2⟩⟩
  have h := hO.operations
  have k₁ (X : DefectObj) : S₁.prop ((defectCell h.cells).obj X) ↔ X.defect.net.IsFullyIsotonic :=
    h₁ _ _ (functorOfEq_obj_heq _ X)
  have k₂ (H : SectorObj) : S₂.prop ((sectorCell h.cells).obj H) ↔ isotonicSectors H :=
    h₂ _ _ (functorOfEq_obj_heq _ H)
  have b₀ := bijective_functorOfEq_obj h.cells.eq.1.1
  have b₁ := (bijective_functorOfEq_obj h.cells.eq.1.2.1).2
  refine ⟨{ one := S₁, two := S₂, two_iff := ?_, isClosed := hS₁, id₁ := ?_, hcomp := ?_ },
    fun D x => h₁ x _⟩
  · intro x
    obtain ⟨⟨A, B, D, E, H⟩, rfl⟩ := (bijective_functorOfEq_obj h.cells.eq.1.2.2).2 x
    exact (k₂ _).trans (((k₁ ⟨A, B, D⟩).symm.trans
      (iff_of_eq (congrArg S₁.prop (src_sectorCell h.cells H).symm))).and
        ((k₁ ⟨A, B, E⟩).symm.trans
          (iff_of_eq (congrArg S₁.prop (tgt_sectorCell h.cells H).symm))))
  · intro a
    obtain ⟨A, rfl⟩ := b₀.2 a
    exact (congrArg S₁.prop (idCell₁_netCell h A)).mpr ((k₁ ⟨A, A, _⟩).2 (hi A))
  · intro x y e hx hy
    obtain ⟨⟨A, B, D⟩, rfl⟩ := b₁ x
    obtain ⟨⟨B', N, E⟩, rfl⟩ := b₁ y
    obtain rfl : B = B' :=
      b₀.1 ((tgt_defectCell h.cells D).symm.trans (e.trans (src_defectCell h.cells E)))
    exact (congrArg S₁.prop (compH_defectCell h D E e)).mpr
      ((k₁ ⟨A, N, O.comp D E⟩).2 (hc D E ((k₁ ⟨A, B, D⟩).1 hx) ((k₁ ⟨B, N, E⟩).1 hy)))

/-- **The defects with all maps injective form a symmetric monoidal 3-category**: in each dicategory
object of finite conformal nets, defects and sectors, the defects that are injective also on white
and on black intervals, with all sectors between them, are a dicategory object in symmetric monoidal
categories, with the same operations and coherence cells. -/
theorem Defect.exists_dicategory_isFullyIsotonic (hT : HasNetTensorCells T C.toCells)
    (hO : IsNetsDicategory O C.toTransformations) :
    ∃ (P : FullPart C.toOperations) (C' : Dicategory smc.{1, 0}),
      C'.toTransformations = P.transformations ∧
        ∀ {A B : FiniteNet} (D : Defect A B) x, HEq x (⟨A, B, D⟩ : DefectObj) →
          (P.one.prop x ↔ D.net.IsFullyIsotonic) :=
  (exists_fullPart_isFullyIsotonic hT hO).imp fun P h => ⟨P.dicategory, rfl, h⟩

end ConformalNets

end FieldTheoryResults
