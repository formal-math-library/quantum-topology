import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Idempotents of supported coherent sheaves split up to homotopy

A full subcategory closed under retracts keeps split idempotents in its homotopy category.  The
homotopy category of quasi-coherent sheaves over a field of characteristic zero is pretriangulated
with small coproducts, so its idempotents split, and so do those of the coherent sheaves with
prescribed singular support.

See more: Stacks Project, Tag 05QW; Lurie, Higher algebra, Lemma 1.2.4.6; Krause, Localization
theory for triangulated categories, arXiv:0806.1324, Remark 4.1.1.

## Main results

* `InfinityCat.isIdempotentComplete_hoFunctor_fullSubcomplex`
* `DerivedGeometry.Prestack.isIdempotentComplete_hoFunctor_supportedCoherent`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The homotopy category of a full subcategory closed under retracts has split idempotents when
the ambient one has. -/
theorem isIdempotentComplete_hoFunctor_fullSubcomplex {X : SSet.{u}} [Quasicategory X]
    [IsIdempotentComplete (hoFunctor.obj X)] {P : Set (X _⦋0⦌)}
    (hP : ∀ {x y : X _⦋0⦌}, Retract (hoObj x) (hoObj y) → y ∈ P → x ∈ P) :
    IsIdempotentComplete (hoFunctor.obj (fullSubcomplex X P : SSet.{u})) := by
  let F := (hoFunctor.map (fullSubcomplex X P).ι).toFunctor
  have : F.Full := full_mapHomotopyCategory_ι P
  have : F.Faithful := faithful_mapHomotopyCategory_ι P
  refine ⟨fun a p hp => ?_⟩
  obtain ⟨y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (F.obj a) (F.map p)
    (by rw [← F.map_comp, hp])
  obtain ⟨c, rfl⟩ : ∃ c, F.obj c = y := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨y⟩⟩ := y
    exact ⟨hoObj ⟨y, (vertex_mem_fullSubcomplex_iff _).2
      (hP (x := y) (y := a.1) ⟨i, r, hir⟩ ((vertex_mem_fullSubcomplex_iff _).1 a.2))⟩, rfl⟩
  refine ⟨c, F.preimage i, F.preimage r, F.map_injective ?_, F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_id, hir]
  · rw [F.map_comp, F.map_preimage, F.map_preimage, hri]

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

/-- **Idempotents of the homotopy category of supported coherent sheaves split.** -/
theorem isIdempotentComplete_hoFunctor_supportedCoherent :
    IsIdempotentComplete (hoFunctor.obj (supportedCoherent Y N : SSet.{u + 1})) := by
  have := quasicategory_qcoh Y
  obtain ⟨_, _, _, _, _, _, -, -, hcop, -⟩ := exists_triangulated_qcohHo (k := k)
  have : Limits.HasCoproductsOfShape ℕ (qcohHo.obj (op Y)) :=
    have := hcop Y
    Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have : IsIdempotentComplete (hoFunctor.obj (QCoh Y : SSet.{u + 1})) :=
    Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
      (C := qcohHo.obj (op Y))
  exact InfinityCat.isIdempotentComplete_hoFunctor_fullSubcomplex fun r hy =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
      (mem_supportedCoherent_of_retract r ((InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy))

end DerivedGeometry.Prestack
