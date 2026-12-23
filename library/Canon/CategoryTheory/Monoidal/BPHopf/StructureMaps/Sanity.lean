/-
Tests for BP Hopf algebras with given structure morphisms.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Canon.Lemmas.CategoryTheory.BPHopf.RelationModels

/-!
# Tests for BP Hopf algebras with given structure morphisms

The generator of the free category has the generating words as structure morphisms and has not
the identity as ribbon morphism, the unit as integral element or the counit as integral form; the
eight morphisms determine the copairing and both inverses.
-/

namespace CategoryTheory.BPHopfObjStructureMapsTests

universe v u

open MonoidalCategory PROB PROB.Presented FreeBPHopfCat
open scoped MonObj ComonObj HopfObj

/-- The generator has the generating words as its structure morphisms. -/
theorem free_hasStructureMaps :
    bpHopfObj.HasStructureMaps (homMk μw) (homMk ηw) (homMk Δw) (homMk εw) (homMk Sw) (homMk vw)
      (homMk lamw) (homMk Lamw) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The identity cannot stand for the ribbon morphism. -/
theorem free_not_id_ribbon :
    ¬ bpHopfObj.HasStructureMaps (homMk μw) (homMk ηw) (homMk Δw) (homMk εw) (homMk Sw)
      (𝟙 gen) (homMk lamw) (homMk Lamw) := fun h => by
  obtain ⟨a, e, e'⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 (show (homMk vw : gen ⟶ gen) = homMk iw from h.2.2.2.2.2.1)) [0] [0]).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

/-- The unit cannot stand for the integral element. -/
theorem free_not_unit_cointegral :
    ¬ bpHopfObj.HasStructureMaps (homMk μw) (homMk ηw) (homMk Δw) (homMk εw) (homMk Sw) (homMk vw)
      (homMk lamw) (homMk ηw) := fun h => by
  obtain ⟨-, e⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 h.2.2.2.2.2.2.2) [] [1]).1 ⟨rfl, 1, rfl⟩
  simp at e

/-- The counit cannot stand for the integral form. -/
theorem free_not_counit_integral :
    ¬ bpHopfObj.HasStructureMaps (homMk μw) (homMk ηw) (homMk Δw) (homMk εw) (homMk Sw) (homMk vw)
      (homMk εw) (homMk Lamw) := fun h => by
  obtain ⟨-, e⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 h.2.2.2.2.2.2.1) [1] []).2 ⟨rfl, 1, rfl⟩
  simp at e

/-- The antipode cannot be the counit followed by the unit. -/
theorem free_not_antipode_counit_unit :
    ¬ bpHopfObj.HasStructureMaps (homMk μw) (homMk ηw) (homMk Δw) (homMk εw)
      (homMk (εw.comp ηw)) (homMk vw) (homMk lamw) (homMk Lamw) := fun h => by
  obtain ⟨Z, -, -, e⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 h.2.2.2.2.1) [1] [1]).1 ⟨1, rfl, rfl⟩
  simp at e

/-- The integral element cannot stand for the unit. -/
theorem free_not_cointegral_unit :
    ¬ bpHopfObj.HasStructureMaps (homMk μw) (homMk Lamw) (homMk Δw) (homMk εw) (homMk Sw) (homMk vw)
      (homMk lamw) (homMk Lamw) := fun h => by
  obtain ⟨-, e⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 h.2.1) [] [1]).2 ⟨rfl, 1, rfl⟩
  simp at e

/-- The integral form cannot stand for the counit. -/
theorem free_not_integral_counit :
    ¬ bpHopfObj.HasStructureMaps (homMk μw) (homMk ηw) (homMk Δw) (homMk lamw) (homMk Sw) (homMk vw)
      (homMk lamw) (homMk Lamw) := fun h => by
  obtain ⟨-, e⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 h.2.2.2.1) [1] []).1 ⟨rfl, 1, rfl⟩
  simp at e

/-- A copy beside the unit cannot stand for the comultiplication. -/
theorem free_not_unit_comul :
    ¬ bpHopfObj.HasStructureMaps (homMk μw) (homMk ηw) (homMk (iw.tensor ηw)) (homMk εw)
      (homMk Sw) (homMk vw) (homMk lamw) (homMk Lamw) := fun h => by
  obtain ⟨a, e, e'⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 h.2.2.1) [1] [1, 0]).2
    ⟨[1], [], [1], [0], rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  obtain ⟨e₁, e₂⟩ := e'
  exact absurd (e₁.trans e₂.symm) (by decide)

/-- The projection to a factor cannot stand for the product. -/
theorem free_not_projection_mul :
    ¬ bpHopfObj.HasStructureMaps (homMk (iw.tensor εw)) (homMk ηw) (homMk Δw) (homMk εw)
      (homMk Sw) (homMk vw) (homMk lamw) (homMk Lamw) := fun h => by
  obtain ⟨a, b, e, e'⟩ := (Word.eval_congr involutionRel_length involutionRel_relation
    (homMk_eq_iff.1 h.1) [1, 1] [1]).2
    ⟨[1], [1], [1], [], rfl, rfl, ⟨rfl, rfl⟩, rfl, 1, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  exact absurd e' (by decide)

/-- Two BP Hopf algebras with the same eight structure morphisms have the same inverse ribbon
morphism, inverse antipode and copairing. -/
theorem hasStructureMaps_determines {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X : C} (H H' : BPHopfObj X) {m : X ⊗ X ⟶ X} {u : 𝟙_ C ⟶ X}
    {d : X ⟶ X ⊗ X} {c : X ⟶ 𝟙_ C} {s r : X ⟶ X} {l : X ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ X}
    (h : H.HasStructureMaps m u d c s r l L) (h' : H'.HasStructureMaps m u d c s r l L) :
    H.ribbon = H'.ribbon ∧ H.antipodeInv = H'.antipodeInv ∧ H.copairing = H'.copairing := by
  have hr : H.ribbon = H'.ribbon := Iso.ext (h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm)
  refine ⟨hr, ?_, ?_⟩
  · have hs : (letI := H.hopf; HopfObj.antipode (X := X)) =
        (letI := H'.hopf; HopfObj.antipode (X := X)) := h.2.2.2.2.1.trans h'.2.2.2.2.1.symm
    have e := H'.antipode_antipodeInv
    rw [← hs] at e
    exact (Category.comp_id _).symm.trans ((H.antipodeInv ≫= e.symm).trans (by
      rw [← Category.assoc, H.antipodeInv_antipode, Category.id_comp]))
  · have hu : (letI := H.hopf; η[X]) = (letI := H'.hopf; η[X]) := h.2.1.trans h'.2.1.symm
    have hd : (letI := H.hopf; Δ[X]) = (letI := H'.hopf; Δ[X]) := h.2.2.1.trans h'.2.2.1.symm
    rw [H.copairing_eq, H'.copairing_eq, hr, hu, hd]

end CategoryTheory.BPHopfObjStructureMapsTests
