/-
The constructed crossing and braiding on the centre of a non-singular graded category.
-/
import Canon.Lemmas.DefectTQFT.GCentre.CrossingLimit

/-!
# The centre of a non-singular graded category

A pivotal graded category in which idempotents split and every degree has an object with invertible
left dimension has the crossing and the braiding of Turaev and Virelizier on its centre
(`DefectTQFT.GCentre.exists_isGCentreConstruction_of_nonempty`).
-/

universe w w' v u

noncomputable section

namespace DefectTQFT.GCentre

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] {γ : Grading G C}

omit [MonoidalLinear k C] in
/-- The dual of an object of degree `g⁻¹` with invertible left dimension is an anchor of
degree `g`. -/
theorem nonempty_anchor (hend : Function.Bijective (algebraMap k (End (𝟙_ C)))) {g : G}
    (V : DimensionedObject γ g⁻¹) : Nonempty (Anchor k γ g) := by
  obtain ⟨d, hd, hdim⟩ := exists_dim_eq (k := k) hend V.1 V.2.2
  let := PivotalCategoryB.leftDualPairing V.1
  refine ⟨{
    V := (V.1ᘁ : C)
    V' := V.1
    mem := by simpa using dual_mem V.2.1
    pair := inferInstance
    pair' := inferInstance
    d := d
    d_ne_zero := hd
    loop := ?_ }⟩
  rw [← hdim, ← rcoev_lev, Pivotal.rightTrace, id_whiskerRight, Category.id_comp]
  rfl

/-- **The construction of Turaev and Virelizier.** The centre of a pivotal graded category in which
idempotents split and every degree has an object with invertible left dimension has the constructed
crossing and braiding. -/
theorem exists_isGCentreConstruction_of_nonempty [IsIdempotentComplete C]
    (hend : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hne : ∀ g, Nonempty (DimensionedObject γ g)) :
    ∃ S : BraidedGCrossed k G γ.GCentre, IsGCentreConstruction γ S := by
  have a : ∀ g, Nonempty (Anchor k γ g) := fun g => nonempty_anchor hend (hne g⁻¹).some
  exact ⟨_, isGCentreConstruction (fun g => (a g).some)
    (fun g A => Crossing.ofAnchor (a g).some A) hend hne⟩

end DefectTQFT.GCentre
