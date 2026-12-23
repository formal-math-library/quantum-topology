/-
The value of the pieces of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkFields
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.DefectTQFT.FRS.BulkLoop

/-!
# The algebra of the pieces of a cap

At a pole of a cut the loop starts at a pair to the right of the lines of `U` and `V`.  Its left
leg passes over the line of `V` into the field, and its two sides are joined to the exit by a
vertex and two edges.  For a bulk field this is the central morphism of the field.

## Main results

* `DefectTQFT.FRS.whiskerLeft_vertex_pairings`: a vertex and two edges multiply.
* `DefectTQFT.FRS.capFragment_eq`: the algebra.
* `DefectTQFT.bareField_eq_bulkFieldsEquivCentral`: the central morphism of a bulk field.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT.FrobeniusNetwork (copairing pairing bareField)

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A U V : C}
  [FrobeniusObj A]

/-- The central morphism of a bulk field is the field with the unit in the middle. -/
theorem bareField_eq_bulkFieldsEquivCentral (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    (φ : bulkFields k A U V) :
    (bulkFieldsEquivCentral k U V φ).1 = bareField A φ.1 := by
  show ((ρ_ U).inv ≫ U ◁ η[A]) ▷ V ≫ φ.1 = _
  rw [bareField]
  monoidal

namespace FRS

omit [BraidedCategory C] in
/-- A vertex and two edges multiply. -/
theorem whiskerLeft_vertex_pairings (A : C) [FrobeniusObj A] :
    A ◁ vertexMorphism A ▷ A ⊗≫ edgeMorphism A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ edgeMorphism A ⊗≫ 𝟙 A =
      (𝟙 _ : A ⊗ (𝟙_ C ⊗ A) ⟶ _) ⊗≫ μ[A] ⊗≫ 𝟙 A := by
  show A ◁ FrobeniusNetwork.tripod A ▷ A ⊗≫ FrobeniusNetwork.pairing A ▷ (A ⊗ A ⊗ A) ⊗≫
    A ◁ FrobeniusNetwork.pairing A ⊗≫ 𝟙 A = _
  rw [FrobeniusNetwork.tripod]
  calc _ = 𝟙 _ ⊗≫ A ◁ FrobeniusNetwork.copairing A ▷ A ⊗≫ ((A ⊗ A) ◁ (Δ[A] ▷ A) ≫
          FrobeniusNetwork.pairing A ▷ ((A ⊗ A) ⊗ A)) ⊗≫
          A ◁ FrobeniusNetwork.pairing A ⊗≫ 𝟙 A := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ FrobeniusNetwork.copairing A ≫ (α_ A A A).inv ≫
          FrobeniusNetwork.pairing A ▷ A) ▷ A ⊗≫
          Δ[A] ▷ A ⊗≫ A ◁ FrobeniusNetwork.pairing A ⊗≫ 𝟙 A := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ FrobeniusNetwork.pairing A) ⊗≫ 𝟙 A := by
        rw [FrobeniusNetwork.whiskerLeft_copairing_pairing]
        monoidal
    _ = _ := by
        rw [FrobeniusNetwork.comul_whiskerRight_pairing]
        monoidal

/-- **The algebra of the pieces of a cap.** -/
theorem capFragment_eq (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (f : (U ⊗ A) ⊗ V ⟶ A)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f) :
    (𝟙 (U ⊗ V) : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ V ◁ copairing A ⊗≫ U ◁ (β_ A V).inv ▷ A ⊗≫
      ((α_ U A V).inv ≫ f) ▷ A ⊗≫ A ◁ vertexMorphism A ▷ A ⊗≫
      edgeMorphism A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ edgeMorphism A ⊗≫ 𝟙 A = bareField A f := by
  have hr' : f ▷ A ≫ μ[A] = (α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (β_ A V).inv ≫
      (α_ (U ⊗ A) A V).inv ≫ ((α_ U A A).hom ≫ U ◁ μ[A]) ▷ V ≫ f := by
    simpa [BimoduleStructure.induce, BimoduleStructure.induceLeft, BimoduleStructure.induceRight,
      BimoduleStructure.self, crossLeftwards] using hr
  have hcop : copairing A ≫ μ[A] = η[A] := by
    rw [copairing, Category.assoc, hμΔ, Category.comp_id]
  have hb : V ◁ copairing A = (ρ_ V).hom ≫ (λ_ V).inv ≫ copairing A ▷ V ≫ (α_ A A V).hom ≫
      A ◁ (β_ A V).hom ≫ (α_ A V A).inv ≫ (β_ A V).hom ▷ A ≫ (α_ V A A).hom := by
    have h := BraidedCategory.braiding_naturality_left (copairing A) V
    rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
    simpa using ((ρ_ V).hom ≫ (λ_ V).inv) ≫= h.symm
  calc _ = 𝟙 _ ⊗≫ U ◁ V ◁ copairing A ⊗≫ U ◁ (β_ A V).inv ▷ A ⊗≫
        ((α_ U A V).inv ≫ f) ▷ A ⊗≫ (A ◁ vertexMorphism A ▷ A ⊗≫
          edgeMorphism A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ edgeMorphism A ⊗≫ 𝟙 A) := by monoidal
    _ = 𝟙 _ ⊗≫ U ◁ copairing A ▷ V ⊗≫ U ◁ A ◁ (β_ A V).hom ⊗≫
        U ◁ ((β_ A V).hom ≫ (β_ A V).inv) ▷ A ⊗≫ (f ▷ A ≫ μ[A]) ⊗≫ 𝟙 A := by
        rw [whiskerLeft_vertex_pairings, hb]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ copairing A ▷ V ⊗≫
        U ◁ A ◁ (β_ A V).hom ⊗≫ U ◁ A ◁ (β_ A V).inv ⊗≫ U ◁ μ[A] ▷ V ⊗≫ f ⊗≫ 𝟙 A := by
        rw [Iso.hom_inv_id, hr']
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ copairing A ▷ V ⊗≫
        U ◁ A ◁ ((β_ A V).hom ≫ (β_ A V).inv) ⊗≫ U ◁ μ[A] ▷ V ⊗≫ f ⊗≫ 𝟙 A := by monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (copairing A ≫ μ[A]) ▷ V ⊗≫ f ⊗≫ 𝟙 A := by
        rw [Iso.hom_inv_id]
        monoidal
    _ = _ := by
        rw [hcop, bareField]
        monoidal

end FRS

end DefectTQFT

end
