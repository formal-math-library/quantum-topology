/-
Duals in the additive envelope of a monoidal preadditive category with duals.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal
import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct

/-!
# Duals in the additive envelope

Let `C` be a monoidal preadditive category in which every object has a right dual. Then every
object of the additive envelope `Mat_ C` has a right dual: the dual of the family `(X i)` is the
family `(X i)ᘁ` of the duals, the coevaluation is the sum over `i` of the coevaluations of the
`X i`, placed at the diagonal index `(i, i)`, and the evaluation is the sum of the evaluations,
taken from the diagonal indices. A family is the direct sum of its members, so this is the
direct sum of the exact pairings of the members.
-/

open CategoryTheory MonoidalCategory
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The one-member family of an object. -/
abbrev single (X : C) : Mat_ C :=
  ⟨PUnit, fun _ => X⟩

omit [MonoidalPreadditive C] in
/-- The evaluation of one-member families, as a monomial and as a comonomial morphism. -/
theorem mono_eq_comono_single {X Y Z : C} (f : X ⊗ Y ⟶ Z) :
    mono (M := tensorObj (single X) (single Y)) (N := single Z) (fun _ => PUnit.unit)
        (fun _ => f) =
      comono (M := tensorObj (single X) (single Y)) (N := single Z)
        (fun _ => (PUnit.unit, PUnit.unit)) fun _ => f := by
  ext p q
  obtain ⟨⟩ := q
  exact (mono_apply_self (M := tensorObj (single X) (single Y)) (N := single Z)
    (fun _ => PUnit.unit) (fun _ => f) p).trans
    (comono_apply_self (M := tensorObj (single X) (single Y)) (N := single Z)
      (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => f) PUnit.unit).symm

/-- The one-member families of an object and of a right dual of it form an exact pairing. -/
@[instance_reducible]
noncomputable def exactPairingSingle (X Y : C) [ExactPairing X Y] :
    ExactPairing (single X) (single Y) where
  coevaluation' := mono (M := unitSingle) (N := tensorObj (single X) (single Y))
    (fun _ => (PUnit.unit, PUnit.unit)) fun _ => η_ X Y
  evaluation' := mono (M := tensorObj (single Y) (single X)) (N := unitSingle)
    (fun _ => PUnit.unit) fun _ => ε_ X Y
  coevaluation_evaluation' := by
    simp only [associator_inv_def, rightUnitor_hom_def, leftUnitor_inv_def, whiskerRight_def,
      whiskerLeft_def, id_eq_mono, tensorHom_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom]
    exact ExactPairing.coevaluation_evaluation X Y
  evaluation_coevaluation' := by
    simp only [associator_hom_def, leftUnitor_hom_def, rightUnitor_inv_def, whiskerRight_def,
      whiskerLeft_def, id_eq_mono, tensorHom_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom]
    exact ExactPairing.evaluation_coevaluation X Y

variable [RightRigidCategory C]

/-- The family of the right duals of the members of a family. -/
abbrev dual (M : Mat_ C) : Mat_ C :=
  ⟨M.ι, fun i => (M.X i)ᘁ⟩

/-- A family and the family of the duals of its members form an exact pairing, the direct sum
of the exact pairings of the members. -/
@[instance_reducible]
noncomputable def exactPairing (M : Mat_ C) : ExactPairing M (dual M) :=
  letI : ∀ i : M.ι, ExactPairing (single (M.X i)) (single (M.X i)ᘁ) := fun i =>
    exactPairingSingle (M.X i) (M.X i)ᘁ
  exactPairingOfDecomposition (Z := fun i : M.ι => single (M.X i))
    (W := fun i : M.ι => single (M.X i)ᘁ) (memberIncl M) (memberProj M) (memberIncl (dual M)) (memberProj (dual M))
    (memberIncl_memberProj M) (fun _ _ h => memberIncl_memberProj_of_ne M h) (sum_memberProj_memberIncl M) (memberIncl_memberProj (dual M))
    (fun _ _ h => memberIncl_memberProj_of_ne (dual M) h) (sum_memberProj_memberIncl (dual M))

noncomputable instance : RightRigidCategory (Mat_ C) where
  rightDual M := { rightDual := dual M, exact := exactPairing M }

/-- The coevaluation of a family is the sum of the coevaluations of its members at the diagonal
indices. -/
theorem coevaluation_eq_sum (M : Mat_ C) :
    η_ M (Mᘁ) = ∑ i : M.ι, mono (M := unitSingle) (N := tensorObj M (dual M))
      (fun _ => (i, i)) fun _ => η_ (M.X i) (M.X i)ᘁ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change mono (M := unitSingle) (N := tensorObj (single (M.X i)) (single (M.X i)ᘁ))
      (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => η_ (M.X i) (M.X i)ᘁ) ≫
    tensorHom (memberIncl M i) (𝟙 (single (M.X i)ᘁ)) ≫ tensorHom (𝟙 M) (memberIncl (dual M) i) = _
  simp only [memberIncl, id_eq_mono, tensorHom_mono, mono_comp_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp

/-- The evaluation of a family is the sum of the evaluations of its members from the diagonal
indices. -/
theorem evaluation_eq_sum (M : Mat_ C) :
    ε_ M (Mᘁ) = ∑ i : M.ι, comono (M := tensorObj (dual M) M) (N := unitSingle)
      (fun _ => (i, i)) fun _ => ε_ (M.X i) (M.X i)ᘁ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change tensorHom (memberProj (dual M) i) (𝟙 M) ≫ tensorHom (𝟙 (single (M.X i)ᘁ)) (memberProj M i) ≫
    mono (M := tensorObj (single (M.X i)ᘁ) (single (M.X i))) (N := unitSingle)
      (fun _ => PUnit.unit) (fun _ => ε_ (M.X i) (M.X i)ᘁ) = _
  rw [mono_eq_comono_single]
  simp only [memberProj, id_eq_comono, tensorHom_comono, comono_comp_comono]
  refine comono_congr fun p => ⟨rfl, ?_⟩
  simp

/-- The coevaluation of a family at a diagonal index is the coevaluation of the member. -/
theorem coevaluation_apply_self (M : Mat_ C) (i : M.ι) :
    (η_ M (Mᘁ) : 𝟙_ (Mat_ C) ⟶ M ⊗ (Mᘁ : Mat_ C)) PUnit.unit (i, i) = η_ (M.X i) (M.X i)ᘁ := by
  rw [coevaluation_eq_sum, finsetSum_apply, Finset.sum_eq_single i]
  · exact mono_apply_self (M := unitSingle) (N := tensorObj M (dual M)) (fun _ => (i, i))
      (fun _ => η_ (M.X i) (M.X i)ᘁ) PUnit.unit
  · intro j _ hj
    exact mono_apply_of_ne (M := unitSingle) (N := tensorObj M (dual M)) _ _
      (fun h => hj (Prod.mk.inj h).1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coevaluation of a family vanishes off the diagonal indices. -/
theorem coevaluation_apply_of_ne (M : Mat_ C) {i j : M.ι} (h : i ≠ j) :
    (η_ M (Mᘁ) : 𝟙_ (Mat_ C) ⟶ M ⊗ (Mᘁ : Mat_ C)) PUnit.unit (i, j) = 0 := by
  rw [coevaluation_eq_sum, finsetSum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  exact mono_apply_of_ne (M := unitSingle) (N := tensorObj M (dual M)) _ _
    (fun h' => h ((Prod.mk.inj h').1.symm.trans (Prod.mk.inj h').2))

/-- The evaluation of a family at a diagonal index is the evaluation of the member. -/
theorem evaluation_apply_self (M : Mat_ C) (i : M.ι) :
    (ε_ M (Mᘁ) : (Mᘁ : Mat_ C) ⊗ M ⟶ 𝟙_ (Mat_ C)) (i, i) PUnit.unit = ε_ (M.X i) (M.X i)ᘁ := by
  rw [evaluation_eq_sum, finsetSum_apply, Finset.sum_eq_single i]
  · exact comono_apply_self (M := tensorObj (dual M) M) (N := unitSingle) (fun _ => (i, i))
      (fun _ => ε_ (M.X i) (M.X i)ᘁ) PUnit.unit
  · intro j _ hj
    exact comono_apply_of_ne (M := tensorObj (dual M) M) (N := unitSingle) _ _
      (fun h => hj (Prod.mk.inj h).1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The evaluation of a family vanishes off the diagonal indices. -/
theorem evaluation_apply_of_ne (M : Mat_ C) {i j : M.ι} (h : i ≠ j) :
    (ε_ M (Mᘁ) : (Mᘁ : Mat_ C) ⊗ M ⟶ 𝟙_ (Mat_ C)) (i, j) PUnit.unit = 0 := by
  rw [evaluation_eq_sum, finsetSum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  exact comono_apply_of_ne (M := tensorObj (dual M) M) (N := unitSingle) _ _
    (fun h' => h ((Prod.mk.inj h').1.symm.trans (Prod.mk.inj h').2))

end CategoryTheory.Mat_
