import Canon.CategoryTheory.Bicategory.Semistrict.PlanarPivotal
import Canon.Lemmas.Bicategory.GradedWords.Matrix
import Canon.Lemmas.Bicategory.GradedWords.Semistrict

/-!
# The planar pivotal structure of the 2-category of words

In the 2-category of words of graded finite sets the dual of a word is a right adjoint of the
word, with the coevaluation as unit and the evaluation as counit.  The duals of words are
strictly involutive and turn concatenations around, and the mate of a 2-morphism under these
adjunctions is the transpose of its matrix.  So the duals form a planar pivotal structure,
which is monoidal for the semistrict monoidal structure of every bicharacter.

## Main definitions and results

* `GradedWords.adjunction f`: the adjunction of a word `f` and its dual.
* `GradedWords.toFun_conjugateEquiv`: the matrix of the mate of a 2-morphism.
* `GradedWords.planar G k`: the planar pivotal structure.
* `GradedWords.planarMonoidal c`: the monoidal planar pivotal structure of a bicharacter `c`.
* `GradedWords.toFun_rightTrace`: the right planar trace of a 2-endomorphism is the trace of its
  matrix.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The adjunction of a word and its dual in the 2-category of words: the unit is the
coevaluation and the counit is the evaluation. -/
def adjunction {a b : Deloop G k} (f : a ⟶ b) :
    Bicategory.Adjunction f (Word.dual (f : Word G k) : b ⟶ a) where
  unit := cup (f : Word G k)
  counit := cap (f : Word G k)
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id]
    exact cup_whiskerRight_comp_whiskerLeft_cap (f : Word G k)
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id, Iso.symm_hom]
    exact whiskerLeft_cup_comp_cap_whiskerRight (f : Word G k)

/-- The matrix of the unit of the adjunction of a word and its dual is the matrix of the
coevaluation. -/
theorem toFun_adjunction_unit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun (adjunction f).unit = cupMat (Word.letters f) :=
  rfl

/-- The matrix of the counit of the adjunction of a word and its dual is the matrix of the
evaluation. -/
theorem toFun_adjunction_counit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun (adjunction f).counit = capMat (Word.letters f) :=
  rfl

/-- The rows of the mate of a 2-morphism under the adjunctions of words and their duals. -/
theorem toFun_conjugateEquiv {a b : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g)
    (y : ↥(Ix (Word.letters g))) :
    Hom.toFun (conjugateEquiv (adjunction g) (adjunction f) α) (dualIx ↑y) =
      ∑ x : ↥(Ix (Word.letters f)), Hom.entry α ↑x ↑y •
        (Pi.single (dualIx (x : List (G × ℕ))) 1 : List (G × ℕ) → k) := by
  rw [conjugateEquiv_apply']
  simp only [Strict.rightUnitor_eqToIso, eqToIso.inv, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, eqToIso.hom]
  simp only [↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp, letters_dual, toFun_whiskerLeft,
    length_dualLetters, toFun_adjunction_unit, toFun_whiskerRight, ↓toFun_vcomp_eqToHom,
    List.length_append, letters_id, List.length_nil, toFun_adjunction_counit, mulMat_row,
    rowMap_mulMat]
  simp only [kronMat_apply, take_dualIx_coe, dualIx_coe_mem_Ix_dualLetters, idMat_row,
    drop_dualIx_coe, cupMat_row, map_sum, length_dualIx_coe, conc_single_single,
    dualIx_coe_append_mem_Ix_append, coe_append_mem_Ix_append, rowMap_single,
    take_dualIx_coe_append, drop_dualIx_coe_append, take_coe_append, toFun_coe_eq_sum α, map_smul,
    drop_coe_append, LinearMap.sum_apply, LinearMap.smul_apply, length_coe_Ix,
    take_dualIx_coe_append_add, capMat_row, drop_dualIx_coe_append_add, conc_ite_left,
    List.length_nil, List.nil_append, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

variable (G k) in
/-- The planar pivotal structure of the 2-category of words: the chosen right adjoint of a word
is its dual, with the coevaluation as unit and the evaluation as counit. -/
def planar : Bicategory.PlanarPivotal (Deloop G k) where
  dual {a b} f := (Word.dual (f : Word G k) : b ⟶ a)
  adj f := adjunction f
  dual_id _ := Word.dual_nil
  dual_comp f g := Word.dual_append f g
  unit_id a := by
    apply hom_ext_row
    simp only [Bicategory.Adjunction.id]
    simp only [Strict.rightUnitor_eqToIso, eqToIso.inv]
    simp only [letters_id, ↓toFun_vcomp_eqToHom, toFun_adjunction_unit, toFun_eqToHom₂]
    simp only [forall_mem_Ix_nil]
    simp only [cupMat_nil_row, mem_Ix_nil, idMat_row]
  counit_id a := by
    apply hom_ext_row
    simp only [Bicategory.Adjunction.id]
    simp only [Category.comp_id, Strict.rightUnitor_eqToIso, eqToIso.hom]
    simp only [letters_id, ↓toFun_eqToHom_vcomp, toFun_adjunction_counit, toFun_eqToHom₂,
      letters_comp, List.append_nil]
    simp only [forall_mem_Ix_nil]
    simp only [capMat_nil_row, mem_Ix_nil, idMat_row]
  unit_comp f g := by
    apply hom_ext_row
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit]
    simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.left'_iso, BicategoricalCoherence.refl_iso, Strict.leftUnitor_eqToIso,
      whiskerLeftIso_hom, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, eqToIso.inv, Category.id_comp,
      whiskerLeft_eqToHom, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.assoc_iso,
      Strict.associator_eqToIso, BicategoricalCoherence.whiskerRight_iso, eqToIso.hom,
      whiskerRightIso_hom, id_whiskerRight, Category.comp_id, eqToHom_trans]
    simp only [letters_id, ↓toFun_vcomp_eqToHom, toFun_adjunction_unit, letters_comp, toFun_vcomp,
      letters_dual, ↓toFun_eqToHom_vcomp, toFun_whiskerLeft, toFun_whiskerRight, List.length_nil,
      List.length_append, length_dualLetters, mulMat_row]
    simp only [forall_mem_Ix_nil]
    rw [cupMat_append_row]
    simp only [cupMat_row, map_sum, coe_append_mem_Ix_append, dualIx_coe_mem_Ix_dualLetters,
      rowMap_single, kronMat_apply, take_coe_append, Finset.coe_mem, idMat_row, drop_coe_append,
      List.take_zero, List.drop_zero, LinearMap.sum_apply, List.length_append, length_coe_Ix,
      length_dualIx_coe, conc_single_single, List.append_assoc]
  counit_comp f g := by
    apply hom_ext_row
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
    simp only [Category.assoc, bicategoricalComp, BicategoricalCoherence.assoc_iso,
      Strict.associator_eqToIso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Iso.symm_hom, eqToIso.inv,
      Category.id_comp, whiskerLeft_eqToHom, eqToHom_trans, BicategoricalCoherence.left_iso,
      Strict.leftUnitor_eqToIso, Category.comp_id]
    simp only [letters_comp, letters_dual, ↓toFun_eqToHom_vcomp, toFun_adjunction_counit,
      toFun_vcomp, letters_id, List.nil_append, toFun_whiskerLeft, length_dualLetters,
      toFun_whiskerRight, List.length_append, List.length_nil, mulMat_row]
    simp only [forall_mem_Ix_append]
    simp only [forall_mem_Ix]
    refine Ix_dualLetters_rec fun b => Ix_dualLetters_rec fun a => ?_
    intro a' b'
    simp only [capMat_append_row, ite_and, kronMat_apply, take_dualIx_coe_append,
      dualIx_coe_mem_Ix_dualLetters, idMat_row, drop_dualIx_coe_append, take_dualIx_coe_append_add,
      take_coe_append, capMat_row, drop_dualIx_coe_append_add, drop_coe_append, Finset.coe_mem,
      conc_ite_left, List.length_nil, conc_single_single, List.nil_append, conc_ite_right,
      length_dualIx_coe, rowMap_ite, dualIx_coe_append_mem_Ix_append, rowMap_single]
  dual_dual f := Word.dual_dual f
  mate_eq {a b f g} α := by
    rw [Equiv.eq_symm_apply]
    apply hom_ext_row
    rw [conjugateEquiv_apply']
    simp only [Strict.rightUnitor_eqToIso, eqToIso.inv, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, eqToIso.hom]
    simp only [letters_dual, dualLetters_dualLetters, ↓toFun_eqToHom_vcomp, toFun_vcomp,
      letters_comp, toFun_whiskerLeft, toFun_adjunction_unit, toFun_whiskerRight,
      length_dualLetters, ↓toFun_vcomp_eqToHom, List.length_append, letters_id, List.length_nil,
      toFun_adjunction_counit, mulMat_row, rowMap_mulMat]
    simp only [forall_mem_Ix]
    intro x
    simp only [kronMat_apply, take_coe, Finset.coe_mem, idMat_row, drop_coe, cupMat_dual_row,
      map_sum, length_coe_Ix, conc_single_single, coe_append_mem_Ix_append,
      dualIx_coe_append_mem_Ix_append, rowMap_single, take_coe_append, drop_coe_append,
      take_dualIx_coe_append, toFun_conjugateEquiv, map_smul, drop_dualIx_coe_append,
      LinearMap.sum_apply, LinearMap.smul_apply, length_dualIx_coe, take_coe_append_add,
      capMat_dual_row, drop_coe_append_add, conc_ite_left, List.length_nil, List.nil_append,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (toFun_coe_eq_sum α x).symm

/-- The letters of the dual of a word in the planar pivotal structure are the dual letters of the
word. -/
theorem letters_planar_dual {a b : Deloop G k} (f : a ⟶ b) :
    Word.letters ((planar G k).dual f) = dualLetters (Word.letters f) :=
  rfl

/-- The matrix of the unit of the chosen adjunction of a word is the matrix of the coevaluation. -/
theorem toFun_planar_adj_unit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planar G k).adj f).unit = cupMat (Word.letters f) :=
  rfl

/-- The matrix of the counit of the chosen adjunction of a word is the matrix of the evaluation. -/
theorem toFun_planar_adj_counit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planar G k).adj f).counit = capMat (Word.letters f) :=
  rfl

/-- The rows of the mate of a 2-morphism under the chosen adjunctions. -/
theorem toFun_planar_conjugateEquiv {a b : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g)
    (y : ↥(Ix (Word.letters g))) :
    Hom.toFun (conjugateEquiv ((planar G k).adj g) ((planar G k).adj f) α) (dualIx ↑y) =
      ∑ x : ↥(Ix (Word.letters f)), Hom.entry α ↑x ↑y •
        (Pi.single (dualIx (x : List (G × ℕ))) 1 : List (G × ℕ) → k) :=
  toFun_conjugateEquiv α y

section Semistrict

variable (c : Bichar G k)

/-- The tensor product with an object on the left does not change the letters of a word. -/
theorem letters_tensorLeft_obj (A : Deloop G k) {X Y : Deloop G k} (f : X ⟶ Y) :
    Word.letters (((semistrict c).tensorLeft A).obj f) = Word.letters f :=
  rfl

/-- The tensor product with an object on the right does not change the letters of a word. -/
theorem letters_tensorRight_obj (A : Deloop G k) {X Y : Deloop G k} (f : X ⟶ Y) :
    Word.letters (((semistrict c).tensorRight A).obj f) = Word.letters f :=
  rfl

/-- The tensor product with an object on the left does not change the matrix of a 2-morphism. -/
theorem toFun_tensorLeft_map (A : Deloop G k) {X Y : Deloop G k} {f g : X ⟶ Y} (α : f ⟶ g) :
    Hom.toFun (((semistrict c).tensorLeft A).map α) = Hom.toFun α :=
  rfl

/-- The tensor product with an object on the right does not change the matrix of a 2-morphism. -/
theorem toFun_tensorRight_map (A : Deloop G k) {X Y : Deloop G k} {f g : X ⟶ Y} (α : f ⟶ g) :
    Hom.toFun (((semistrict c).tensorRight A).map α) = Hom.toFun α :=
  rfl

/-- The matrix of the interchange 2-isomorphism of two words is that of the braiding. -/
theorem toFun_interchange_hom {A A' X X' : Deloop G k} (f : A ⟶ A') (g : X ⟶ X') :
    Hom.toFun ((semistrict c).interchange f g).hom =
      swapMat c (Word.letters g) (Word.letters f) :=
  rfl

/-- The matrix of the inverse of the interchange 2-isomorphism of two words is that of the
inverse of the braiding. -/
theorem toFun_interchange_inv {A A' X X' : Deloop G k} (f : A ⟶ A') (g : X ⟶ X') :
    Hom.toFun ((semistrict c).interchange f g).inv =
      swapInvMat c (Word.letters g) (Word.letters f) :=
  rfl

end Semistrict

/-- The row of the right planar trace of a 2-endomorphism of a word: the trace of its matrix
times the basis vector of the empty multi-index. -/
theorem toFun_rightTrace {a b : Deloop G k} {f : a ⟶ b} (α : f ⟶ f) :
    Hom.toFun ((planar G k).rightTrace α) [] =
      (∑ x : ↥(Ix (Word.letters f)), Hom.entry α ↑x ↑x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  simp only [PlanarPivotal.rightTrace]
  simp only [toFun_vcomp, letters_comp, letters_planar_dual, dualLetters_dualLetters,
    toFun_planar_adj_unit, ↓toFun_eqToHom_vcomp, toFun_whiskerLeft, length_dualLetters,
    toFun_planar_adj_counit, mulMat_row, rowMap_mulMat]
  simp only [cupMat_dual_row, map_sum, dualIx_coe_append_mem_Ix_append, Finset.coe_mem,
    rowMap_single, kronMat_apply, take_dualIx_coe_append, dualIx_coe_mem_Ix_dualLetters, idMat_row,
    drop_dualIx_coe_append, toFun_coe_eq_sum α, map_smul, length_dualIx_coe, conc_single_single,
    capMat_row, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_smul.symm

variable (c : Bichar G k)

/-- The monoidal planar pivotal structure of the 2-category of words with the semistrict
monoidal structure of a bicharacter: the tensor product with the object is the identity. -/
def planarMonoidal : (semistrict c).PlanarPivotal where
  toPlanarPivotal := planar G k
  dual_tensorLeft _ _ _ _ := rfl
  dual_tensorRight _ _ _ _ := rfl
  unit_tensorLeft := by
    intro A X Y f
    apply hom_ext
    rw [toFun_vcomp_eqToHom, toFun_eqToHom_vcomp, toFun_vcomp_eqToHom]
    rfl
  counit_tensorLeft := by
    intro A X Y f
    apply hom_ext
    rw [toFun_eqToHom_vcomp, toFun_eqToHom_vcomp, toFun_vcomp_eqToHom]
    rfl
  unit_tensorRight := by
    intro A X Y f
    apply hom_ext
    rw [toFun_vcomp_eqToHom, toFun_eqToHom_vcomp, toFun_vcomp_eqToHom]
    rfl
  counit_tensorRight := by
    intro A X Y f
    apply hom_ext
    rw [toFun_eqToHom_vcomp, toFun_eqToHom_vcomp, toFun_vcomp_eqToHom]
    rfl

/-- The planar pivotal structure beneath the monoidal one of a bicharacter is that of the words. -/
theorem planarMonoidal_toPlanarPivotal : (planarMonoidal c).toPlanarPivotal = planar G k :=
  rfl

end GradedWords
