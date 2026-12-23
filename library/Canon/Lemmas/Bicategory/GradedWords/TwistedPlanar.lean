import Canon.Lemmas.Bicategory.GradedWords.CharTwist

/-!
# The planar pivotal structure of the 2-category of words twisted by a character

In the 2-category of words of graded finite sets the dual of a word is a right adjoint of the
word in more than one way: for a character `χ` of the group, the coevaluation and the
evaluation twisted by `χ` are a unit and a counit.  The mate of a 2-morphism under these
adjunctions is still the transpose of its matrix, so they form a planar pivotal structure,
monoidal for the semistrict monoidal structure of every bicharacter.  Its right planar trace
weights the diagonal entry of a matrix at a multi-index `x` by `χ (-deg x) ^ 2`.

## Main definitions and results

* `GradedWords.adjunctionT χ f`: the twisted adjunction of a word `f` and its dual.
* `GradedWords.toFun_conjugateEquivT`: the matrix of the mate of a 2-morphism.
* `GradedWords.planarT χ`: the twisted planar pivotal structure.
* `GradedWords.planarMonoidalT c χ`: the monoidal planar pivotal structure of a bicharacter
  `c` twisted by `χ`.
* `GradedWords.toFun_rightTraceT`: the right planar trace of a 2-endomorphism.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

section Planar

variable (χ : AddChar G k)

/-- The adjunction of a word and its dual in the 2-category of words: the unit is the
coevaluation and the counit is the evaluation. -/
def adjunctionT {a b : Deloop G k} (f : a ⟶ b) :
    Bicategory.Adjunction f (Word.dual (f : Word G k) : b ⟶ a) where
  unit := cupT χ (f : Word G k)
  counit := capT χ (f : Word G k)
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id]
    exact cupT_whiskerRight_comp_whiskerLeft_capT χ (f : Word G k)
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id, Iso.symm_hom]
    exact whiskerLeft_cupT_comp_capT_whiskerRight χ (f : Word G k)

/-- The matrix of the unit of the adjunction of a word and its dual is the matrix of the
coevaluation. -/
theorem toFun_adjunctionT_unit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun (adjunctionT χ f).unit = cupTMat χ (Word.letters f) :=
  rfl

/-- The matrix of the counit of the adjunction of a word and its dual is the matrix of the
evaluation. -/
theorem toFun_adjunctionT_counit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun (adjunctionT χ f).counit = capTMat χ (Word.letters f) :=
  rfl

/-- The rows of the mate of a 2-morphism under the adjunctions of words and their duals. -/
theorem toFun_conjugateEquivT {a b : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g)
    (y : ↥(Ix (Word.letters g))) :
    Hom.toFun (conjugateEquiv (adjunctionT χ g) (adjunctionT χ f) α) (dualIx ↑y) =
      ∑ x : ↥(Ix (Word.letters f)), Hom.entry α ↑x ↑y •
        (Pi.single (dualIx (x : List (G × ℕ))) 1 : List (G × ℕ) → k) := by
  rw [conjugateEquiv_apply']
  simp only [Strict.rightUnitor_eqToIso, eqToIso.inv, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, eqToIso.hom]
  simp only [↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp, letters_dual, toFun_whiskerLeft,
    length_dualLetters, toFun_adjunctionT_unit, toFun_whiskerRight, ↓toFun_vcomp_eqToHom,
    List.length_append, letters_id, List.length_nil, toFun_adjunctionT_counit, mulMat_row,
    rowMap_mulMat]
  simp only [kronMat_apply, take_dualIx_coe, dualIx_coe_mem_Ix_dualLetters, idMat_row,
    drop_dualIx_coe, cupTMat_row, map_sum, length_dualIx_coe, conc_single_single,
    dualIx_coe_append_mem_Ix_append, coe_append_mem_Ix_append, rowMap_single,
    take_dualIx_coe_append, drop_dualIx_coe_append, take_coe_append, toFun_coe_eq_sum α, map_smul,
    drop_coe_append, LinearMap.sum_apply, LinearMap.smul_apply, length_coe_Ix,
    take_dualIx_coe_append_add, capTMat_row, drop_dualIx_coe_append_add, conc_ite_left,
    List.length_nil, List.nil_append, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  exact Finset.sum_congr rfl fun x _ => char_smul_entry_smul_char_neg χ α _ _ _

/-- The planar pivotal structure of the 2-category of words: the chosen right adjoint of a word
is its dual, with the coevaluation as unit and the evaluation as counit. -/
def planarT : Bicategory.PlanarPivotal (Deloop G k) where
  dual {a b} f := (Word.dual (f : Word G k) : b ⟶ a)
  adj f := adjunctionT χ f
  dual_id _ := Word.dual_nil
  dual_comp f g := Word.dual_append f g
  unit_id a := by
    apply hom_ext_row
    simp only [Bicategory.Adjunction.id]
    simp only [Strict.rightUnitor_eqToIso, eqToIso.inv]
    simp only [letters_id, ↓toFun_vcomp_eqToHom, toFun_adjunctionT_unit, toFun_eqToHom₂]
    simp only [forall_mem_Ix_nil]
    simp only [cupTMat_nil_row, mem_Ix_nil, idMat_row]
  counit_id a := by
    apply hom_ext_row
    simp only [Bicategory.Adjunction.id]
    simp only [Category.comp_id, Strict.rightUnitor_eqToIso, eqToIso.hom]
    simp only [letters_id, ↓toFun_eqToHom_vcomp, toFun_adjunctionT_counit, toFun_eqToHom₂,
      letters_comp, List.append_nil]
    simp only [forall_mem_Ix_nil]
    simp only [capTMat_nil_row, mem_Ix_nil, idMat_row]
  unit_comp f g := by
    apply hom_ext_row
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit]
    simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.left'_iso, BicategoricalCoherence.refl_iso, Strict.leftUnitor_eqToIso,
      whiskerLeftIso_hom, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, eqToIso.inv, Category.id_comp,
      whiskerLeft_eqToHom, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.assoc_iso,
      Strict.associator_eqToIso, BicategoricalCoherence.whiskerRight_iso, eqToIso.hom,
      whiskerRightIso_hom, id_whiskerRight, Category.comp_id, eqToHom_trans]
    simp only [letters_id, ↓toFun_vcomp_eqToHom, toFun_adjunctionT_unit, letters_comp, toFun_vcomp,
      letters_dual, ↓toFun_eqToHom_vcomp, toFun_whiskerLeft, toFun_whiskerRight, List.length_nil,
      List.length_append, length_dualLetters, mulMat_row]
    simp only [forall_mem_Ix_nil]
    rw [cupTMat_append_row]
    simp only [cupTMat_row, map_sum, map_smul, coe_append_mem_Ix_append,
      dualIx_coe_mem_Ix_dualLetters, rowMap_single, kronMat_apply, take_coe_append,
      Finset.coe_mem, idMat_row, drop_coe_append, List.take_zero, List.drop_zero,
      LinearMap.sum_apply, LinearMap.smul_apply, List.length_append, length_coe_Ix,
      length_dualIx_coe, conc_single_single, List.append_assoc, Finset.smul_sum, smul_smul]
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
    simp only [letters_comp, letters_dual, ↓toFun_eqToHom_vcomp, toFun_adjunctionT_counit,
      toFun_vcomp, letters_id, List.nil_append, toFun_whiskerLeft, length_dualLetters,
      toFun_whiskerRight, List.length_append, List.length_nil, mulMat_row]
    simp only [forall_mem_Ix_append]
    simp only [forall_mem_Ix]
    refine Ix_dualLetters_rec fun b => Ix_dualLetters_rec fun a => ?_
    intro a' b'
    simp only [capTMat_append_row, ite_and, kronMat_apply, take_dualIx_coe_append,
      dualIx_coe_mem_Ix_dualLetters, idMat_row, drop_dualIx_coe_append, take_dualIx_coe_append_add,
      take_coe_append, capTMat_row, drop_dualIx_coe_append_add, drop_coe_append, Finset.coe_mem,
      conc_ite_left, List.length_nil, conc_single_single, List.nil_append, conc_ite_right,
      length_dualIx_coe, rowMap_ite, dualIx_coe_append_mem_Ix_append, rowMap_single, map_smul,
      LinearMap.smul_apply, smul_ite, smul_zero, smul_smul]
  dual_dual f := Word.dual_dual f
  mate_eq {a b f g} α := by
    rw [Equiv.eq_symm_apply]
    apply hom_ext_row
    rw [conjugateEquiv_apply']
    simp only [Strict.rightUnitor_eqToIso, eqToIso.inv, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, eqToIso.hom]
    simp only [letters_dual, dualLetters_dualLetters, ↓toFun_eqToHom_vcomp, toFun_vcomp,
      letters_comp, toFun_whiskerLeft, toFun_adjunctionT_unit, toFun_whiskerRight,
      length_dualLetters, ↓toFun_vcomp_eqToHom, List.length_append, letters_id, List.length_nil,
      toFun_adjunctionT_counit, mulMat_row, rowMap_mulMat]
    simp only [forall_mem_Ix]
    intro x
    simp only [kronMat_apply, take_coe, Finset.coe_mem, idMat_row, drop_coe, cupTMat_dual_row,
      map_sum, length_coe_Ix, conc_single_single, coe_append_mem_Ix_append,
      dualIx_coe_append_mem_Ix_append, rowMap_single, take_coe_append, drop_coe_append,
      take_dualIx_coe_append, toFun_conjugateEquivT, map_smul, drop_dualIx_coe_append,
      LinearMap.sum_apply, LinearMap.smul_apply, length_dualIx_coe, take_coe_append_add,
      capTMat_dual_row, drop_coe_append_add, conc_ite_left, List.length_nil, List.nil_append,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [toFun_coe_eq_sum α x]
    exact Finset.sum_congr rfl fun y _ => char_neg_smul_entry_smul_char χ α _ _ _

/-- The letters of the dual of a word in the planar pivotal structure are the dual letters of the
word. -/
theorem letters_planarT_dual {a b : Deloop G k} (f : a ⟶ b) :
    Word.letters ((planarT χ).dual f) = dualLetters (Word.letters f) :=
  rfl

/-- The matrix of the unit of the chosen adjunction of a word is the matrix of the coevaluation. -/
theorem toFun_planarT_adj_unit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planarT χ).adj f).unit = cupTMat χ (Word.letters f) :=
  rfl

/-- The matrix of the counit of the chosen adjunction of a word is the matrix of the evaluation. -/
theorem toFun_planarT_adj_counit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planarT χ).adj f).counit = capTMat χ (Word.letters f) :=
  rfl

/-- The rows of the mate of a 2-morphism under the chosen adjunctions. -/
theorem toFun_planarT_conjugateEquiv {a b : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g)
    (y : ↥(Ix (Word.letters g))) :
    Hom.toFun (conjugateEquiv ((planarT χ).adj g) ((planarT χ).adj f) α) (dualIx ↑y) =
      ∑ x : ↥(Ix (Word.letters f)), Hom.entry α ↑x ↑y •
        (Pi.single (dualIx (x : List (G × ℕ))) 1 : List (G × ℕ) → k) :=
  toFun_conjugateEquivT χ α y

/-- The row of the right planar trace of a 2-endomorphism of a word for the twisted planar
pivotal structure: the sum of the diagonal entries of its matrix, the entry at a multi-index
`x` multiplied by `χ (-deg x)` twice, times the basis vector of the empty multi-index. -/
theorem toFun_rightTraceT {a b : Deloop G k} {f : a ⟶ b} (α : f ⟶ f) :
    Hom.toFun ((planarT χ).rightTrace α) [] =
      (∑ x : ↥(Ix (Word.letters f)),
        χ (-deg (x : List (G × ℕ))) * χ (-deg (x : List (G × ℕ))) * Hom.entry α ↑x ↑x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  simp only [PlanarPivotal.rightTrace]
  simp only [toFun_vcomp, letters_comp, letters_planarT_dual, dualLetters_dualLetters,
    toFun_planarT_adj_unit, ↓toFun_eqToHom_vcomp, toFun_whiskerLeft, length_dualLetters,
    toFun_planarT_adj_counit, mulMat_row, rowMap_mulMat]
  simp only [cupTMat_dual_row, map_sum, dualIx_coe_append_mem_Ix_append, Finset.coe_mem,
    rowMap_single, kronMat_apply, take_dualIx_coe_append, dualIx_coe_mem_Ix_dualLetters, idMat_row,
    drop_dualIx_coe_append, toFun_coe_eq_sum α, map_smul, length_dualIx_coe, conc_single_single,
    capTMat_row, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun x _ => by
    rw [smul_smul, smul_smul, mul_comm (χ (-deg (x : List (G × ℕ))) * _), mul_assoc]

end Planar

variable (c : Bichar G k) (χ : AddChar G k)

/-- The monoidal planar pivotal structure of the 2-category of words with the semistrict
monoidal structure of a bicharacter `c`, twisted by a character `χ`: the tensor product with
the object is the identity. -/
def planarMonoidalT : (semistrict c).PlanarPivotal where
  toPlanarPivotal := planarT χ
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
theorem planarMonoidalT_toPlanarPivotal : (planarMonoidalT c χ).toPlanarPivotal = planarT χ :=
  rfl

end GradedWords
