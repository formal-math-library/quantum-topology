/-
The 10j symbols of a 4-simplex whose two lowest vertices change places.
-/
import Canon.Lemmas.DouglasReutter.Moves.Basic
import Canon.Lemmas.DouglasReutter.Reorder.Swap.BentCycle
import Canon.Lemmas.DouglasReutter.Reorder.Swap.PentagonCells

/-!
# Exchanging the two lowest vertices of a 4-simplex

Exchanging the two lowest vertices of a 4-simplex turns its orientation.  The three triangles on
their edge become exchanged ones, the other triangles keep their 1-morphisms and the three
tetrahedra on this edge take the exchanged 2-morphisms.  For a spherical structure the 10j symbol
of the new 4-simplex is that of the old one of the opposite orientation.

## Main results

* `DouglasReutter.Reorder.posValue_swap`, `negValue_swap`: the invariance of the 10j symbol.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P) {a b c d e₀₂ e₁₃ e₂₄ e₀₃ e₁₄ e₀₄ : B}
  {t₀₁₂ : M.tensorObj a b ⟶ e₀₂} (t₁₂₃ : M.tensorObj b c ⟶ e₁₃)
  (t₂₃₄ : M.tensorObj c d ⟶ e₂₄) {t₀₁₃ : M.tensorObj a e₁₃ ⟶ e₀₃}
  (t₀₂₃ : M.tensorObj e₀₂ c ⟶ e₀₃) (t₁₂₄ : M.tensorObj b e₂₄ ⟶ e₁₄)
  (t₁₃₄ : M.tensorObj e₁₃ d ⟶ e₁₄) {t₀₁₄ : M.tensorObj a e₁₄ ⟶ e₀₄}
  (t₀₂₄ : M.tensorObj e₀₂ e₂₄ ⟶ e₀₄) (t₀₃₄ : M.tensorObj e₀₃ d ⟶ e₀₄)
  {g₀₁₂ : M.tensorObj (S.dualObj a) e₀₂ ⟶ b} {g₀₁₃ : M.tensorObj (S.dualObj a) e₀₃ ⟶ e₁₃}
  {g₀₁₄ : M.tensorObj (S.dualObj a) e₀₄ ⟶ e₁₄}
  (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂) (c₀₁₃ : SwapIso S t₀₁₃ g₀₁₃) (c₀₁₄ : SwapIso S t₀₁₄ g₀₁₄)

/-- **The exchanged 4-simplex, positive**: its 10j symbol is the negative one of the old. -/
theorem posValue_swap (hS : S.IsSpherical)
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    Moves.posValue h S g₀₁₂ t₀₂₃ t₂₃₄ g₀₁₃ t₁₂₃ t₀₂₄ t₀₃₄ g₀₁₄ t₁₂₄ t₁₃₄
        (swapPos S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ b₄) (swapPos S t₀₃₄ t₁₃₄ h c₀₁₃ c₀₁₄ b₂) a₁
        (swapNeg S t₀₂₄ t₁₂₄ h c₀₁₂ c₀₁₄ a₃) b₀ =
      Moves.negValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃ b₀ b₂ b₄ := by
  have hA := pentagon_assoc M a b c d
  have hA' := pentagon_assoc M (S.dualObj a) e₀₂ c d
  obtain ⟨x₄, hx₄⟩ := exists_cell_heq hA.symm rfl
    (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).1 (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).2
    ((M.tensorRight d).map (b₄ ≫ eqToHom (assocLeft_eq t₀₁₂ t₀₂₃)))
  obtain ⟨σ, hσ⟩ := exists_cell_heq (M.tensorObj_assoc a b (M.tensorObj c d)).symm rfl
    (slideSides_heq (a := a) (b := b) t₀₁₂ t₂₃₄).2.symm
    (slideSides_heq (a := a) (b := b) t₀₁₂ t₂₃₄).1.symm
    (M.interchange t₀₁₂ t₂₃₄).inv
  obtain ⟨y₀, hy₀⟩ := exists_cell_heq rfl rfl HEq.rfl (heq_of_eq (assocLeft_eq t₁₂₃ t₁₃₄).symm) b₀
  let y₁ := eqToHom (assocLeft_eq t₀₂₃ t₀₃₄).symm ≫ a₁
  let x₂ := b₂ ≫ eqToHom (assocLeft_eq t₀₁₃ t₀₃₄)
  let y₃ := eqToHom (assocLeft_eq t₀₁₂ t₀₂₄).symm ≫ a₃
  have e := backTrace_bendCyclePos S (frontFaceIso S c₀₁₂ (M.tensorObj c d))
    (frontFaceIso S c₀₁₃ d) c₀₁₄ (frontFaceIso S c₀₁₂ e₂₄) hS x₄ x₂ y₁ σ y₃ y₀
  refine congrArg h.endUnitEquiv ?_
  refine (backTrace_congr S hA' rfl ?_ ?_).trans (e.trans (backTrace_congr S hA rfl ?_ ?_).symm)
  · exact comp_heq_comp hA' rfl rfl ((M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (assocLeft_eq g₀₁₂ t₁₂₃))).trans
        (padded_sides_heq d t₁₂₃ t₀₂₃ g₀₁₂ g₀₁₃).2.symm) HEq.rfl
        |>.trans (heq_of_eq (Strict.assoc _ _ _))
  · refine pentagonPos_heq_squares g₀₁₂ t₀₂₃ t₂₃₄ g₀₁₃ t₁₂₃ t₀₂₄ t₀₃₄ g₀₁₄ t₁₂₄ t₁₃₄
      ?_ ?_ ?_ ?_ ?_ hy₀
    · refine (bendSquare_padded S t₀₂₃ t₁₂₃ c₀₁₂ c₀₁₃ _ x₄ hx₄).trans ?_
      rw [swapPos_eq_bendSquare]
      exact M.tensorRight_map_congr rfl rfl rfl (heq_of_eq (assocLeft_eq g₀₁₂ t₁₂₃).symm) HEq.rfl
        (eqToHom_comp_cell_heq _ _).symm
    · rw [swapPos_eq_bendSquare]
      exact (eqToHom_comp_cell_heq _ _).symm
    · exact (eqToHom_conj_cell_heq _ _ _).trans (M.tensorLeft_map_congr rfl rfl rfl
        (heq_of_eq (assocLeft_eq t₀₂₃ t₀₃₄).symm) HEq.rfl (eqToHom_comp_cell_heq _ _))
    · rw [swapNeg_eq_coBendSquare]
      exact (comp_eqToHom_cell_heq _ _).symm
    · exact coBendSquare_interchange S c₀₁₂ t₂₃₄ σ hσ
  · exact comp_heq_comp hA rfl rfl ((M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (assocLeft_eq t₀₁₂ t₀₂₃))).trans
        (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).2.symm) HEq.rfl
        |>.trans (heq_of_eq (Strict.assoc _ _ _))
  · refine pentagonNeg_heq_squares t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      (eqToHom_comp_cell_heq _ _) hσ (eqToHom_comp_cell_heq _ _) ?_ (comp_eqToHom_cell_heq _ _)
      (hx₄.trans (M.tensorRight_map_congr rfl rfl rfl HEq.rfl
        (heq_of_eq (assocLeft_eq t₀₁₂ t₀₂₃).symm) (comp_eqToHom_cell_heq _ _)))
    exact (eqToHom_conj_cell_heq _ _ _).trans (M.tensorLeft_map_congr rfl rfl rfl HEq.rfl
      (heq_of_eq (assocLeft_eq t₁₂₃ t₁₃₄).symm) hy₀)

/-- **The exchanged 4-simplex, negative**: its 10j symbol is the positive one of the old. -/
theorem negValue_swap (hS : S.IsSpherical)
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    Moves.negValue h S g₀₁₂ t₀₂₃ t₂₃₄ g₀₁₃ t₁₂₃ t₀₂₄ t₀₃₄ g₀₁₄ t₁₂₄ t₁₃₄ a₀
        (swapPos S t₀₂₄ t₁₂₄ h c₀₁₂ c₀₁₄ b₃) b₁ (swapNeg S t₀₃₄ t₁₃₄ h c₀₁₃ c₀₁₄ a₂)
        (swapNeg S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ a₄) =
      Moves.posValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ a₄ a₂ a₀ b₃ b₁ := by
  have hA := pentagon_assoc M a b c d
  have hA' := pentagon_assoc M (S.dualObj a) e₀₂ c d
  obtain ⟨x₄, hx₄⟩ := exists_cell_heq hA.symm rfl
    (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).2 (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).1
    ((M.tensorRight d).map (eqToHom (assocLeft_eq t₀₁₂ t₀₂₃).symm ≫ a₄))
  obtain ⟨σ, hσ⟩ := exists_cell_heq (M.tensorObj_assoc a b (M.tensorObj c d)).symm rfl
    (slideSides_heq (a := a) (b := b) t₀₁₂ t₂₃₄).1.symm
    (slideSides_heq (a := a) (b := b) t₀₁₂ t₂₃₄).2.symm
    (M.interchange t₀₁₂ t₂₃₄).hom
  obtain ⟨y₀, hy₀⟩ := exists_cell_heq rfl rfl (heq_of_eq (assocLeft_eq t₁₂₃ t₁₃₄).symm) HEq.rfl a₀
  let y₁ := b₁ ≫ eqToHom (assocLeft_eq t₀₂₃ t₀₃₄)
  let x₂ := eqToHom (assocLeft_eq t₀₁₃ t₀₃₄).symm ≫ a₂
  let y₃ := b₃ ≫ eqToHom (assocLeft_eq t₀₁₂ t₀₂₄)
  have e := backTrace_bendCycleNeg S (frontFaceIso S c₀₁₂ (M.tensorObj c d))
    (frontFaceIso S c₀₁₃ d) c₀₁₄ (frontFaceIso S c₀₁₂ e₂₄) hS y₀ σ y₃ y₁ x₂ x₄
  refine congrArg h.endUnitEquiv ?_
  refine (backTrace_congr S hA' rfl ?_ ?_).trans (e.trans (backTrace_congr S hA rfl ?_ ?_).symm)
  · exact comp_heq_comp hA' rfl rfl ((M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (assocLeft_eq g₀₁₂ t₁₂₃))).trans
        (padded_sides_heq d t₁₂₃ t₀₂₃ g₀₁₂ g₀₁₃).2.symm) HEq.rfl
        |>.trans (heq_of_eq (Strict.assoc _ _ _))
  · refine pentagonNeg_heq_squares g₀₁₂ t₀₂₃ t₂₃₄ g₀₁₃ t₁₂₃ t₀₂₄ t₀₃₄ g₀₁₄ t₁₂₄ t₁₃₄
      hy₀ (bendSquare_interchange S c₀₁₂ t₂₃₄ σ hσ) ?_ ?_ ?_ ?_
    · rw [swapPos_eq_bendSquare]
      exact (eqToHom_comp_cell_heq _ _).symm
    · exact (eqToHom_conj_cell_heq _ _ _).trans (M.tensorLeft_map_congr rfl rfl rfl HEq.rfl
        (heq_of_eq (assocLeft_eq t₀₂₃ t₀₃₄).symm) (comp_eqToHom_cell_heq _ _))
    · rw [swapNeg_eq_coBendSquare]
      exact (comp_eqToHom_cell_heq _ _).symm
    · refine (coBendSquare_padded S t₀₂₃ t₁₂₃ c₀₁₂ c₀₁₃ _ x₄ hx₄).trans ?_
      rw [swapNeg_eq_coBendSquare]
      exact M.tensorRight_map_congr rfl rfl rfl HEq.rfl (heq_of_eq (assocLeft_eq g₀₁₂ t₁₂₃).symm)
        (comp_eqToHom_cell_heq _ _).symm
  · exact comp_heq_comp hA rfl rfl ((M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (assocLeft_eq t₀₁₂ t₀₂₃))).trans
        (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).2.symm) HEq.rfl
        |>.trans (heq_of_eq (Strict.assoc _ _ _))
  · exact pentagonPos_heq_squares t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      (hx₄.trans (M.tensorRight_map_congr rfl rfl rfl
        (heq_of_eq (assocLeft_eq t₀₁₂ t₀₂₃).symm) HEq.rfl (eqToHom_comp_cell_heq _ _)))
      (eqToHom_comp_cell_heq _ _)
      ((eqToHom_conj_cell_heq _ _ _).trans (M.tensorLeft_map_congr rfl rfl rfl
        (heq_of_eq (assocLeft_eq t₁₂₃ t₁₃₄).symm) HEq.rfl hy₀))
      (comp_eqToHom_cell_heq _ _) hσ (comp_eqToHom_cell_heq _ _)

end DouglasReutter.Reorder
