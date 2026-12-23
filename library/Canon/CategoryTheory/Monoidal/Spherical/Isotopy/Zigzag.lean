import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Coherence


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

variable (C) in
theorem zigzag : ZigzagProp C := by
  intro S c β x n
  have hz : zig (S := S) x n =
      (lay ⟨[(x, n)]⟩ ⟨[(x, n), (x, n + 1), (x, n)]⟩ [(x, n)] (.cap x n) [] rfl rfl).comp
        (lay _ ⟨[(x, n)]⟩ [] (.cup x n) [(x, n)] rfl rfl) := rfl
  rw [hz, evalPath_comp',
    layEval C S c β ⟨[(x, n)]⟩ ⟨[(x, n), (x, n + 1), (x, n)]⟩ [(x, n)] (.cap x n) [] rfl rfl,
    layEval C S c β ⟨[(x, n), (x, n + 1), (x, n)]⟩ ⟨[(x, n)]⟩ [] (.cup x n) [(x, n)] rfl rfl]
  dsimp only [wIso, wordObjAppendIso, wordObj, List.cons_append, List.nil_append, Generator.dom,
    Generator.cod, evalGenerator, evalPath]
  repeat (first | erw [Iso.trans_hom] | erw [Iso.trans_inv] | erw [whiskerLeftIso_hom] |
    erw [whiskerLeftIso_inv] | erw [whiskerRightIso_hom] | erw [whiskerRightIso_inv] |
    erw [Iso.symm_hom] | erw [Iso.symm_inv] | erw [eqToHom_refl])
  calc _ = (wireObj (c x) n ◁ (wirePairing (c x) n).coevaluation' ≫ (α_ _ _ _).inv ≫
          (wirePairing (c x) n).evaluation' ▷ wireObj (c x) n) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
        simp only [Category.id_comp, Category.comp_id]
        monoidal
    _ = 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation' (self := wirePairing (c x) n)]
        monoidal

variable (C) in
theorem zigzag' : Zigzag'Prop C := by
  intro S c β x n
  have hz : zag (S := S) x n =
      (lay ⟨[(x, n + 1)]⟩ ⟨[(x, n + 1), (x, n), (x, n + 1)]⟩ [] (.cap x n) [(x, n + 1)]
          rfl rfl).comp
        (lay _ ⟨[(x, n + 1)]⟩ [(x, n + 1)] (.cup x n) [] rfl rfl) := rfl
  rw [hz, evalPath_comp',
    layEval C S c β ⟨[(x, n + 1)]⟩ ⟨[(x, n + 1), (x, n), (x, n + 1)]⟩ [] (.cap x n)
      [(x, n + 1)] rfl rfl,
    layEval C S c β ⟨[(x, n + 1), (x, n), (x, n + 1)]⟩ ⟨[(x, n + 1)]⟩ [(x, n + 1)] (.cup x n)
      [] rfl rfl]
  dsimp only [wIso, wordObjAppendIso, wordObj, List.cons_append, List.nil_append, Generator.dom,
    Generator.cod, evalGenerator, evalPath]
  repeat (first | erw [Iso.trans_hom] | erw [Iso.trans_inv] | erw [whiskerLeftIso_hom] |
    erw [whiskerLeftIso_inv] | erw [whiskerRightIso_hom] | erw [whiskerRightIso_inv] |
    erw [Iso.symm_hom] | erw [Iso.symm_inv] | erw [eqToHom_refl])
  calc _ = (ρ_ _).hom ≫ (λ_ _).inv ≫ ((wirePairing (c x) n).coevaluation' ▷ wireObj (c x) (n + 1) ≫
          (α_ _ _ _).hom ≫ wireObj (c x) (n + 1) ◁ (wirePairing (c x) n).evaluation') := by
        simp only [Category.id_comp, Category.comp_id]
        monoidal
    _ = 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation' (self := wirePairing (c x) n)]
        monoidal

end CategoryTheory.PivotalIsotopy
