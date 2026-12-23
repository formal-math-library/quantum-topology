import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.EvalWhisker

noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- K0 read at the inverse: `(wordObjAppendIso l []).inv` is the right unitor, up to
`l ++ [] = l`. -/
theorem appendNil_inv_of (hK0 : AppendNilProp.{w} C) {X : Type w} (c : X → C)
    (l : List (X × ZMod 2)) :
    (wordObjAppendIso c l []).inv =
      (ρ_ _).hom ≫ eqToHom (congrArg (wordObj c) (List.append_nil l).symm) := by
  refine Iso.inv_ext ?_
  rw [hK0 X c l]
  erw [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]

variable [PivotalCategory C]

/-- W4 from W2, W3, H1, K and K0 as hypotheses: the half turn `rot P` evaluates to the mate of
the value of `P` through the word pairings. -/
theorem rotMate_of (hK : AppendAssocProp.{w} C) (hK0 : AppendNilProp.{w} C)
    (hH1 : EvalWhiskerProp.{w} C) (hW2 : CapWProp.{w} C) (hW3 : CupWProp.{w} C) :
    RotMateProp.{w} C := by
  intro S c β x y P x' y' hx hy
  obtain ⟨D⟩ := x
  obtain ⟨E⟩ := y
  obtain ⟨X'⟩ := x'
  obtain ⟨Y'⟩ := y'
  dsimp only at hx hy
  subst hx hy
  simp only [rot]
  rw [evalPath_comp', evalPath_comp', hW2, hH1, hW3]
  generalize evalPath c β P = f
  dsimp only [whisker] at f ⊢
  simp only [wIso, mateW, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  dsimp only [List.nil_append, wordObjAppendIso, Iso.symm_hom, Iso.symm_inv, eqToHom_refl]
  rw [appendNil_inv_of hK0, appendNil_inv_of hK0, hK0,
    appendIso_inv_of (c := c) hK (bar D) E (bar E)]
  dsimp only [wordObj]
  simp only [Category.assoc, Category.id_comp, Category.comp_id, eqToHom_refl, eqToHom_trans,
    Iso.inv_hom_id_assoc, MonoidalCategory.id_whiskerLeft, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerRight_id, MonoidalCategory.inv_hom_whiskerRight_assoc]
  erw [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  congr 2
  exact MonoidalCategory.inv_hom_whiskerRight_assoc (wordObjAppendIso c (bar D) D)
    (wordObj c (bar E)) _

end CategoryTheory.PivotalIsotopy
