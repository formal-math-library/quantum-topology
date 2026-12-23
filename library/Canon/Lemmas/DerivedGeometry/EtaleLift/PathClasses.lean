import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothHorns

/-!
# Paths and classes of maps

Two maps of semifree algebras have one class among dg algebras exactly when they are the ends of a
path.

## Main results

* `DerivedGeometry.classOfHom_eq_of_path`: ends of a path have one class.
* `DerivedGeometry.exists_path_of_classOfHom_eq`: maps of one class are the ends of a path.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Z : (semifreeAlgebras k).Obj}

/-- A path of maps of semifree algebras joins their classes. -/
theorem classOfHom_eq_of_path {F₀ F₁ : X.1 ⟶ Z.1}
    (H : X.1 ⟶ PathForms.obj Z.1) (h₀ : H ≫ PathForms.eval Z.1 0 = F₀)
    (h₁ : H ≫ PathForms.eval Z.1 1 = F₁) :
    classOfHom (homOfMap (X := X) (Y := Z) F₀) = classOfHom (homOfMap (X := X) (Y := Z) F₁) := by
  refine ((homMk_edgeOfHom_eq_iff _ _).2
    ⟨(mapsUnderFormsEquiv X.1 Z.1 (op ⦋1⦌)).symm H, ?_, ?_⟩).symm
  all_goals
    apply (mapsUnderFormsEquiv X.1 Z.1 (op ⦋0⦌)).injective
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ H)).trans
      (Eq.trans ?_ (mapsUnderFormsEquiv_homOfMap _).symm)
    exact (comp_map_δ_eq_iff _ H _).2 (by assumption)

/-- Maps between semifree algebras with one class are the ends of a path. -/
theorem exists_path_of_classOfHom_eq {F₀ F₁ : X.1 ⟶ Z.1}
    (h : classOfHom (homOfMap (X := X) (Y := Z) F₀) =
      classOfHom (homOfMap (X := X) (Y := Z) F₁)) :
    ∃ H : X.1 ⟶ PathForms.obj Z.1,
      H ≫ PathForms.eval Z.1 0 = F₀ ∧ H ≫ PathForms.eval Z.1 1 = F₁ := by
  obtain ⟨r, hr₁, hr₀⟩ := (homMk_edgeOfHom_eq_iff _ _).1 h.symm
  refine ⟨mapsUnderFormsEquiv X.1 Z.1 (op ⦋1⦌) r,
    PathForms.comp_eval_eq_of_comp_map 1 ?_, PathForms.comp_eval_eq_of_comp_map 0 ?_⟩
  · exact (mapsUnderFormsEquiv_map _ r).symm.trans
      ((congrArg _ hr₁).trans (mapsUnderFormsEquiv_homOfMap F₀))
  · exact (mapsUnderFormsEquiv_map _ r).symm.trans
      ((congrArg _ hr₀).trans (mapsUnderFormsEquiv_homOfMap F₁))

end DerivedGeometry

end
