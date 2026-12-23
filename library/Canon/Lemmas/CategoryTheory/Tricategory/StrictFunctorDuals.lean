import Canon.CategoryTheory.Bicategory.Free.Quiver

/-!
# Strict 2-functors and duals of 2-cells

A strict 2-functor between strictly pivotal 2-categories that preserves the duals of 1-cells with
their evaluations and coevaluations preserves the duals of 2-cells.
-/

open CategoryTheory Bicategory

namespace CategoryTheory

section

variable {B : Type*} [Bicategory B] {a b c : B}

/-- Composites of equal 2-cells are equal. -/
private theorem comp_heq_comp {f f' g g' h h' : a ⟶ b} (hf : f = f') (hg : g = g') (hh : h = h')
    {η : f ⟶ g} {η' : f' ⟶ g'} {θ : g ⟶ h} {θ' : g' ⟶ h'} (hη : HEq η η') (hθ : HEq θ θ') :
    HEq (η ≫ θ) (η' ≫ θ') := by
  subst hf hg hh; cases hη; cases hθ; rfl

/-- Whiskerings of equal 2-cells on the left are equal. -/
theorem whiskerLeft_heq {f f' : a ⟶ b} {g g' h h' : b ⟶ c} (hf : f = f') (hg : g = g')
    (hh : h = h') {η : g ⟶ h} {η' : g' ⟶ h'} (hη : HEq η η') : HEq (f ◁ η) (f' ◁ η') := by
  subst hf hg hh; cases hη; rfl

/-- Whiskerings of equal 2-cells on the right are equal. -/
theorem whiskerRight_heq {f f' g g' : a ⟶ b} {h h' : b ⟶ c} (hf : f = f') (hg : g = g')
    (hh : h = h') {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq η η') : HEq (η ▷ h) (η' ▷ h') := by
  subst hf hg hh; cases hη; rfl

end

namespace StrictPseudofunctor

variable {B C : Type*} [Bicategory B] [Bicategory C] (F : StrictPseudofunctor B C) {a b c : B}

/-- A strict 2-functor preserves whiskering on the left. -/
theorem map₂_whiskerLeft_heq (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    HEq (F.map₂ (f ◁ η)) (F.map f ◁ F.map₂ η) := by
  rw [F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- A strict 2-functor preserves whiskering on the right. -/
theorem map₂_whiskerRight_heq {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    HEq (F.map₂ (η ▷ h)) (F.map₂ η ▷ F.map h) := by
  rw [F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- A strict 2-functor between strictly pivotal 2-categories that preserves duals, evaluations and
coevaluations of 1-cells preserves the duals of 2-cells. -/
theorem map₂_mate_heq [Strict B] [Strict C] (P : StrictPivotal B) (Q : StrictPivotal C)
    (hd : F.toPseudofunctor.IsStrictPivotal P Q)
    (hev : ∀ {a b : B} (f : a ⟶ b), HEq (F.map₂ (P.adj f).counit) (Q.adj (F.map f)).counit)
    (hcoev : ∀ {a b : B} (f : a ⟶ b), HEq (F.map₂ (P.adj f).unit) (Q.adj (F.map f)).unit)
    {f g : a ⟶ b} (φ : f ⟶ g) : HEq (F.map₂ (P.mate φ)) (Q.mate (F.map₂ φ)) := by
  have hf : F.map (P.dual f) = Q.dual (F.map f) := hd f
  have hg : F.map (P.dual g) = Q.dual (F.map g) := hd g
  have key {x y : C} {p q r s : x ⟶ y} (e : p = r) (h : p = q) (h' : r = s) :
      HEq (eqToHom h) (eqToHom h') := by
    subst e h h'; rfl
  have e₁ : F.map (𝟙 b ≫ P.dual g) = 𝟙 _ ≫ Q.dual (F.map g) := by
    rw [F.map_comp, F.map_id, hg]
  have e₂ : F.map ((P.dual f ≫ f) ≫ P.dual g) =
      (Q.dual (F.map f) ≫ F.map f) ≫ Q.dual (F.map g) := by
    rw [F.map_comp, F.map_comp, hf, hg]
  have e₃ : F.map (P.dual f ≫ f ≫ P.dual g) = Q.dual (F.map f) ≫ F.map f ≫ Q.dual (F.map g) := by
    rw [F.map_comp, F.map_comp, hf, hg]
  have e₄ : F.map (P.dual f ≫ g ≫ P.dual g) = Q.dual (F.map f) ≫ F.map g ≫ Q.dual (F.map g) := by
    rw [F.map_comp, F.map_comp, hf, hg]
  have e₅ : F.map (P.dual f ≫ 𝟙 a) = Q.dual (F.map f) ≫ 𝟙 _ := by
    rw [F.map_comp, F.map_id, hf]
  simp only [RightDuals.mate, conjugateEquiv_symm_apply', F.map₂_comp]
  refine comp_heq_comp hg e₁ hf ?_ (comp_heq_comp e₁ e₂ hf ?_ (comp_heq_comp e₂ e₃ hf ?_
    (comp_heq_comp e₃ e₄ hf ?_ (comp_heq_comp e₄ e₅ hf ?_ ?_))))
  · rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.inv, eqToIso.inv,
      PrelaxFunctor.map₂_eqToHom]
    exact key hg _ _
  · refine (F.map₂_whiskerRight_heq _ _).trans (whiskerRight_heq (F.map_id _) ?_ hg (hcoev f))
    rw [F.map_comp, hf]
  · rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom,
      PrelaxFunctor.map₂_eqToHom]
    exact key e₂ _ _
  · refine (F.map₂_whiskerLeft_heq _ _).trans (whiskerLeft_heq hf ?_ ?_
      ((F.map₂_whiskerRight_heq _ _).trans (whiskerRight_heq rfl rfl hg .rfl)))
    · rw [F.map_comp, hg]
    · rw [F.map_comp, hg]
  · refine (F.map₂_whiskerLeft_heq _ _).trans (whiskerLeft_heq hf ?_ (F.map_id _) (hev g))
    rw [F.map_comp, hg]
  · rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom,
      PrelaxFunctor.map₂_eqToHom]
    exact key e₅ _ _

end StrictPseudofunctor

end CategoryTheory
