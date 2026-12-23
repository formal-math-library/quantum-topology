import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Strictly pivotal structures from laws on the units

In a strict 2-category with chosen right duals, the comparison cells of the duality 2-functor and
the double mate of a 2-cell are determined by the units of the adjunctions alone.  Thus a choice
of duals is strictly pivotal as soon as it is strict and involutive on 1-cells, its units are
nested on composites and trivial on identities, and every 2-cell slides through the units of the
duals.

## Main results

* `DefectTQFT.unit_comp_eq_iff`: a 2-cell is the conjugate of another iff the two agree after the
  units.
* `DefectTQFT.strictPivotalOfUnit`: the resulting strictly pivotal structure.
-/

open CategoryTheory Bicategory

universe w v u

namespace DefectTQFT

variable {B : Type u} [Bicategory.{w, v} B]

section Conjugate

variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- Whiskering with the left adjoint after the unit loses nothing: two 2-cells out of the right
adjoint that agree there are equal. -/
theorem eq_of_unit_comp_eq {r : d ⟶ c} {α α' : r₁ ⟶ r}
    (h : adj₁.unit ≫ l₁ ◁ α = adj₁.unit ≫ l₁ ◁ α') : α = α' := by
  have key : ∀ β : r₁ ⟶ r, β =
      (ρ_ _).inv ≫ r₁ ◁ (adj₁.unit ≫ l₁ ◁ β) ≫ (α_ _ _ _).inv ≫
        adj₁.counit ▷ r ≫ (λ_ _).hom := by
    intro β
    symm
    calc
      _ = 𝟙 _ ⊗≫ r₁ ◁ adj₁.unit ⊗≫ ((r₁ ≫ l₁) ◁ β ≫ adj₁.counit ▷ r) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ⊗≫ β := by
        rw [whisker_exchange]
        bicategory
      _ = β := by
        rw [adj₁.right_triangle]
        bicategory
  rw [key α, key α', h]

/-- `α` is the conjugate of `β` iff the two agree after the units of the adjunctions. -/
theorem unit_comp_eq_iff (β : l₂ ⟶ l₁) (α : r₁ ⟶ r₂) :
    adj₁.unit ≫ l₁ ◁ α = adj₂.unit ≫ β ▷ r₂ ↔ (Bicategory.conjugateEquiv adj₁ adj₂).symm α = β := by
  rw [Equiv.symm_apply_eq]
  constructor
  · intro h
    exact eq_of_unit_comp_eq adj₁ (h.trans (adj₁.unit_conjugateEquiv adj₂ β).symm)
  · rintro rfl
    exact adj₁.unit_conjugateEquiv adj₂ β

end Conjugate

variable [Bicategory.Strict B]

omit [Bicategory.Strict B] in
/-- If two adjunctions with the same right adjoint have units that differ by an equality of left
adjoints, their comparison cell is that equality. -/
theorem conjugateIsoEquiv_symm_refl_eq {c d : B} {l₁ l₂ : c ⟶ d} {r : d ⟶ c} (adj₁ : l₁ ⊣ r)
    (adj₂ : l₂ ⊣ r) (h : l₂ = l₁) (hu : adj₁.unit = adj₂.unit ≫ eqToHom (congrArg (· ≫ r) h)) :
    (Bicategory.conjugateIsoEquiv adj₁ adj₂).symm (Iso.refl r) = eqToIso h := by
  refine Iso.ext ?_
  simp only [Bicategory.conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom, eqToIso.hom]
  rw [← unit_comp_eq_iff]
  simp only [whiskerLeft_id, Category.comp_id, eqToHom_whiskerRight, hu]

/-- A choice of right duals that is strict and involutive on 1-cells, with units nested on
composites, trivial on identities and natural with respect to every 2-cell and its mate, is
strictly pivotal. -/
@[implicit_reducible]
def strictPivotalOfUnit (D : RightDuals B) (dual_id : ∀ a : B, D.dual (𝟙 a) = 𝟙 a)
    (dual_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), D.dual (f ≫ g) = D.dual g ≫ D.dual f)
    (dual_dual : ∀ {a b : B} (f : a ⟶ b), D.dual (D.dual f) = f)
    (unit_id : ∀ a : B, (D.adj (𝟙 a)).unit =
      (ρ_ (𝟙 a)).inv ≫ eqToHom (congrArg (· ≫ 𝟙 a) (dual_id a).symm))
    (unit_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), (D.adj (f ≫ g)).unit =
      ((D.adj g).comp (D.adj f)).unit ≫ eqToHom (congrArg (· ≫ f ≫ g) (dual_comp f g).symm))
    (unit_mate : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      (D.adj (D.dual g)).unit ≫ D.dual (D.dual g) ◁ D.mate η =
        (D.adj (D.dual f)).unit ≫
          (eqToHom (dual_dual f) ≫ η ≫ eqToHom (dual_dual g).symm) ▷ D.dual f) :
    StrictPivotal B where
  toRightDuals := D
  dual_id := dual_id
  dual_comp := dual_comp
  dual_dual := dual_dual
  dualCompIso_eq f g := conjugateIsoEquiv_symm_refl_eq _ _ (dual_comp f g).symm (unit_comp f g)
  dualIdIso_eq a := conjugateIsoEquiv_symm_refl_eq _ _ (dual_id a).symm (unit_id a)
  mate_mate η := (unit_comp_eq_iff _ _ _ _).1 (unit_mate η)

end DefectTQFT
