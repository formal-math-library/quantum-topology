import Canon.CategoryTheory.Bicategory.AdjointEquivalence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Order.Fin.Basic

/-!
# Tests for adjoint equivalences in a bicategory

* The identity adjunction is an adjoint equivalence, composites of adjoint equivalences are
  adjoint equivalences, and the inverses of the unit and the counit make `g` left adjoint to `f`.
* Dictionary with Mathlib's `CategoryTheory.Bicategory.Equivalence`, the structure of adjoint
  equivalences between two objects: the adjunctions that are adjoint equivalences are exactly
  the underlying adjunctions of its terms.
* In the bicategory of categories the notion reads: unit and counit are natural isomorphisms; an
  equivalence of categories gives one, and then the left adjoint is an equivalence.
* Two adjunctions between the ordinals `1` and `2` that are not adjoint equivalences although
  one of the two conditions holds: a reflection (invertible counit) and a coreflection
  (invertible unit).
-/

namespace CategoryTheory.Bicategory

universe w v u

section general

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The identity adjunction `𝟙 a ⊣ 𝟙 a` is an adjoint equivalence. -/
theorem isAdjointEquivalence_id (a : B) : IsAdjointEquivalence (Adjunction.id a) :=
  ⟨inferInstanceAs (IsIso (ρ_ (𝟙 a)).inv), inferInstanceAs (IsIso (ρ_ (𝟙 a)).hom)⟩

/-- The adjunction underlying a term of Mathlib's structure of adjoint equivalences. -/
def Equivalence.adjunction (e : a ≌ b) : e.hom ⊣ e.inv where
  unit := e.unit.hom
  counit := e.counit.hom
  left_triangle := e.left_triangle_hom
  right_triangle := e.right_triangle_hom

/-- The adjunction underlying a term of Mathlib's `Bicategory.Equivalence` is an adjoint
equivalence. -/
theorem Equivalence.isAdjointEquivalence_adjunction (e : a ≌ b) :
    IsAdjointEquivalence e.adjunction :=
  ⟨e.unit.isIso_hom, e.counit.isIso_hom⟩

/-- An adjoint equivalence, as a term of Mathlib's `Bicategory.Equivalence`. -/
noncomputable def IsAdjointEquivalence.equivalence {adj : f ⊣ g}
    (h : IsAdjointEquivalence adj) : a ≌ b where
  hom := f
  inv := g
  unit := @asIso _ _ _ _ adj.unit h.1
  counit := @asIso _ _ _ _ adj.counit h.2
  left_triangle := Iso.ext adj.left_triangle

/-- Passing to Mathlib's structure and back returns the adjunction. -/
theorem IsAdjointEquivalence.adjunction_equivalence {adj : f ⊣ g}
    (h : IsAdjointEquivalence adj) : h.equivalence.adjunction = adj :=
  rfl

/-- An adjunction is an adjoint equivalence exactly when its unit and its counit are the
underlying 2-morphisms of isomorphisms. -/
theorem isAdjointEquivalence_iff_exists_iso (adj : f ⊣ g) :
    IsAdjointEquivalence adj ↔
      ∃ (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b), η.hom = adj.unit ∧ ε.hom = adj.counit := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨asIso adj.unit, asIso adj.counit, rfl, rfl⟩
  · rintro ⟨η, ε, h₁, h₂⟩
    exact ⟨h₁ ▸ η.isIso_hom, h₂ ▸ ε.isIso_hom⟩

/-- In an adjoint equivalence the inverses of the counit and of the unit make `g` left adjoint
to `f`, and this adjunction is again an adjoint equivalence. -/
theorem IsAdjointEquivalence.exists_symm {adj : f ⊣ g}
    (h : IsAdjointEquivalence adj) :
    ∃ adj' : g ⊣ f, adj'.unit ≫ adj.counit = 𝟙 _ ∧ adj.unit ≫ adj'.counit = 𝟙 _ ∧
      IsAdjointEquivalence adj' := by
  obtain ⟨h₁, h₂⟩ := h
  let η := asIso adj.unit
  let ε := asIso adj.counit
  have hl : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm := Iso.ext adj.left_triangle
  have hr : rightZigzagIso η ε = ρ_ g ≪≫ (λ_ g).symm := Iso.ext adj.right_triangle
  refine ⟨⟨ε.inv, η.inv, ?_, ?_⟩, ε.inv_hom_id, η.hom_inv_id, ε.isIso_inv, η.isIso_inv⟩
  · rw [← rightZigzagIso_inv, hr]
    simp
  · rw [← leftZigzagIso_inv, hl]
    simp

/-- The composite of two adjoint equivalences is an adjoint equivalence. -/
theorem IsAdjointEquivalence.comp {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    {adj₁ : f₁ ⊣ g₁} {adj₂ : f₂ ⊣ g₂} (h₁ : IsAdjointEquivalence adj₁)
    (h₂ : IsAdjointEquivalence adj₂) : IsAdjointEquivalence (adj₁.comp adj₂) := by
  obtain ⟨u₁, c₁⟩ := h₁
  obtain ⟨u₂, c₂⟩ := h₂
  constructor
  · show IsIso (adj₁.unit ⊗≫ f₁ ◁ adj₂.unit ▷ g₁ ⊗≫ 𝟙 _)
    dsimp only [bicategoricalComp]
    infer_instance
  · show IsIso (𝟙 _ ⊗≫ g₂ ◁ adj₁.counit ▷ f₂ ⊗≫ adj₂.counit)
    dsimp only [bicategoricalComp]
    infer_instance

end general

section cat

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D} {G : D ⥤ C}

/-- A natural transformation is invertible as a 2-morphism of the bicategory of categories
exactly when it is a natural isomorphism. -/
theorem isIso_toCatHom₂_iff {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) : IsIso α.toCatHom₂ ↔ IsIso α := by
  constructor
  · intro h
    exact (Cat.Hom.toNatIso (asIso α.toCatHom₂)).isIso_hom
  · intro h
    exact (Cat.Hom.isoMk (asIso α)).isIso_hom

/-- In the bicategory of categories: an adjunction of functors is an adjoint equivalence
exactly when its unit and its counit are natural isomorphisms. -/
theorem isAdjointEquivalence_toCat_iff (adj : F ⊣ G) :
    IsAdjointEquivalence adj.toCat ↔ IsIso adj.unit ∧ IsIso adj.counit :=
  and_congr (isIso_toCatHom₂_iff adj.unit) (isIso_toCatHom₂_iff adj.counit)

/-- An equivalence of categories, with its unit and counit, is an adjoint equivalence in the
bicategory of categories. -/
theorem isAdjointEquivalence_toCat_equivalence (e : C ≌ D) :
    IsAdjointEquivalence e.toAdjunction.toCat :=
  (isAdjointEquivalence_toCat_iff _).2
    ⟨inferInstanceAs (IsIso e.unitIso.hom), inferInstanceAs (IsIso e.counitIso.hom)⟩

/-- The left adjoint of an adjoint equivalence of categories is an equivalence of categories. -/
theorem isEquivalence_of_isAdjointEquivalence_toCat (adj : F ⊣ G)
    (h : IsAdjointEquivalence adj.toCat) : F.IsEquivalence := by
  obtain ⟨h₁, h₂⟩ := (isAdjointEquivalence_toCat_iff adj).1 h
  exact adj.toEquivalence.isEquivalence_functor

end cat

section ordinals

/-- The unique monotone map from the ordinal `2 = {0 < 1}` to the ordinal `1 = {0}`. -/
def bang : Fin 2 → Fin 1 :=
  fun _ => 0

/-- The map from the ordinal `1` to the ordinal `2` that picks the top element. -/
def pickTop : Fin 1 → Fin 2 :=
  fun _ => 1

/-- The map from the ordinal `1` to the ordinal `2` that picks the bottom element. -/
def pickBot : Fin 1 → Fin 2 :=
  fun _ => 0

/-- Collapsing `2` to a point is left adjoint to picking the top element. -/
theorem gc_bang_pickTop : GaloisConnection bang pickTop := by
  unfold GaloisConnection
  decide

/-- Picking the bottom element is left adjoint to collapsing `2` to a point. -/
theorem gc_pickBot_bang : GaloisConnection pickBot bang := by
  unfold GaloisConnection
  decide

/-- In a preorder, seen as a category, a morphism `x ⟶ y` with `¬ y ≤ x` is not invertible. -/
theorem not_isIso_of_not_le {α : Type*} [Preorder α] {x y : α} (f : x ⟶ y) (h : ¬ y ≤ x) :
    ¬ IsIso f :=
  fun _ => h (leOfHom (inv f))

/-- Every morphism of the ordinal `1`, seen as a category, is invertible. -/
theorem isIso_of_fin_one {x y : Fin 1} (f : x ⟶ y) : IsIso f :=
  ⟨⟨homOfLE (le_of_eq (Subsingleton.elim _ _)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The reflection of the ordinal `2` onto its top element: the counit is invertible, the unit
is not (its component at `0` is the non-invertible arrow `0 ⟶ 1`). -/
theorem reflection_isIso_counit_not_isIso_unit :
    IsIso gc_bang_pickTop.adjunction.toCat.counit ∧
      ¬ IsIso gc_bang_pickTop.adjunction.toCat.unit := by
  constructor
  · refine (isIso_toCatHom₂_iff gc_bang_pickTop.adjunction.counit).2 ?_
    have : ∀ X, IsIso (gc_bang_pickTop.adjunction.counit.app X) := fun X => isIso_of_fin_one _
    exact NatIso.isIso_of_isIso_app _
  · intro h
    have := (isIso_toCatHom₂_iff gc_bang_pickTop.adjunction.unit).1 h
    exact not_isIso_of_not_le (gc_bang_pickTop.adjunction.unit.app 0)
      (show ¬ pickTop (bang 0) ≤ 0 by decide) inferInstance

/-- The reflection of the ordinal `2` onto its top element is an adjunction in the bicategory of
categories that is not an adjoint equivalence, although its counit is invertible. -/
theorem reflection_not_isAdjointEquivalence :
    ¬ IsAdjointEquivalence gc_bang_pickTop.adjunction.toCat :=
  fun h => reflection_isIso_counit_not_isIso_unit.2 h.1

/-- The coreflection of the ordinal `2` onto its bottom element: the unit is invertible, the
counit is not (its component at `1` is the non-invertible arrow `0 ⟶ 1`). -/
theorem coreflection_isIso_unit_not_isIso_counit :
    IsIso gc_pickBot_bang.adjunction.toCat.unit ∧
      ¬ IsIso gc_pickBot_bang.adjunction.toCat.counit := by
  constructor
  · refine (isIso_toCatHom₂_iff gc_pickBot_bang.adjunction.unit).2 ?_
    have : ∀ X, IsIso (gc_pickBot_bang.adjunction.unit.app X) := fun X => isIso_of_fin_one _
    exact NatIso.isIso_of_isIso_app _
  · intro h
    have := (isIso_toCatHom₂_iff gc_pickBot_bang.adjunction.counit).1 h
    exact not_isIso_of_not_le (gc_pickBot_bang.adjunction.counit.app 1)
      (show ¬ 1 ≤ pickBot (bang 1) by decide) inferInstance

/-- The coreflection of the ordinal `2` onto its bottom element is an adjunction in the
bicategory of categories that is not an adjoint equivalence, although its unit is invertible. -/
theorem coreflection_not_isAdjointEquivalence :
    ¬ IsAdjointEquivalence gc_pickBot_bang.adjunction.toCat :=
  fun h => coreflection_isIso_unit_not_isIso_counit.2 h.2

end ordinals

end CategoryTheory.Bicategory
