/-
Adjoints of 1-morphisms that intertwine a pair of mutually adjoint ones.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The adjoint as a corrector

Let `u : x ⟶ y` and `v : y ⟶ x` be adjoint to each other on both sides and let `t` be an
equivalence of `x`. If `u ≫ M ≅ t ≫ u` and `M ≫ v ≅ v ≫ t`, a right adjoint of `M` has the same
two properties for the inverse of `t`. Adjoints are recognised by a universal unit or counit.

* `nonempty_iso_of_unit_left`: a universal unit determines the left 1-morphism.
* `nonempty_iso_of_counit`: a universal counit determines the right 1-morphism.
* `nonempty_adjunction_of_iso_left`, `nonempty_adjunction_of_iso_right`: transport along an
  isomorphism.
* `exists_corrector_iso`: the corrector.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- If `g` has the left adjoint `f₀` and `j ↦ η ≫ j ▷ g` is bijective for `η : 𝟙 a ⟶ f ≫ g`,
then `f₀` is `f`. -/
theorem nonempty_iso_of_unit_left {f f₀ : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (hη : ∀ f' : a ⟶ b, Function.Bijective fun j : f ⟶ f' => η ≫ j ▷ g)
    (adj : f₀ ⊣ g) : Nonempty (f₀ ≅ f) := by
  have e : ∀ {f' : a ⟶ b} (j : f₀ ⟶ f'),
      adj.homEquiv₂ ((λ_ f₀).hom ≫ j) = adj.unit ≫ j ▷ g := by
    intro f' j
    rw [Adjunction.homEquiv₂_apply]
    bicategory
  have hinj : ∀ {f' : a ⟶ b} (j j' : f₀ ⟶ f'), adj.unit ≫ j ▷ g = adj.unit ≫ j' ▷ g → j = j' :=
    fun j j' h => (cancel_epi (λ_ f₀).hom).1
      (adj.homEquiv₂.injective ((e j).trans (h.trans (e j').symm)))
  let s : f₀ ⟶ f := (λ_ f₀).inv ≫ adj.homEquiv₂.symm η
  have hs : adj.unit ≫ s ▷ g = η := by
    rw [← e]
    simp [s]
  obtain ⟨r, hr⟩ := (hη f₀).2 adj.unit
  have hr' : η ≫ r ▷ g = adj.unit := hr
  refine ⟨s, r, hinj _ _ ?_, (hη f).1 ?_⟩
  · rw [comp_whiskerRight, reassoc_of% hs, hr', id_whiskerRight, comp_id]
  · simp only [comp_whiskerRight, reassoc_of% hr', hs, id_whiskerRight, comp_id]

/-- If `f` has the right adjoint `g₀` and `j ↦ j ▷ f ≫ ε` is bijective for `ε : g ≫ f ⟶ 𝟙 b`,
then `g₀` is `g`. -/
theorem nonempty_iso_of_counit {f : a ⟶ b} {g g₀ : b ⟶ a} (ε : g ≫ f ⟶ 𝟙 b)
    (hε : ∀ g' : b ⟶ a, Function.Bijective fun j : g' ⟶ g => j ▷ f ≫ ε)
    (adj : f ⊣ g₀) : Nonempty (g₀ ≅ g) := by
  have e : ∀ {g' : b ⟶ a} (j : g' ⟶ g₀),
      adj.homEquiv₂.symm (j ≫ (λ_ g₀).inv) = j ▷ f ≫ adj.counit := by
    intro g' j
    rw [Adjunction.homEquiv₂_symm_apply]
    bicategory
  have hinj : ∀ {g' : b ⟶ a} (j j' : g' ⟶ g₀),
      j ▷ f ≫ adj.counit = j' ▷ f ≫ adj.counit → j = j' :=
    fun j j' h => (cancel_mono (λ_ g₀).inv).1
      (adj.homEquiv₂.symm.injective ((e j).trans (h.trans (e j').symm)))
  let s : g ⟶ g₀ := adj.homEquiv₂ ε ≫ (λ_ g₀).hom
  have hs : s ▷ f ≫ adj.counit = ε := by
    rw [← e]
    simp [s]
  obtain ⟨r, hr⟩ := (hε g₀).2 adj.counit
  have hr' : r ▷ f ≫ ε = adj.counit := hr
  refine ⟨r, s, hinj _ _ ?_, (hε g).1 ?_⟩
  · simp only [comp_whiskerRight, assoc, hs, hr', id_whiskerRight, id_comp]
  · simp only [comp_whiskerRight, assoc, hr', hs, id_whiskerRight, id_comp]

/-- A 1-morphism isomorphic to a left adjoint is one, with the same right adjoint. -/
theorem nonempty_adjunction_of_iso_left {f f₀ : a ⟶ b} {g : b ⟶ a} (adj : f₀ ⊣ g) (i : f₀ ≅ f) :
    Nonempty (f ⊣ g) := by
  refine ⟨{ unit := adj.unit ≫ i.hom ▷ g, counit := g ◁ i.inv ≫ adj.counit,
            left_triangle := ?_, right_triangle := ?_ }⟩
  · calc leftZigzag (adj.unit ≫ i.hom ▷ g) (g ◁ i.inv ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ (i.hom ▷ (g ≫ f) ≫ f ◁ (g ◁ i.inv ≫ adj.counit)) := by bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f ≫ (f₀ ≫ g) ◁ i.inv) ⊗≫ f₀ ◁ adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = (λ_ f).hom ≫ (ρ_ f).inv := by rw [i.inv_hom_id]; bicategory
  · calc rightZigzag (adj.unit ≫ i.hom ▷ g) (g ◁ i.inv ≫ adj.counit)
        = g ◁ adj.unit ⊗≫ g ◁ ((i.hom ≫ i.inv) ▷ g) ⊗≫ adj.counit ▷ g := by bicategory
      _ = rightZigzag adj.unit adj.counit := by rw [i.hom_inv_id]; bicategory
      _ = (ρ_ g).hom ≫ (λ_ g).inv := adj.right_triangle

/-- A 1-morphism isomorphic to a right adjoint is one, with the same left adjoint. -/
theorem nonempty_adjunction_of_iso_right {f : a ⟶ b} {g g₀ : b ⟶ a} (adj : f ⊣ g₀) (i : g₀ ≅ g) :
    Nonempty (f ⊣ g) := by
  refine ⟨{ unit := adj.unit ≫ f ◁ i.hom, counit := i.inv ▷ f ≫ adj.counit,
            left_triangle := ?_, right_triangle := ?_ }⟩
  · calc leftZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ f ◁ ((i.hom ≫ i.inv) ▷ f) ⊗≫ f ◁ adj.counit := by bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [i.hom_inv_id]; bicategory
      _ = (λ_ f).hom ≫ (ρ_ f).inv := adj.left_triangle
  · calc rightZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = g ◁ adj.unit ⊗≫ ((g ≫ f) ◁ i.hom ≫ (i.inv ▷ f ≫ adj.counit) ▷ g) := by bicategory
      _ = 𝟙 _ ⊗≫ (g ◁ adj.unit ≫ i.inv ▷ (f ≫ g₀)) ⊗≫ adj.counit ▷ g₀ ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = (ρ_ g).hom ≫ (λ_ g).inv := by rw [i.inv_hom_id]; bicategory

section Corrector

variable {u : a ⟶ b} {v : b ⟶ a} {M N : b ⟶ b}

/-- **The corrector.** If `u` and `v` are adjoint on both sides and intertwine `M` with an
equivalence `t`, they intertwine a right adjoint of `M` with the inverse of `t`. -/
theorem exists_corrector_iso (huv : u ⊣ v) (hvu : v ⊣ u) (hM : M ⊣ N) {t t' : a ⟶ a}
    (ht : t ⊣ t') (h₁ : Nonempty (u ≫ M ≅ t ≫ u)) (h₂ : Nonempty (M ≫ v ≅ v ≫ t)) :
    Nonempty (u ≫ N ≅ t' ≫ u) ∧ Nonempty (N ≫ v ≅ v ≫ t') :=
  ⟨⟨conjugateIsoEquiv (hM.comp hvu) (hvu.comp ht) h₂.some.symm⟩,
    ⟨conjugateIsoEquiv (huv.comp hM) (ht.comp huv) h₁.some.symm⟩⟩

end Corrector

end BraidedDualizability.ThreeCells
