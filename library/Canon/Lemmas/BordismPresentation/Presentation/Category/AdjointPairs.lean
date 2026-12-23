/-
Comparison of two two-sided adjoints of one functor.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Transpose
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Two two-sided adjoints of a functor

Let `F ⊣ R ⊣ F` and `F ⊣ R₂ ⊣ F`, and `δ : R ≅ R₂` the comparison of the right adjoints.

* `CategoryOfModularObject.rightAdjointUniq_comp_counit`: if transposition is the same for both,
  `δ` carries one counit of the left adjunctions to the other.
* `CategoryOfModularObject.unit_comp_map_rightAdjointUniq`,
  `CategoryOfModularObject.rightAdjointUniq_comp_counit_of_unit`: for the left adjunctions, the
  units correspond under `δ` exactly when the counits do.
* `CategoryOfModularObject.transpose_eq_of_generates`: transpositions are equal if they are so
  between the members of a generating family.
-/

universe v v' u u' w

open CategoryTheory

namespace BordismPresentation

namespace CategoryOfModularObject

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {R R₂ : D ⥤ C}
  (adj : F ⊣ R) (adj' : R ⊣ F) (adj₂ : F ⊣ R₂) (adj₂' : R₂ ⊣ F)

/-- If transposition is the same for two two-sided adjoints, the comparison of the right adjoints
carries the counit of one left adjunction to that of the other. -/
theorem rightAdjointUniq_comp_counit
    (h : ∀ {P Q : C} (G : F.obj P ⟶ F.obj Q),
      transpose adj adj' G = transpose adj₂ adj₂' G) (Q : C) :
    (adj.rightAdjointUniq adj₂).hom.app (F.obj Q) ≫ adj₂'.counit.app Q = adj'.counit.app Q := by
  have h1 := h (adj.counit.app (F.obj Q))
  simp only [transpose] at h1
  rw [← Adjunction.unit_rightAdjointUniq_hom_app adj adj₂ (R.obj (F.obj Q))] at h1
  simp only [Category.assoc] at h1
  have hn := (adj.rightAdjointUniq adj₂).hom.naturality (adj.counit.app (F.obj Q))
  simp only [Functor.id_obj, Functor.comp_obj] at hn
  rw [← reassoc_of% hn, adj.right_triangle_components_assoc,
    adj.right_triangle_components_assoc] at h1
  exact h1.symm

/-- Corresponding counits of the left adjunctions give corresponding units. -/
theorem unit_comp_map_rightAdjointUniq
    (h : ∀ Q, (adj.rightAdjointUniq adj₂).hom.app (F.obj Q) ≫ adj₂'.counit.app Q =
      adj'.counit.app Q) (y : D) :
    adj'.unit.app y ≫ F.map ((adj.rightAdjointUniq adj₂).hom.app y) = adj₂'.unit.app y := by
  refine (adj₂'.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [← cancel_epi ((adj.rightAdjointUniq adj₂).hom.app y)]
  have hn := (adj.rightAdjointUniq adj₂).hom.naturality (adj'.unit.app y)
  simp only [Functor.id_obj, Functor.comp_obj] at hn
  erw [adj₂'.left_triangle_components, Category.comp_id]
  rw [← reassoc_of% hn,
    Adjunction.counit_naturality, reassoc_of% h, adj'.left_triangle_components_assoc]

/-- Corresponding units of the left adjunctions give corresponding counits. -/
theorem rightAdjointUniq_comp_counit_of_unit
    (h : ∀ y, adj'.unit.app y ≫ F.map ((adj.rightAdjointUniq adj₂).hom.app y) =
      adj₂'.unit.app y) (Q : C) :
    (adj.rightAdjointUniq adj₂).hom.app (F.obj Q) ≫ adj₂'.counit.app Q = adj'.counit.app Q := by
  refine (adj'.homEquiv _ _).injective ?_
  simp [Adjunction.homEquiv_unit, reassoc_of% (h (F.obj Q))]

section Generates

variable [Preadditive C]

/-- Transpositions are equal if they are so between the members of a generating family. -/
theorem transpose_eq_of_generates {I : Type w} {X : I → C}
    (hgen : ∀ P : C, ∃ (n : ℕ) (j : Fin n → I) (p : ∀ i, P ⟶ X (j i)) (t : ∀ i, X (j i) ⟶ P),
      ∑ i, p i ≫ t i = 𝟙 P)
    (h : ∀ i i' (G : F.obj (X i) ⟶ F.obj (X i')),
      transpose adj adj' G = transpose adj₂ adj₂' G) {P Q : C} (G : F.obj P ⟶ F.obj Q) :
    transpose adj adj' G = transpose adj₂ adj₂' G := by
  obtain ⟨n, j, p, t, hpt⟩ := hgen P
  obtain ⟨n', j', p', t', hpt'⟩ := hgen Q
  rw [← Category.id_comp (transpose adj adj' G), ← Category.comp_id (transpose adj adj' G),
    ← Category.id_comp (transpose adj₂ adj₂' G), ← Category.comp_id (transpose adj₂ adj₂' G),
    ← hpt, ← hpt']
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e := h _ _ (F.map (t b) ≫ G ≫ F.map (p' a))
  rw [transpose_map_comp_map, transpose_map_comp_map] at e
  simp only [Category.assoc]
  rw [reassoc_of% e]

end Generates

end CategoryOfModularObject

end BordismPresentation
