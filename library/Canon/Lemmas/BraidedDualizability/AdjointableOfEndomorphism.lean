/-
Zigzags and 2-morphisms of the composites of their two 1-morphisms.
-/
import Canon.Lemmas.BraidedDualizability.ThreeCells.BinaryAdjoint

/-!
# Moving zigzags across 2-morphisms

Let `f : a ⟶ b` and `g : b ⟶ a` be 1-morphisms of a bicategory with a candidate unit `η` and a
candidate counit `ε`. The zigzag of `η` and `ε` can be moved across 2-morphisms `E ≫ f ⟶ f` and
`f ⟶ f ≫ E` that agree with 2-morphisms of `g` under the counit or over the unit, whatever the
associator is.

* `exists_factor_unit_right`: factorisations of 2-morphisms from a left adjoint into `f ≫ g`.
* `comp_zigzag_eq`, `zigzag_comp_eq`: the two ways of moving the zigzag.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

section LeftComposite

variable (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)

/-- If `E` is a left adjoint, every 2-morphism `E ⟶ f ≫ g` is the unit followed by a 2-morphism
`g ≫ E ⟶ g`. -/
theorem exists_factor_unit_right
    (hη : ∀ g' : b ⟶ a, Function.Surjective fun j : g ⟶ g' => η ≫ f ◁ j)
    (E : a ⟶ a) [IsLeftAdjoint E] (φ : E ⟶ f ≫ g) :
    ∃ k : g ≫ E ⟶ g, φ = (λ_ E).inv ≫ η ▷ E ≫ (α_ f g E).hom ≫ f ◁ k := by
  let adj := Adjunction.ofIsLeftAdjoint E
  obtain ⟨j, hj⟩ := hη (g ≫ rightAdjoint E)
    (adj.unit ≫ φ ▷ rightAdjoint E ≫ (α_ f g (rightAdjoint E)).hom)
  refine ⟨j ▷ E ≫ (α_ g (rightAdjoint E) E).hom ≫ g ◁ adj.counit ≫ (ρ_ g).hom, ?_⟩
  have hj' : η ≫ f ◁ j =
      adj.unit ≫ φ ▷ rightAdjoint E ≫ (α_ f g (rightAdjoint E)).hom := hj
  symm
  calc (λ_ E).inv ≫ η ▷ E ≫ (α_ f g E).hom ≫
        f ◁ (j ▷ E ≫ (α_ g (rightAdjoint E) E).hom ≫ g ◁ adj.counit ≫ (ρ_ g).hom)
      = 𝟙 E ⊗≫ (η ≫ f ◁ j) ▷ E ⊗≫ f ◁ g ◁ adj.counit ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 E ⊗≫ adj.unit ▷ E ⊗≫
          (φ ▷ (rightAdjoint E ≫ E) ≫ (f ≫ g) ◁ adj.counit) ⊗≫ 𝟙 _ := by
        rw [hj']; bicategory
    _ = 𝟙 E ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ φ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = φ := by rw [adj.left_triangle]; bicategory

/-- If two 2-morphisms `h : E ≫ f ⟶ f` and `k : g ≫ E ⟶ g` agree under the counit, then `h`
followed by the zigzag is the 2-morphism `E ⟶ f ≫ g` of `k` followed by the counit. -/
theorem comp_zigzag_eq {E : a ⟶ a} (h : E ≫ f ⟶ f) (k : g ≫ E ⟶ g)
    (hk : k ▷ f ≫ ε = (α_ g E f).hom ≫ g ◁ h ≫ ε) :
    h ≫ zigzag η ε =
      ((λ_ E).inv ≫ η ▷ E ≫ (α_ f g E).hom ≫ f ◁ k) ▷ f ≫
        (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom := by
  symm
  calc ((λ_ E).inv ≫ η ▷ E ≫ (α_ f g E).hom ≫ f ◁ k) ▷ f ≫
        (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom
      = 𝟙 _ ⊗≫ η ▷ E ▷ f ⊗≫ f ◁ (k ▷ f ≫ ε) ⊗≫ 𝟙 f := by bicategory
    _ = 𝟙 _ ⊗≫ (η ▷ (E ≫ f) ≫ (f ≫ g) ◁ h) ⊗≫ f ◁ ε ⊗≫ 𝟙 f := by
        rw [hk]; bicategory
    _ = h ≫ zigzag η ε := by
        rw [← whisker_exchange]; simp only [zigzag]; bicategory

end LeftComposite

section RightComposite

variable (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)

/-- If two 2-morphisms `h : f ⟶ f ≫ E` and `k : g ⟶ E ≫ g` agree over the unit, then the zigzag
followed by `h` is the unit followed by the 2-morphism `g ≫ f ⟶ E` of `k`. -/
theorem zigzag_comp_eq {E : b ⟶ b} (h : f ⟶ f ≫ E) (k : g ⟶ E ≫ g)
    (hk : η ≫ f ◁ k = η ≫ h ▷ g ≫ (α_ f E g).hom) :
    zigzag η ε ≫ h =
      ((λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom) ≫
        f ◁ (k ▷ f ≫ (α_ E g f).hom ≫ E ◁ ε ≫ (ρ_ E).hom) := by
  symm
  calc ((λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom) ≫
        f ◁ (k ▷ f ≫ (α_ E g f).hom ≫ E ◁ ε ≫ (ρ_ E).hom)
      = 𝟙 f ⊗≫ (η ≫ f ◁ k) ▷ f ⊗≫ f ◁ E ◁ ε ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 f ⊗≫ η ▷ f ⊗≫ (h ▷ (g ≫ f) ≫ (f ≫ E) ◁ ε) ⊗≫ 𝟙 _ := by
        rw [hk]; bicategory
    _ = zigzag η ε ≫ h := by
        rw [← whisker_exchange]; simp only [zigzag]; bicategory

end RightComposite

end BraidedDualizability.ThreeCells
