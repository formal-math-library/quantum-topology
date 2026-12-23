import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Extension of an adjunction along universal 1-morphisms

Let `F ⊣ G` be an adjunction between `a` and `a'`, let `j : a ⟶ t` and `j' : a' ⟶ t'`, and let
`f : t ⟶ t'` and `g : t' ⟶ t` extend `F ≫ j'` and `G ≫ j`.  If whiskering with `j` and `j'` is
surjective on the 2-morphisms that the unit and counit need and injective on the endomorphisms of
`f` and `g`, then `f` is left adjoint to `g`.  This is how an adjunction between colimit
preserving functors passes to a tensor product through its universal multilinear map.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main results

* `CategoryTheory.Bicategory.Adjunction.exists_extension`: the extension, with its unit.
* `CategoryTheory.Bicategory.Adjunction.exists_extension_counit`: with its counit as well.
* `CategoryTheory.Bicategory.Adjunction.mateEquiv_extension`: the mate of the square of left
  adjoints is the square of right adjoints, so it is invertible.
-/

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' t t' : B} {F : a ⟶ a'} {G : a' ⟶ a}
  {j : a ⟶ t} {j' : a' ⟶ t'} {f : t ⟶ t'} {g : t' ⟶ t}

/-- The 2-morphism that the extended unit restricts to. -/
def extensionUnit (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j') (β : j' ≫ g ≅ G ≫ j) :
    j ≫ 𝟙 t ⟶ j ≫ f ≫ g :=
  𝟙 _ ⊗≫ adj.unit ▷ j ⊗≫ F ◁ β.inv ⊗≫ α.inv ▷ g ⊗≫ 𝟙 _

/-- The 2-morphism that the extended counit restricts to. -/
def extensionCounit (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j') (β : j' ≫ g ≅ G ≫ j) :
    j' ≫ g ≫ f ⟶ j' ≫ 𝟙 t' :=
  𝟙 _ ⊗≫ β.hom ▷ f ⊗≫ G ◁ α.hom ⊗≫ adj.counit ▷ j' ⊗≫ 𝟙 _

/-- The extended counit written with associators and unitors. -/
theorem extensionCounit_eq (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j') (β : j' ≫ g ≅ G ≫ j) :
    extensionCounit adj α β = (α_ j' g f).inv ≫ β.hom ▷ f ≫ (α_ G j f).hom ≫ G ◁ α.hom ≫
      (α_ G F j').inv ≫ adj.counit ▷ j' ≫ (λ_ j').hom ≫ (ρ_ j').inv := by
  rw [extensionCounit]
  bicategory

theorem whiskerLeft_leftZigzag_extension (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j')
    (β : j' ≫ g ≅ G ≫ j) {η : 𝟙 t ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 t'}
    (hη : j ◁ η = extensionUnit adj α β) (hε : j' ◁ ε = extensionCounit adj α β) :
    j ◁ leftZigzag η ε = j ◁ ((λ_ f).hom ≫ (ρ_ f).inv) :=
  calc
    _ = 𝟙 _ ⊗≫ (j ◁ η) ▷ f ⊗≫ (j ≫ f) ◁ ε ⊗≫ 𝟙 _ := by
      dsimp only [leftZigzag]
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ j ▷ f ⊗≫ F ◁ β.inv ▷ f ⊗≫
          (α.inv ▷ (g ≫ f) ≫ (j ≫ f) ◁ ε) ⊗≫ 𝟙 _ := by
      rw [hη, extensionUnit]
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ j ▷ f ⊗≫ F ◁ β.inv ▷ f ⊗≫ F ◁ (j' ◁ ε) ⊗≫ α.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ j ▷ f ⊗≫ F ◁ ((β.inv ≫ β.hom) ▷ f) ⊗≫ F ◁ G ◁ α.hom ⊗≫
          F ◁ adj.counit ▷ j' ⊗≫ α.inv ⊗≫ 𝟙 _ := by
      rw [hε, extensionCounit]
      bicategory
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ (j ≫ f) ≫ (F ≫ G) ◁ α.hom) ⊗≫
          F ◁ adj.counit ▷ j' ⊗≫ α.inv ⊗≫ 𝟙 _ := by
      rw [β.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ α.hom ⊗≫ leftZigzag adj.unit adj.counit ▷ j' ⊗≫ α.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      dsimp only [leftZigzag]
      bicategory
    _ = 𝟙 _ ⊗≫ (α.hom ≫ α.inv) ⊗≫ 𝟙 _ := by
      rw [adj.left_triangle]
      bicategory
    _ = _ := by
      rw [α.hom_inv_id]
      bicategory

theorem whiskerLeft_rightZigzag_extension (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j')
    (β : j' ≫ g ≅ G ≫ j) {η : 𝟙 t ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 t'}
    (hη : j ◁ η = extensionUnit adj α β) (hε : j' ◁ ε = extensionCounit adj α β) :
    j' ◁ rightZigzag η ε = j' ◁ ((ρ_ g).hom ≫ (λ_ g).inv) :=
  calc
    _ = 𝟙 _ ⊗≫ ((β.hom ≫ β.inv) ▷ 𝟙 t ≫ (j' ≫ g) ◁ η) ⊗≫ (j' ◁ ε) ▷ g ⊗≫ 𝟙 _ := by
      rw [β.hom_inv_id]
      dsimp only [rightZigzag]
      bicategory
    _ = 𝟙 _ ⊗≫ β.hom ⊗≫ (β.inv ▷ 𝟙 t ≫ (j' ≫ g) ◁ η) ⊗≫ (j' ◁ ε) ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ β.hom ⊗≫ G ◁ (j ◁ η) ⊗≫ β.inv ▷ (f ≫ g) ⊗≫ (j' ◁ ε) ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ β.hom ⊗≫ G ◁ (j ◁ η) ⊗≫ (β.inv ≫ β.hom) ▷ (f ≫ g) ⊗≫
          G ◁ α.hom ▷ g ⊗≫ adj.counit ▷ j' ▷ g ⊗≫ 𝟙 _ := by
      rw [hε, extensionCounit]
      bicategory
    _ = 𝟙 _ ⊗≫ β.hom ⊗≫ G ◁ adj.unit ▷ j ⊗≫ G ◁ F ◁ β.inv ⊗≫
          G ◁ ((α.inv ≫ α.hom) ▷ g) ⊗≫ adj.counit ▷ j' ▷ g ⊗≫ 𝟙 _ := by
      rw [β.inv_hom_id, hη, extensionUnit]
      bicategory
    _ = 𝟙 _ ⊗≫ β.hom ⊗≫ G ◁ adj.unit ▷ j ⊗≫
          ((G ≫ F) ◁ β.inv ≫ adj.counit ▷ (j' ≫ g)) ⊗≫ 𝟙 _ := by
      rw [α.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ β.hom ⊗≫ rightZigzag adj.unit adj.counit ▷ j ⊗≫ β.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [rightZigzag]
      bicategory
    _ = 𝟙 _ ⊗≫ (β.hom ≫ β.inv) ⊗≫ 𝟙 _ := by
      rw [adj.right_triangle]
      bicategory
    _ = _ := by
      rw [β.hom_inv_id]
      bicategory

/-- **An adjunction extends along universal 1-morphisms, with unit and counit.**  If `f` and `g`
restrict to the left and right adjoint, the 2-morphisms of the unit and counit lift and
endomorphisms of `f` and `g` are seen on `j` and `j'`, then `f ⊣ g`, with the lifted unit and
counit. -/
theorem exists_extension_counit (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j') (β : j' ≫ g ≅ G ≫ j)
    (hη : Function.Surjective fun φ : 𝟙 t ⟶ f ≫ g => j ◁ φ)
    (hε : Function.Surjective fun φ : g ≫ f ⟶ 𝟙 t' => j' ◁ φ)
    (hf : Function.Injective fun φ : f ⟶ f => j ◁ φ)
    (hg : Function.Injective fun φ : g ⟶ g => j' ◁ φ) :
    ∃ adj' : f ⊣ g, j ◁ adj'.unit = extensionUnit adj α β ∧
      j' ◁ adj'.counit = extensionCounit adj α β := by
  obtain ⟨η, hη⟩ := hη (extensionUnit adj α β)
  obtain ⟨ε, hε⟩ := hε (extensionCounit adj α β)
  refine ⟨⟨η, ε, ?_, ?_⟩, hη, hε⟩
  · refine (cancel_epi (λ_ f).inv).1 ((cancel_mono (ρ_ f).hom).1 (hf ?_))
    simp only [whiskerLeft_comp, whiskerLeft_leftZigzag_extension adj α β hη hε]
  · refine (cancel_epi (ρ_ g).inv).1 ((cancel_mono (λ_ g).hom).1 (hg ?_))
    simp only [whiskerLeft_comp, whiskerLeft_rightZigzag_extension adj α β hη hε]

/-- **An adjunction extends along universal 1-morphisms.**  The form that records only the unit. -/
theorem exists_extension (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j') (β : j' ≫ g ≅ G ≫ j)
    (hη : Function.Surjective fun φ : 𝟙 t ⟶ f ≫ g => j ◁ φ)
    (hε : Function.Surjective fun φ : g ≫ f ⟶ 𝟙 t' => j' ◁ φ)
    (hf : Function.Injective fun φ : f ⟶ f => j ◁ φ)
    (hg : Function.Injective fun φ : g ⟶ g => j' ◁ φ) :
    ∃ adj' : f ⊣ g, j ◁ adj'.unit = extensionUnit adj α β :=
  let ⟨adj', h, _⟩ := exists_extension_counit adj α β hη hε hf hg
  ⟨adj', h⟩

/-- **The mate of the left square is the right square.**  So the canonical comparison of the
restricted right adjoints is invertible. -/
theorem mateEquiv_extension (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j') (β : j' ≫ g ≅ G ≫ j)
    (adj' : f ⊣ g) (hη : j ◁ adj'.unit = extensionUnit adj α β) :
    mateEquiv adj adj' α.hom = β.inv :=
  calc
    _ = 𝟙 _ ⊗≫ G ◁ (j ◁ adj'.unit) ⊗≫ G ◁ α.hom ▷ g ⊗≫ adj.counit ▷ (j' ≫ g) ⊗≫ 𝟙 _ := by
      rw [mateEquiv_apply']
      bicategory
    _ = 𝟙 _ ⊗≫ G ◁ adj.unit ▷ j ⊗≫ G ◁ F ◁ β.inv ⊗≫
          G ◁ ((α.inv ≫ α.hom) ▷ g) ⊗≫ adj.counit ▷ (j' ≫ g) ⊗≫ 𝟙 _ := by
      rw [hη, extensionUnit]
      bicategory
    _ = 𝟙 _ ⊗≫ G ◁ adj.unit ▷ j ⊗≫
          ((G ≫ F) ◁ β.inv ≫ adj.counit ▷ (j' ≫ g)) ⊗≫ 𝟙 _ := by
      rw [α.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ j ⊗≫ β.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [rightZigzag]
      bicategory
    _ = _ := by
      rw [adj.right_triangle]
      bicategory

end CategoryTheory.Bicategory.Adjunction
