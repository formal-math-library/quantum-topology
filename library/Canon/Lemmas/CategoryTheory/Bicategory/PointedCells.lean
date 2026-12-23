/-
Identities for 2-morphisms out of composites with a fixed 1-morphism.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Pointed 2-morphisms in bicategories

Let 1-morphisms `p : v ⟶ a`, `q : v ⟶ b` point two objects. A 2-morphism `q ⟶ p ≫ f` points a
1-morphism `f : a ⟶ b`; pointings of identities and composites go to those of their images under
a pseudofunctor. An adjunction of an invertible 1-morphism has invertible unit and counit.

* `CategoryTheory.Pseudofunctor.map₂_rightUnitor_inv_comp_mapComp_hom`,
  `map₂_comp_whiskerRight_comp_mapComp_hom`: images of pointings.
* `CategoryTheory.Bicategory.Adjunction.isIso_unit_counit`: invertible units and counits.
* `CategoryTheory.Pseudofunctor.isIso_map₂_of_mapAdjunction`: those with invertible images.
-/

universe w w' v v' u u'

namespace CategoryTheory

open Bicategory

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {o a b : B}

/-- The unitors cancel around a 2-morphism. -/
theorem rightUnitor_inv_comp_whiskerRight_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (ρ_ f).inv ≫ η ▷ 𝟙 b ≫ (ρ_ g).hom ≫ θ = η ≫ θ := by
  simp

/-- The unitors cancel around a pointing and a 2-morphism between composites with identities. -/
theorem rightUnitor_inv_comp_pointing {p : o ⟶ a} {q r : o ⟶ b} {f g : a ⟶ b} (γ : q ⟶ r)
    (μ : r ⟶ p ≫ f) (e : f ≫ 𝟙 b ⟶ 𝟙 a ≫ g) :
    (ρ_ q).inv ≫ γ ▷ 𝟙 b ≫ μ ▷ 𝟙 b ≫ (α_ p f (𝟙 b)).hom ≫ p ◁ e ≫ (α_ p (𝟙 a) g).inv ≫
        (ρ_ p).hom ▷ g =
      γ ≫ μ ≫ p ◁ ((ρ_ f).inv ≫ e ≫ (λ_ g).hom) := by
  simp

/-- A square of 2-morphisms between composites with identities gives one without them. -/
theorem unitors_comp_eq {f f' g g' : a ⟶ b} {e : f ≫ 𝟙 b ⟶ 𝟙 a ≫ g} {e' : f' ≫ 𝟙 b ⟶ 𝟙 a ≫ g'}
    {θ : f ⟶ f'} {μ : g ⟶ g'} (h : e ≫ 𝟙 a ◁ μ = θ ▷ 𝟙 b ≫ e') :
    ((ρ_ f).inv ≫ e ≫ (λ_ g).hom) ≫ μ = θ ≫ (ρ_ f').inv ≫ e' ≫ (λ_ g').hom := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, reassoc_of% h,
    rightUnitor_inv_naturality_assoc]

/-- An adjunction of an invertible 1-morphism has invertible unit and counit. -/
theorem Adjunction.isIso_unit_counit {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (η : 𝟙 a ≅ f ≫ g')
    (ε : g' ≫ f ≅ 𝟙 b) : IsIso adj.unit ∧ IsIso adj.counit := by
  let e := Equivalence.mkOfAdjointifyCounit η ε
  let adj' : f ⊣ g' := ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  have : IsIso adj'.unit := inferInstanceAs (IsIso e.unit.hom)
  have : IsIso adj'.counit := inferInstanceAs (IsIso e.counit.hom)
  obtain ⟨ι, hι⟩ : ∃ ι : g ≅ g', ι.hom = conjugateEquiv adj adj' (𝟙 f) :=
    ⟨conjugateIsoEquiv adj adj' (Iso.refl f), rfl⟩
  have h₁ : adj.unit ≫ f ◁ ι.hom = adj'.unit := by
    simpa [hι] using Adjunction.unit_conjugateEquiv adj adj' (𝟙 f)
  have h₂ : ι.hom ▷ f ≫ adj'.counit = adj.counit := by
    simpa [hι] using Adjunction.conjugateEquiv_counit adj adj' (𝟙 f)
  exact ⟨IsIso.of_isIso_fac_right h₁, h₂ ▸ inferInstance⟩

end Bicategory

namespace Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C] (G : B ⥤ᵖ C)
  {o a b c : B} {f : a ⟶ b} {g : b ⟶ c}

/-- The image of the pointing of an identity. -/
theorem map₂_rightUnitor_inv_comp_mapComp_hom (p : o ⟶ a) :
    G.map₂ (ρ_ p).inv ≫ (G.mapComp p (𝟙 a)).hom =
      (ρ_ (G.map p)).inv ≫ G.map p ◁ (G.mapId a).inv := by
  rw [← cancel_epi (G.map₂ (ρ_ p).hom), ← Category.assoc, ← G.map₂_comp, Iso.hom_inv_id]
  simp

/-- The image of the pointing of a composite. -/
theorem map₂_comp_whiskerRight_comp_mapComp_hom {p : o ⟶ a} {q : o ⟶ b} {r : o ⟶ c}
    (π : q ⟶ p ≫ f) (σ : r ⟶ q ≫ g) :
    G.map₂ (σ ≫ π ▷ g ≫ (α_ p f g).hom) ≫ (G.mapComp p (f ≫ g)).hom =
      (G.map₂ σ ≫ (G.mapComp q g).hom) ≫ (G.map₂ π ≫ (G.mapComp p f).hom) ▷ G.map g ≫
        (α_ (G.map p) (G.map f) (G.map g)).hom ≫ G.map p ◁ (G.mapComp f g).inv := by
  simp

/-- The unit and the counit of an adjunction have invertible images when those of its image are
invertible. -/
theorem isIso_map₂_of_mapAdjunction {g : b ⟶ a} (adj : f ⊣ g)
    (h₁ : IsIso (G.mapAdjunction adj).unit) (h₂ : IsIso (G.mapAdjunction adj).counit) :
    IsIso (G.map₂ adj.unit) ∧ IsIso (G.map₂ adj.counit) := by
  constructor
  · have : IsIso ((G.mapId a).inv ≫ G.map₂ adj.unit ≫ (G.mapComp f g).hom) := h₁
    have := IsIso.of_isIso_comp_left (G.mapId a).inv (G.map₂ adj.unit ≫ (G.mapComp f g).hom)
    exact IsIso.of_isIso_comp_right _ (G.mapComp f g).hom
  · have : IsIso ((G.mapComp g f).inv ≫ G.map₂ adj.counit ≫ (G.mapId b).hom) := h₂
    have := IsIso.of_isIso_comp_left (G.mapComp g f).inv (G.map₂ adj.counit ≫ (G.mapId b).hom)
    exact IsIso.of_isIso_comp_right _ (G.mapId b).hom

end Pseudofunctor

end CategoryTheory
