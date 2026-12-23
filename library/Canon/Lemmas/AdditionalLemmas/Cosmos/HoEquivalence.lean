import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# Calculus of equivalences of a simplicial category

Two maps of a simplicial category are homotopic when they are isomorphic in the homotopy category
of their functor space, and a map is an equivalence when it has an inverse up to homotopy.
Homotopy is compatible with composition, so equivalences compose, satisfy two out of three and are
invariant under homotopy.

## Main definitions and results

* `AdditionalLemmas.Cosmos.Homotopic`: homotopic maps, with `Homotopic.comp`.
* `AdditionalLemmas.Cosmos.isHoEquivalence_comp`, `isHoEquivalence_of_comp_right`,
  `isHoEquivalence_of_homotopic`.
* `AdditionalLemmas.Cosmos.repMap`: the action on functor spaces of the functor of maps out of an object,
  with its naturality.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

namespace AdditionalLemmas.Cosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Two maps are homotopic when they are isomorphic in the homotopy category of their functor
space. -/
def Homotopic {a b : C} (f g : a ⟶ b) : Prop :=
  SSet.VertexIso (sHom a b) (homEquiv' a b f) (homEquiv' a b g)

namespace Homotopic

variable {a b c : C}

/-- A map is homotopic to itself. -/
theorem refl (f : a ⟶ b) : Homotopic f f := ⟨Iso.refl _⟩

/-- Equal maps are homotopic. -/
theorem of_eq {f g : a ⟶ b} (h : f = g) : Homotopic f g := h ▸ refl f

/-- Homotopy is symmetric. -/
theorem symm {f g : a ⟶ b} (h : Homotopic f g) : Homotopic g f := h.elim fun e ↦ ⟨e.symm⟩

/-- Homotopy is transitive. -/
theorem trans {f g k : a ⟶ b} (h : Homotopic f g) (h' : Homotopic g k) : Homotopic f k :=
  h.elim fun e ↦ h'.elim fun e' ↦ ⟨e ≪≫ e'⟩

end Homotopic

/-- Composing the vertex of `g` with `h` gives the vertex of `g ≫ h`. -/
theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Z : C} (g : X ⟶ Y) (h : Y ⟶ Z) :
    eHomEquiv SSet g ≫ eHomWhiskerLeft SSet X h = eHomEquiv SSet (g ≫ h) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- Composing `f` with the vertex of `g` gives the vertex of `f ≫ g`. -/
theorem eHomEquiv_comp_eHomWhiskerRight {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Z = eHomEquiv SSet (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]

section Map

variable {D : Type*} [Category.{v} D] [SimplicialCategory D] {a b : C} {x y : D}

/-- A map of functor spaces that takes the global point of `f` to that of `f'` takes the vertex of
`f` to that of `f'`. -/
theorem app_homEquiv' {φ : sHom a b ⟶ sHom x y} {f : a ⟶ b} {f' : x ⟶ y}
    (h : eHomEquiv SSet f ≫ φ = eHomEquiv SSet f') :
    φ.app (op ⦋0⦌) (homEquiv' a b f) = homEquiv' x y f' := by
  change _ = (sHom x y).unitHomEquiv (eHomEquiv SSet f')
  rw [← h]
  rfl

/-- A map of functor spaces that takes `f` to `f'` and `g` to `g'` keeps their homotopy. -/
theorem Homotopic.of_map (φ : sHom a b ⟶ sHom x y) {f g : a ⟶ b} {f' g' : x ⟶ y}
    (h : Homotopic f g) (hf : eHomEquiv SSet f ≫ φ = eHomEquiv SSet f')
    (hg : eHomEquiv SSet g ≫ φ = eHomEquiv SSet g') : Homotopic f' g' := by
  have := SSet.nonempty_hoIso_map φ h
  rwa [app_homEquiv' hf, app_homEquiv' hg] at this

end Map

variable {a b c : C}

/-- Homotopy is kept by composition. -/
theorem Homotopic.comp {f f' : a ⟶ b} {g g' : b ⟶ c} (h : Homotopic f f') (h' : Homotopic g g') :
    Homotopic (f ≫ g) (f' ≫ g') :=
  (h.of_map (eHomWhiskerLeft SSet a g) (eHomEquiv_comp_eHomWhiskerLeft f g)
    (eHomEquiv_comp_eHomWhiskerLeft f' g)).trans
  (h'.of_map (eHomWhiskerRight SSet f' c) (eHomEquiv_comp_eHomWhiskerRight f' g)
    (eHomEquiv_comp_eHomWhiskerRight f' g'))

/-- An isomorphism is an equivalence. -/
theorem isHoEquivalence_of_iso (e : a ≅ b) : IsHoEquivalence e.hom :=
  ⟨e.inv, Homotopic.of_eq e.hom_inv_id, Homotopic.of_eq e.inv_hom_id⟩

/-- Equivalences compose. -/
theorem isHoEquivalence_comp {f : a ⟶ b} {g : b ⟶ c} (hf : IsHoEquivalence f)
    (hg : IsHoEquivalence g) : IsHoEquivalence (f ≫ g) := by
  obtain ⟨f', h₁, h₂⟩ := hf
  obtain ⟨g', h₃, h₄⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · refine (Homotopic.of_eq (by simp only [Category.assoc])).trans
      (((Homotopic.refl f).comp (Homotopic.comp h₃ (.refl f'))).trans ?_)
    rw [Category.id_comp]
    exact h₁
  · refine (Homotopic.of_eq (by simp only [Category.assoc])).trans
      (((Homotopic.refl g').comp (Homotopic.comp h₂ (.refl g))).trans ?_)
    rw [Category.id_comp]
    exact h₄

/-- A map homotopic to an equivalence is an equivalence. -/
theorem isHoEquivalence_of_homotopic {f f' : a ⟶ b} (h : Homotopic f f')
    (hf : IsHoEquivalence f) : IsHoEquivalence f' :=
  hf.elim fun g ⟨h₁, h₂⟩ ↦
    ⟨g, (h.symm.comp (.refl g)).trans h₁, ((Homotopic.refl g).comp h.symm).trans h₂⟩

/-- If `f ≫ g` and `g` are equivalences, so is `f`. -/
theorem isHoEquivalence_of_comp_right {f : a ⟶ b} {g : b ⟶ c} (hfg : IsHoEquivalence (f ≫ g))
    (hg : IsHoEquivalence g) : IsHoEquivalence f := by
  obtain ⟨g', h₁, h₂⟩ := hg
  refine isHoEquivalence_of_homotopic (f := (f ≫ g) ≫ g') ?_
    (isHoEquivalence_comp hfg ⟨g, h₂, h₁⟩)
  refine (Homotopic.of_eq (Category.assoc _ _ _)).trans (((Homotopic.refl f).comp h₁).trans ?_)
  rw [Category.comp_id]
  exact .refl f

section Representable

open MonoidalClosed

/-- The action on functor spaces of the functor of maps out of `S`. -/
noncomputable abbrev repMap (S X Y : C) : sHom X Y ⟶ (ihom (sHom S X)).obj (sHom S Y) :=
  curry (sHomComp S X Y)

/-- The functor of maps out of `S` takes the vertex of `f` to that of composition with `f`. -/
theorem eHomEquiv_comp_repMap (S : C) {X Y : C} (f : X ⟶ Y) :
    eHomEquiv SSet f ≫ repMap S X Y = eHomEquiv SSet (eHomWhiskerLeft SSet S f) := by
  change eHomEquiv SSet f ≫ curry (sHomComp S X Y) = curry' (eHomWhiskerLeft SSet S f)
  rw [← curry_natural_left, curry', eHomWhiskerLeft, Iso.hom_inv_id_assoc]

/-- The action of the functor of maps out of `S` is natural in the target. -/
theorem repMap_natural_right (S X : C) {Y Y' : C} (f : Y ⟶ Y') :
    repMap S X Y ≫ (ihom (sHom S X)).map (eHomWhiskerLeft SSet S f) =
      eHomWhiskerLeft SSet X f ≫ repMap S X Y' := by
  rw [← curry_natural_right, ← curry_natural_left, eComp_eHomWhiskerLeft]

/-- Composition in the middle. -/
theorem eHomWhiskerLeft_whiskerRight_eComp (S Y : C) {X X' : C} (f : X ⟶ X') :
    eHomWhiskerLeft SSet S f ▷ sHom X' Y ≫ sHomComp S X' Y =
      sHom S X ◁ eHomWhiskerRight SSet f Y ≫ sHomComp S X Y := by
  simp only [eHomWhiskerLeft, eHomWhiskerRight, comp_whiskerRight, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, ← e_assoc, associator_inv_naturality_middle_assoc,
    triangle_assoc_comp_left_inv_assoc]

/-- The action of the functor of maps out of `S` is natural in the source. -/
theorem repMap_natural_left (S Y : C) {X X' : C} (f : X ⟶ X') :
    repMap S X' Y ≫ (pre (eHomWhiskerLeft SSet S f)).app (sHom S Y) =
      eHomWhiskerRight SSet f Y ≫ repMap S X Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_pre,
    whisker_exchange_assoc, ← uncurry_eq, uncurry_curry, eHomWhiskerLeft_whiskerRight_eComp]

end Representable

end AdditionalLemmas.Cosmos
