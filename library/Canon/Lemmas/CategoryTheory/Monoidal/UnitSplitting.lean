import Canon.Lemmas.CategoryTheory.CounitOfGenerators
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Units split by the projection formula and base change

Let `F ⊣ G` have monoidal `F` and satisfy the projection formula, and let the unit at the unit
object be the inclusion of a summand with complement `N`.  Then at every `X` the unit is the
inclusion of a summand with complement `X ⊗ N`, naturally in `X`.  The splitting at one object is
moved along an exchange map, as from the pushforward of a fibre to that of a trivial bundle.

See more: Ben-Zvi, Francis and Nadler, proof of Proposition 3.10.

## Main results

* `CategoryTheory.Adjunction.exists_natural_splitting_unit`: splitting everywhere;
* `CategoryTheory.Adjunction.exists_splitting_unit_exchange`: splitting along a square;
* `CategoryTheory.Adjunction.exists_splitting_unit_of_iso`: splitting at an isomorphic object.
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- A splitting of the unit at an object gives one at an isomorphic object. -/
theorem exists_splitting_unit_of_iso {x x' N N' : C} (φ : x ≅ x') (ψ : N ≅ N')
    (h : ∃ (p : G.obj (F.obj x) ⟶ x) (q : G.obj (F.obj x) ⟶ N) (i : N ⟶ G.obj (F.obj x)),
      adj.unit.app x ≫ p = 𝟙 x ∧ i ≫ q = 𝟙 N ∧ (p ≫ adj.unit.app x : _ ⟶ G.obj (F.obj x)) + q ≫ i = 𝟙 _) :
    ∃ (p : G.obj (F.obj x') ⟶ x') (q : G.obj (F.obj x') ⟶ N') (i : N' ⟶ G.obj (F.obj x')),
      adj.unit.app x' ≫ p = 𝟙 x' ∧ i ≫ q = 𝟙 N' ∧ (p ≫ adj.unit.app x' : _ ⟶ G.obj (F.obj x')) + q ≫ i = 𝟙 _ := by
  obtain ⟨p, q, i, hp, hq, hs⟩ := h
  let Φ := G.mapIso (F.mapIso φ)
  have hu : adj.unit.app x ≫ Φ.hom = φ.hom ≫ adj.unit.app x' := (adj.unit.naturality φ.hom).symm
  have hu' : φ.inv ≫ adj.unit.app x ≫ Φ.hom = adj.unit.app x' := by
    rw [hu, Iso.inv_hom_id_assoc]
  refine ⟨Φ.inv ≫ p ≫ φ.hom, Φ.inv ≫ q ≫ ψ.hom, ψ.inv ≫ i ≫ Φ.hom, ?_, ?_, ?_⟩
  · simp [← hu', reassoc_of% hp]
  · simp [reassoc_of% hq]
  · have h₁ := congrArg (fun m => Φ.inv ≫ m ≫ Φ.hom) hs
    simp only [Preadditive.comp_add, Preadditive.add_comp, assoc, id_comp, Iso.inv_hom_id] at h₁
    simpa [← hu'] using h₁

section Exchange

variable {C' D' : Type*} [Category* C'] [Category* D'] [Preadditive C'] {F' : C' ⥤ D'}
  {G' : D' ⥤ C'} (adj' : F' ⊣ G') {t : C ⥤ C'} [t.Additive] {c : D ⥤ D'}

omit [Preadditive C] [Preadditive C'] [t.Additive] in
/-- The exchange map carries the unit to the unit. -/
theorem map_unit_exchangeMap (e : t ⋙ F' ≅ F ⋙ c) (x : C) :
    t.map (adj.unit.app x) ≫ exchangeMap adj adj' e.hom (F.obj x) =
      adj'.unit.app (t.obj x) ≫ G'.map (e.hom.app x) := by
  have h := e.hom.naturality (adj.unit.app x)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h
  refine (adj'.homEquiv_naturality_left _ _).symm.trans ((congrArg _ ?_).trans
    (adj'.homEquiv_unit _ _ _))
  rw [reassoc_of% h, ← c.map_comp, adj.left_triangle_components, c.map_id]
  exact comp_id _

/-- **A splitting of the unit goes along an invertible exchange map.** -/
theorem exists_splitting_unit_exchange (e : t ⋙ F' ≅ F ⋙ c) {x N : C}
    (hβ : IsIso (exchangeMap adj adj' e.hom (F.obj x)))
    (h : ∃ (p : G.obj (F.obj x) ⟶ x) (q : G.obj (F.obj x) ⟶ N) (i : N ⟶ G.obj (F.obj x)),
      adj.unit.app x ≫ p = 𝟙 x ∧ i ≫ q = 𝟙 N ∧ (p ≫ adj.unit.app x : _ ⟶ G.obj (F.obj x)) + q ≫ i = 𝟙 _) :
    ∃ (p : G'.obj (F'.obj (t.obj x)) ⟶ t.obj x) (q : G'.obj (F'.obj (t.obj x)) ⟶ t.obj N)
      (i : t.obj N ⟶ G'.obj (F'.obj (t.obj x))),
      adj'.unit.app (t.obj x) ≫ p = 𝟙 _ ∧ i ≫ q = 𝟙 _ ∧
        (p ≫ adj'.unit.app (t.obj x) : _ ⟶ G'.obj (F'.obj (t.obj x))) + q ≫ i = 𝟙 _ := by
  obtain ⟨p, q, i, hp, hq, hs⟩ := h
  let Φ : t.obj (G.obj (F.obj x)) ≅ G'.obj (F'.obj (t.obj x)) :=
    asIso (exchangeMap adj adj' e.hom (F.obj x)) ≪≫ G'.mapIso (e.app x).symm
  have hu : t.map (adj.unit.app x) ≫ Φ.hom = adj'.unit.app (t.obj x) := by
    simp [Φ, reassoc_of% (map_unit_exchangeMap adj adj' e x), ← G'.map_comp]
  refine ⟨Φ.inv ≫ t.map p, Φ.inv ≫ t.map q, t.map i ≫ Φ.hom, ?_, ?_, ?_⟩
  · simp [← hu, ← t.map_comp, hp]
  · simp [← t.map_comp, hq]
  · have h₁ := congrArg (fun m => Φ.inv ≫ t.map m ≫ Φ.hom) hs
    simp only [t.map_add, t.map_comp, t.map_id, Preadditive.comp_add, Preadditive.add_comp, assoc,
      id_comp, Iso.inv_hom_id] at h₁
    simpa [← hu] using h₁

end Exchange

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

omit [Preadditive C] in
/-- Tensoring the unit at `Y` and applying the projection map gives the unit at `X ⊗ Y`. -/
theorem whiskerLeft_unit_projectionMap (X Y : C) :
    X ◁ adj.unit.app Y ≫ adj.projectionMap X (F.obj Y) =
      adj.unit.app (X ⊗ Y) ≫ G.map (δ F X Y) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [homEquiv_symm_comp_projectionMap, adj.homEquiv_counit, F.map_comp, assoc,
    adj.counit_naturality]
  erw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, adj.left_triangle_components_assoc (X ⊗ Y), adj.left_triangle_components Y,
    MonoidalCategory.whiskerLeft_id, comp_id]
  rfl

omit [Preadditive C] in
/-- The projection map is natural in the first object. -/
theorem whiskerRight_projectionMap {X X' : C} (f : X ⟶ X') (Y : D) :
    f ▷ G.obj Y ≫ adj.projectionMap X' Y = adj.projectionMap X Y ≫ G.map (F.map f ▷ Y) := by
  rw [projectionMap, projectionMap, ← adj.homEquiv_naturality_left,
    ← adj.homEquiv_naturality_right, ← δ_natural_left_assoc, assoc, whisker_exchange]

variable [MonoidalPreadditive C]

/-- **The unit splits everywhere if it splits at the unit object.** -/
theorem exists_natural_splitting_unit
    (hproj : ∀ X, IsIso (adj.projectionMap X (F.obj (𝟙_ C)))) {N : C}
    (h : ∃ (p : G.obj (F.obj (𝟙_ C)) ⟶ 𝟙_ C) (q : G.obj (F.obj (𝟙_ C)) ⟶ N)
      (i : N ⟶ G.obj (F.obj (𝟙_ C))),
      adj.unit.app _ ≫ p = 𝟙 _ ∧ i ≫ q = 𝟙 N ∧ (p ≫ adj.unit.app _ : _ ⟶ G.obj (F.obj (𝟙_ C))) + q ≫ i = 𝟙 _) :
    ∃ ι₀ : tensorRight N ⟶ F ⋙ G, ∀ X,
      ∃ (p : (F ⋙ G).obj X ⟶ X) (q : (F ⋙ G).obj X ⟶ (tensorRight N).obj X),
        adj.unit.app X ≫ p = 𝟙 X ∧ ι₀.app X ≫ q = 𝟙 _ ∧
          p ≫ adj.unit.app X + q ≫ ι₀.app X = 𝟙 _ := by
  obtain ⟨p, q, i, hp, hq, hs⟩ := h
  let P : ∀ X, X ⊗ G.obj (F.obj (𝟙_ C)) ≅ G.obj (F.obj X) := fun X =>
    have := hproj X
    asIso (adj.projectionMap X (F.obj (𝟙_ C))) ≪≫
      G.mapIso (Functor.Monoidal.μIso F X (𝟙_ C) ≪≫ F.mapIso (ρ_ X))
  have hP : ∀ {X X' : C} (f : X ⟶ X'), f ▷ _ ≫ (P X').hom = (P X).hom ≫ G.map (F.map f) :=
    fun {X X'} f => by
      simp only [P, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
        reassoc_of% (whiskerRight_projectionMap adj f (F.obj (𝟙_ C))), assoc]
      rw [← G.map_comp, ← G.map_comp, μ_natural_left_assoc, ← F.map_comp, rightUnitor_naturality,
        F.map_comp, assoc]
  have hu : ∀ X, (ρ_ X).inv ≫ X ◁ adj.unit.app (𝟙_ C) ≫ (P X).hom = adj.unit.app X := fun X => by
    have h₁ := adj.unit.naturality (ρ_ X).hom
    simp only [Functor.id_map, Functor.comp_map] at h₁
    simp only [P, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
      reassoc_of% (whiskerLeft_unit_projectionMap adj X (𝟙_ C))]
    rw [← G.map_comp, Functor.Monoidal.δ_μ_assoc, ← h₁]
    exact Iso.inv_hom_id_assoc _ _
  let ι₀ : tensorRight N ⟶ F ⋙ G :=
    { app := fun X => X ◁ i ≫ (P X).hom
      naturality := fun X X' f => by simp [← whisker_exchange_assoc, hP f] }
  refine ⟨ι₀, fun X => ⟨(P X).inv ≫ X ◁ p ≫ (ρ_ X).hom, (P X).inv ≫ X ◁ q, ?_, ?_, ?_⟩⟩
  · rw [← hu X]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, hp]
  · simp [ι₀, ← MonoidalCategory.whiskerLeft_comp, hq]
  · have h₁ := congrArg (fun m => (P X).inv ≫ X ◁ m ≫ (P X).hom) hs
    simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_id, Preadditive.comp_add, Preadditive.add_comp, assoc,
      id_comp, Iso.inv_hom_id] at h₁
    simpa [ι₀, ← hu X] using h₁

end CategoryTheory.Adjunction
