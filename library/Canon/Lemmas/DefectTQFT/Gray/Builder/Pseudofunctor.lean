import Canon.Lemmas.DefectTQFT.Gray.Builder.Data
import Canon.Lemmas.DefectTQFT.Gray.Builder.Pasting

/-!
# The composition pseudofunctor of `GrayData`

The whiskerings and interchanges of `DefectTQFT.GrayData` give, for each three objects, a cubical
pseudofunctor on pairs of 1-morphisms: a pair of 2-morphisms goes to the first whiskered on the
right followed by the second whiskered on the left, and the composition cell interchanges the
middle two of the four factors.

## Main definitions

* `DefectTQFT.GrayData.comp`: the pseudofunctor, cubical by `DefectTQFT.GrayData.comp_isCubical`.
-/

universe w v u u₀

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace DefectTQFT

open Pasting

namespace GrayData

variable (G : GrayData.{w, v, u, u₀}) {a b c : G.Obj} {f f' f'' f''' : G.Hom a b}
  {g g' g'' g''' : G.Hom b c}

/-- The composition cell of the product of 2-morphisms: the interchange of the middle factors. -/
def mapCompIso (X : f ⟶ f') (X' : f' ⟶ f'') (Y : g ⟶ g') (Y' : g' ⟶ g'') :
    G.rmap (X ≫ X') g ≫ G.lmap f'' (Y ≫ Y') ≅
      (G.rmap X g ≫ G.lmap f' Y) ≫ G.rmap X' g' ≫ G.lmap f'' Y' :=
  eqToIso (by simp [G.rmap_comp, G.lmap_comp]) ≪≫
    whiskerLeftIso (G.rmap X g) (whiskerRightIso (G.tens X' Y) (G.lmap f'' Y')) ≪≫
    eqToIso (by simp)

variable {X X' : f ⟶ f'} {Y Y' : g ⟶ g'}

/-- Right whiskering sends an identification of 2-morphisms to one. -/
theorem rmap₂_eqToHom (h : X = X') (g : G.Hom b c) :
    G.rmap₂ (eqToHom h) g = eqToHom (by rw [h]) := by
  subst h; simp [rmap₂_id]

/-- Left whiskering sends an identification of 2-morphisms to one. -/
theorem lmap₂_eqToHom (f : G.Hom a b) (h : Y = Y') :
    G.lmap₂ f (eqToHom h) = eqToHom (by rw [h]) := by
  subst h; simp [lmap₂_id]

/-- The product of 3-morphisms respects their vertical composition. -/
theorem map₂_comp_aux {X'' : f ⟶ f'} {Y'' : g ⟶ g'} (η : X ⟶ X') (η' : X' ⟶ X'') (θ : Y ⟶ Y')
    (θ' : Y' ⟶ Y'') :
    G.rmap₂ (η ≫ η') g ▷ G.lmap f' Y ≫ G.rmap X'' g ◁ G.lmap₂ f' (θ ≫ θ') =
      (G.rmap₂ η g ▷ G.lmap f' Y ≫ G.rmap X' g ◁ G.lmap₂ f' θ) ≫
        G.rmap₂ η' g ▷ G.lmap f' Y' ≫ G.rmap X'' g ◁ G.lmap₂ f' θ' := by
  simp only [rmap₂_comp, lmap₂_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]

/-- The composition cells are natural in 3-morphisms in the second factor. -/
theorem whiskerLeft_aux (X : f ⟶ f') {Z Z' : f' ⟶ f''} (η : Z ⟶ Z') (Y : g ⟶ g')
    {W W' : g' ⟶ g''} (θ : W ⟶ W') :
    G.rmap₂ (X ◁ η) g ▷ G.lmap f'' (Y ≫ W) ≫ G.rmap (X ≫ Z') g ◁ G.lmap₂ f'' (Y ◁ θ) =
      (G.mapCompIso X Z Y W).hom ≫
        (G.rmap X g ≫ G.lmap f' Y) ◁
          (G.rmap₂ η g' ▷ G.lmap f'' W ≫ G.rmap Z' g' ◁ G.lmap₂ f'' θ) ≫
        (G.mapCompIso X Z' Y W').inv := by
  rw [whiskerLeft_congr (G.rmap_comp X Z' g),
    whiskerRight_congr (G.rmap₂ (X ◁ η) g) (G.lmap_comp f'' Y W)]
  simp [mapCompIso, rmap₂_whiskerLeft, lmap₂_whiskerLeft, Strict.associator_eqToIso]
  have h1 := congrArg (fun t => G.rmap X g ◁ (t ▷ G.lmap f'' W))
    ((Iso.eq_comp_inv _).mpr (G.tens_natural_left η Y))
  have h2 := congrArg (fun t => G.rmap X g ◁ t) (whisker_exchange (G.tens Z' Y).inv (G.lmap₂ f'' θ))
  simp [Strict.associator_eqToIso] at h1 h2
  rw [eqToHom_comp_iff] at h2
  simp only [h1, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h2 ⊢
  simp [reassoc_of% h2]

/-- The composition cells are natural in 3-morphisms in the first factor. -/
theorem whiskerRight_aux {Z Z' : f ⟶ f'} (η : Z ⟶ Z') (X : f' ⟶ f'') {W W' : g ⟶ g'}
    (θ : W ⟶ W') (Y : g' ⟶ g'') :
    G.rmap₂ (η ▷ X) g ▷ G.lmap f'' (W ≫ Y) ≫ G.rmap (Z' ≫ X) g ◁ G.lmap₂ f'' (θ ▷ Y) =
      (G.mapCompIso Z X W Y).hom ≫
        (G.rmap₂ η g ▷ G.lmap f' W ≫ G.rmap Z' g ◁ G.lmap₂ f' θ) ▷
          (G.rmap X g' ≫ G.lmap f'' Y) ≫
        (G.mapCompIso Z' X W' Y).inv := by
  rw [whiskerLeft_congr (G.rmap_comp Z' X g),
    whiskerRight_congr (G.rmap₂ (η ▷ X) g) (G.lmap_comp f'' W Y)]
  simp [mapCompIso, rmap₂_whiskerRight, lmap₂_whiskerRight, Strict.associator_eqToIso]
  have h1 := congrArg (fun t => G.rmap Z' g ◁ (t ▷ G.lmap f'' Y))
    ((Iso.eq_comp_inv _).mpr (G.tens_natural_right X θ))
  have h2 := congrArg (fun t => t ▷ G.lmap f'' Y) (whisker_exchange (G.rmap₂ η g) (G.tens X W).hom)
  simp [Strict.associator_eqToIso] at h1 h2
  rw [eqToHom_comp_iff] at h2
  simp only [← Category.assoc] at h2
  rw [comp_eqToHom_iff] at h2
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h2
  simp [reassoc_of% h2, reassoc_of% h1.symm]

/-- The composition cells agree on the two bracketings of three 2-morphisms. -/
theorem associator_aux (X : f ⟶ f') (X' : f' ⟶ f'') (X'' : f'' ⟶ f''') (Y : g ⟶ g')
    (Y' : g' ⟶ g'') (Y'' : g'' ⟶ g''') :
    G.rmap₂ (α_ X X' X'').hom g ▷ G.lmap f''' ((Y ≫ Y') ≫ Y'') ≫
        G.rmap (X ≫ X' ≫ X'') g ◁ G.lmap₂ f''' (α_ Y Y' Y'').hom =
      (G.mapCompIso (X ≫ X') X'' (Y ≫ Y') Y'').hom ≫
        (G.mapCompIso X X' Y Y').hom ▷ (G.rmap X'' g'' ≫ G.lmap f''' Y'') ≫
        (α_ _ _ _).hom ≫
        (G.rmap X g ≫ G.lmap f' Y) ◁ (G.mapCompIso X' X'' Y' Y'').inv ≫
        (G.mapCompIso X (X' ≫ X'') Y (Y' ≫ Y'')).inv := by
  have key : (G.mapCompIso (X ≫ X') X'' (Y ≫ Y') Y'').hom ≫
      (G.mapCompIso X X' Y Y').hom ▷ _ ≫ (α_ _ _ _).hom =
    eqToHom (by simp) ≫ (G.mapCompIso X (X' ≫ X'') Y (Y' ≫ Y'')).hom ≫
      (G.rmap X g ≫ G.lmap f' Y) ◁ (G.mapCompIso X' X'' Y' Y'').hom := by
    simp [mapCompIso, tens_comp_left, tens_comp_right, Strict.associator_eqToIso,
      whiskerLeft_congr (G.rmap_comp X X' g), whiskerRight_congr _ (G.lmap_comp _ Y' Y'')]
    have h := congrArg (fun t => G.rmap X g ◁ (t ▷ G.lmap _ Y''))
      (whisker_exchange (G.tens X' Y).hom (G.tens X'' Y').hom)
    simp [Strict.associator_eqToIso] at h
    rw [eqToHom_comp_iff] at h
    simp only [← Category.assoc] at h
    rw [comp_eqToHom_iff] at h
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
    simp [reassoc_of% h]
  rw [reassoc_of% key]
  simp [Strict.associator_eqToIso, rmap₂_eqToHom, lmap₂_eqToHom]

/-- The composition cell with identities in front is an identification. -/
theorem leftUnitor_aux (X : f ⟶ f') (Y : g ⟶ g') :
    G.rmap₂ (λ_ X).hom g ▷ G.lmap f' (𝟙 g ≫ Y) ≫ G.rmap X g ◁ G.lmap₂ f' (λ_ Y).hom =
      (G.mapCompIso (𝟙 f) X (𝟙 g) Y).hom ≫
        eqToHom (by simp [G.rmap_id, G.lmap_id]) ≫ (λ_ (G.rmap X g ≫ G.lmap f' Y)).hom := by
  simp [mapCompIso, tens_id_right, Strict.leftUnitor_eqToIso, rmap₂_eqToHom, lmap₂_eqToHom]

/-- The composition cell with identities behind is an identification. -/
theorem rightUnitor_aux (X : f ⟶ f') (Y : g ⟶ g') :
    G.rmap₂ (ρ_ X).hom g ▷ G.lmap f' (Y ≫ 𝟙 g') ≫ G.rmap X g ◁ G.lmap₂ f' (ρ_ Y).hom =
      (G.mapCompIso X (𝟙 f') Y (𝟙 g')).hom ≫
        eqToHom (by simp [G.rmap_id, G.lmap_id]) ≫ (ρ_ (G.rmap X g ≫ G.lmap f' Y)).hom := by
  simp [mapCompIso, tens_id_left, Strict.rightUnitor_eqToIso, rmap₂_eqToHom, lmap₂_eqToHom]

/-- The product of 1-morphisms with its action on higher cells, a pseudofunctor. -/
def comp (a b c : G.Obj) : G.Hom a b × G.Hom b c ⥤ᵖ G.Hom a c where
  obj p := G.obj p.1 p.2
  map {p q} P := G.rmap P.1 p.2 ≫ G.lmap q.1 P.2
  map₂ {p q P Q} η := G.rmap₂ η.1 p.2 ▷ G.lmap q.1 P.2 ≫ G.rmap Q.1 p.2 ◁ G.lmap₂ q.1 η.2
  map₂_id _ := by simp [rmap₂_id, lmap₂_id]
  map₂_comp η θ := G.map₂_comp_aux η.1 θ.1 η.2 θ.2
  mapId p := eqToIso (by simp [G.rmap_id, G.lmap_id])
  mapComp P Q := G.mapCompIso P.1 Q.1 P.2 Q.2
  map₂_whisker_left P _ _ η := G.whiskerLeft_aux P.1 η.1 P.2 η.2
  map₂_whisker_right η Q := G.whiskerRight_aux η.1 Q.1 η.2 Q.2
  map₂_associator P Q R := G.associator_aux P.1 Q.1 R.1 P.2 Q.2 R.2
  map₂_left_unitor P := by
    refine (G.leftUnitor_aux P.1 P.2).trans ?_
    simp [Strict.associator_eqToIso]
  map₂_right_unitor P := by
    refine (G.rightUnitor_aux P.1 P.2).trans ?_
    simp

/-- The product pseudofunctor is cubical. -/
theorem comp_isCubical (a b c : G.Obj) : (G.comp a b c).IsCubical := by
  refine ⟨fun p => ⟨_, rfl⟩, fun X Y Y' => ⟨?_, ?_⟩, fun X X' Y => ⟨?_, ?_⟩⟩
  · exact (by simp [comp, G.rmap_id, G.lmap_comp])
  · refine Iso.ext ?_
    simp [comp, mapCompIso, tens_id_left, eqToIso]
    rfl
  · exact (by simp [comp, G.lmap_id, G.rmap_comp])
  · refine Iso.ext ?_
    simp [comp, mapCompIso, tens_id_right, eqToIso]
    rfl

end GrayData
end DefectTQFT
