import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelReading
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.OnePointPush

/-!
# The transformations of morphisms of level diagrams with one colour

The transformations of the diagrams in `Rex_k` of level diagrams with one colour that morphisms of
these give are written by the morphisms of the collages at this colour.  So they are, up to
isomorphism, all transformations that keep the indices and are equivalences at the constant chains,
and their modifications are the icons.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.levelTransIso`: the transformations are written by the
  morphisms of collages.
* `ComparisonTheorems.TCPresentation.Points.full_levelTrans`,
  `ComparisonTheorems.TCPresentation.Points.faithful_levelTrans`: modifications are icons.
* `ComparisonTheorems.TCPresentation.Points.exists_levelTrans_iso`: the transformations that morphisms of
  level diagrams give.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {a : ℕ} {L M : LevelData k 1 (Fin (a + 1))}

/-- The comparisons of images of points are natural for icons. -/
theorem LevelPoint.onePointPush_naturality {r : ℕ} {f₀ : Fin (r + 1) →o Fin (a + 1)}
    {G G' : LevelHom L M} (η : G ⟶ G')
    (A₁ : (ColourMap.id 1).comp (ColourMap.id 1) = ColourMap.id 1) (A₂ : f₀.comp OrderHom.id = f₀)
    (x : LevelPoint (L.pullback (ColourMap.id 1) f₀)) :
    (Functor.whiskerRight (moveMap η A₁ A₂) _).app x ≫ (onePointPush G' A₁ A₂).inv.app x =
      (onePointPush G A₁ A₂).inv.app x ≫
        (Functor.whiskerLeft _ (mapPointsHom
          ((CollageHom.restrictFunctor f₀).map (η.app (fullColour 1))))).app x :=
  point_hom_ext fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- On the points of a level diagram, the transformation of a morphism is written by the morphism of
collages at the one colour. -/
def levelWritten (G : LevelHom L M) : (onePoints L).comp ((levelReading L).trans.comp
      (totalTrans ((levelTrans (chainPlaces a) L M).obj G))) ≅
    (onePoints L).comp ((collageTrans.obj ((atPoint L M).obj G)).comp (levelReading M).trans) :=
  (CatTrans.compAssoc (onePoints L) (levelReading L).trans
      (totalTrans ((levelTrans (chainPlaces a) L M).obj G))).symm ≪≫
    (CatTrans.postcomp (totalTrans ((levelTrans (chainPlaces a) L M).obj G))).mapIso
      ((onePoints L).compDescendIso (levelSpine (chainPlaces a) L) (levelCellReading L).spine
        (onePointsIso L)) ≪≫
    levelSpineIso G (chainPlaces a) ≪≫
    (CatTrans.precomp (levelPush G (chainPlaces a))).mapIso
      ((onePoints M).compDescendIso (levelSpine (chainPlaces a) M) (levelCellReading M).spine
        (onePointsIso M)).symm ≪≫
    (CatTrans.compAssoc (levelPush G (chainPlaces a)) (onePoints M) (levelReading M).trans).symm ≪≫
    (CatTrans.postcomp (levelReading M).trans).mapIso (onePointsPush G).symm ≪≫
    CatTrans.compAssoc (onePoints L) (collageTrans.obj ((atPoint L M).obj G)) (levelReading M).trans


/-- A computation with composites of morphisms. -/
theorem written_aux {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : C} {t₀ : x₀ ⟶ y₀}
    {t₁ : x₁ ⟶ y₁} {t₂ : x₂ ⟶ y₂} {t₃ : x₃ ⟶ y₃} {t₄ : x₄ ⟶ y₄} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂}
    {c : x₂ ⟶ x₃} {d : x₃ ⟶ x₄} {a' : y₀ ⟶ y₁} {b' : y₁ ⟶ y₂} {c' : y₂ ⟶ y₃} {d' : y₃ ⟶ y₄}
    (h₁ : t₀ ≫ a' = a ≫ t₁) (h₂ : t₁ ≫ b' = b ≫ t₂) (h₃ : t₂ ≫ c' = c ≫ t₃)
    (h₄ : t₃ ≫ d' = d ≫ t₄) :
    t₀ ≫ 𝟙 y₀ ≫ a' ≫ b' ≫ c' ≫ 𝟙 y₃ ≫ d' ≫ 𝟙 y₄ = (𝟙 x₀ ≫ a ≫ b ≫ c ≫ 𝟙 x₃ ≫ d ≫ 𝟙 x₄) ≫ t₄ := by
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

/-- The transformations are written naturally in the morphism of level diagrams. -/
theorem levelWritten_naturality {G G' : LevelHom L M} (η : G ⟶ G') :
    (CatTrans.precomp (onePoints L)).map ((readFunctor (levelReading L)).map
        ((levelTrans (chainPlaces a) L M).map η)) ≫ (levelWritten G').hom =
      (levelWritten G).hom ≫ (CatTrans.precomp (onePoints L)).map
        ((writeFunctor (levelReading M)).map ((atPoint L M).map η)) := by
  refine CatTrans.hom_ext fun s x => ?_
  refine written_aux
    (a := (Place.arrow G (𝟙 (placeAt (chainPlaces a) s))).functor.map
      ((onePointsIso L s).hom.app x))
    (((Place.arrows (𝟙 (placeAt (chainPlaces a) s))).map η).natTrans.naturality
      ((onePointsIso L s).hom.app x)).symm
    (Place.arrowIso_naturality η (𝟙 (placeAt (chainPlaces a) s)) x)
    ((onePointsIso M s).inv.naturality ((Place.moveMap η (𝟙 (placeAt (chainPlaces a) s))).app x)) ?_
  exact (((levelReading M).spine s).map_comp _ _).symm.trans
    ((congrArg ((levelReading M).spine s).map (LevelPoint.onePointPush_naturality η rfl
      (OrderHom.comp_id (chain s)) x)).trans (((levelReading M).spine s).map_comp _ _))

variable (L M) in
/-- The transformations of the morphisms of level diagrams with one colour are written by the
morphisms of the collages at this colour. -/
def levelTransIso : levelTrans (chainPlaces a) L M ⋙ readFunctor (levelReading L) ≅
    atPoint L M ⋙ writeFunctor (levelReading M) :=
  have := CatTrans.full_precomp (T := totalDiagram (levelDiagram (chainPlaces a) M).as)
    (onePoints L) fun s => isEquivalence_onePoints L s
  have := CatTrans.faithful_precomp (T := totalDiagram (levelDiagram (chainPlaces a) M).as)
    (onePoints L) fun s => isEquivalence_onePoints L s
  ((Functor.whiskeringRight _ _ _).obj (CatTrans.precomp (onePoints L))).preimageIso
    (NatIso.ofComponents (fun G => levelWritten G) levelWritten_naturality)


section

variable (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits) (h' : M.HasCanonicalUnits)

include hL h h'

/-- All modifications between the transformations of morphisms of level diagrams with one colour are
icons. -/
theorem full_levelTrans : (levelTrans (chainPlaces.{w + 2} a) L M).Full :=
  have := isEquivalence_atPoint hL h h'
  full_of_written (levelReading L) (levelReading M) _ _ (levelTransIso L M)

/-- Icons between morphisms of level diagrams with one colour are determined by their modifications.
-/
theorem faithful_levelTrans : (levelTrans (chainPlaces.{w + 2} a) L M).Faithful :=
  have := isEquivalence_atPoint hL h h'
  faithful_of_written (levelReading L) (levelReading M) _ _ (levelTransIso L M)

/-- A transformation between the diagrams of level diagrams with one colour that keeps the indices
and is an equivalence at the constant chains is that of a morphism of level diagrams. -/
theorem exists_levelTrans_iso
    (σ : levelDiagram (chainPlaces.{w + 2} a) L ⟶ levelDiagram (chainPlaces a) M)
    (hσ : KeepsIndices σ)
    (hi : ∀ i, (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence) :
    ∃ G : LevelHom L M, Nonempty ((levelTrans (chainPlaces a) L M).obj G ≅ σ) :=
  have := isEquivalence_atPoint hL h h'
  exists_iso_of_written (levelReading L) (levelReading M) _ _ (levelTransIso L M)
    (fun _ _ _ => rfl) σ hσ hi

end

end ComparisonTheorems.TCPresentation.Points
