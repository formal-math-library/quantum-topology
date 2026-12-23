import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.OneColour
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Transformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelPush
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.OnePoint

/-!
# Images of points of level diagrams with one colour

The image of a point under a morphism of level diagrams with one colour has the image of its point
at this colour.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.onePointsPush`: the comparison of the two images.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {a : ℕ}

namespace LevelPoint

variable {r r' : ℕ} {L M : LevelData k 1 (Fin (a + 1))} (G : LevelHom L M)
  {f₀ : Fin (r + 1) →o Fin (a + 1)} {f₁ : Fin (r' + 1) →o Fin (a + 1)}
  {f t : Fin (r' + 1) →o Fin (r + 1)} {φ : ColourMap 1 1}

/-- The image of the point at the one colour is the point at the one colour of the image. -/
def onePointPush (A₁ : (ColourMap.id 1).comp (ColourMap.id 1) = ColourMap.id 1)
    (A₂ : f₀.comp OrderHom.id = f₀) :
    pointAt (L.pullback (ColourMap.id 1) f₀) (fullColour 1) ⋙
        mapPoints ((G.hom (fullColour 1)).restrict f₀) ≅
      move G A₁ A₂ ⋙ pointAt (M.pullback (ColourMap.id 1) f₀) (fullColour 1) :=
  Iso.refl _

/-- The images of points are restricted like the points at the one colour. -/
theorem onePointMove_push (hφ : φ.comp (ColourMap.id 1) = ColourMap.id 1) (h : f₀.comp f = f₁)
    (ht : f = t) (h' : f₀.comp t = f₁)
    (A₁ : (ColourMap.id 1).comp (ColourMap.id 1) = ColourMap.id 1) (A₂ : f₀.comp OrderHom.id = f₀)
    (A₃ : φ.comp (ColourMap.id 1) = φ) (A₄ : OrderHom.id.comp f = f)
    (B₂ : f₁.comp OrderHom.id = f₁) (B₃ : (ColourMap.id 1).comp φ = φ) (B₄ : f.comp OrderHom.id = f)
    (x : LevelPoint (L.pullback (ColourMap.id 1) f₀)) :
    (restrictTo (M.collage (fullColour 1)) t h').map ((onePointPush G A₁ A₂).hom.app x) ≫
        (atMove M hφ h ht h').hom.app ((move G A₁ A₂).obj x) ≫
          (pointAt (M.pullback (ColourMap.id 1) f₁) (fullColour 1)).map
            ((moveComp (LevelHom.compIdIso G) A₁ A₂ hφ h hφ h A₃ A₄ ≪≫
              (moveComp (LevelHom.idCompIso G) hφ h A₁ B₂ hφ h B₃ B₄).symm).hom.app x) =
      (((PointTrans.ofHom _ _).obj (G.hom (fullColour 1))).restrictToIso t h').hom.app
          ((pointAt (L.pullback (ColourMap.id 1) f₀) (fullColour 1)).obj x) ≫
        (mapPoints ((G.hom (fullColour 1)).restrict f₁)).map
          ((atMove L hφ h ht h').hom.app x) ≫
            (onePointPush G A₁ B₂).hom.app ((move (LevelHom.id L) hφ h).obj x) := by
  subst ht h
  obtain rfl : φ = ColourMap.id 1 := hφ
  refine point_hom_ext fun i j h => ?_
  change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ ((G.hom _).app _ _ _).map (𝟙 _) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  exact (CategoryTheory.Functor.map_id _ _).symm

end LevelPoint

section

variable {L M : LevelData k 1 (Fin (a + 1))} (G : LevelHom L M)

/-- The points at the one colour of the images of points are the images of the points at the one
colour. -/
def onePointsPush : (onePoints L).comp (collageTrans.obj ((atPoint L M).obj G)) ≅
    (levelPush G (chainPlaces.{w + 2} a)).comp (onePoints M) :=
  CatTrans.isoMk (fun s => LevelPoint.onePointPush G (f₀ := chain s) rfl
      (OrderHom.comp_id (chain s))) fun {s t} e x => by
    refine (congrArg (_ ≫ ·) (CatTrans.compNaturality_hom_app _ _ e x)).trans ?_
    delta onePoints
    refine Eq.trans (LevelPoint.onePointMove_push G (f₀ := chain s) (f₁ := chain t)
      (placeHom (chainPlaces a) e).comp_colourMap (placeHom (chainPlaces a) e).comp_index
      (index_chainPlaces e) (chain_comp e) rfl (OrderHom.comp_id (chain s)) rfl
      (OrderHom.id_comp _) (OrderHom.comp_id (chain t)) rfl
      (OrderHom.comp_id _) x) ?_
    refine Eq.trans ?_ (congrArg (· ≫ (LevelPoint.onePointPush G (f₀ := chain t) rfl
      (OrderHom.comp_id (chain t))).hom.app _) (CatTrans.compNaturality_hom_app _ _ e x)).symm
    exact (Category.assoc _ _ _).symm

end

end ComparisonTheorems.TCPresentation.Points
