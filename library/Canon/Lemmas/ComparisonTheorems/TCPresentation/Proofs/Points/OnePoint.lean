import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCondition
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ChainPlaces
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelPoints

/-!
# The points of a level diagram with one colour

The points of a level diagram with one colour, restricted to the chains of elements of `[a]`, have
the points of the collage at this colour.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.onePoints`: the transformation of diagrams that takes a point
  of the level diagram to that of the collage.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {a : ℕ}

namespace LevelPoint

/-- The point of the collage of a subset of a point of a level diagram. -/
@[simps]
def pointAt {n : ℕ} {P : Type} [Preorder P] (L : LevelData k n P) (S : Fin n → Bool) :
    LevelPoint L ⥤ CollagePoint (L.collage S) where
  obj x := x.point S
  map f := f.app S

variable {r r' r'' : ℕ} (L : LevelData k 1 (Fin (a + 1))) {f₀ : Fin (r + 1) →o Fin (a + 1)}
  {f₁ : Fin (r' + 1) →o Fin (a + 1)} {f₂ : Fin (r'' + 1) →o Fin (a + 1)}
  {f t : Fin (r' + 1) →o Fin (r + 1)} {f' t' : Fin (r'' + 1) →o Fin (r' + 1)}
  {g v : Fin (r'' + 1) →o Fin (r + 1)} {φ φ' ψ : ColourMap 1 1}

/-- The point at the one colour is restricted. -/
def atMove (hφ : φ.comp (ColourMap.id 1) = ColourMap.id 1) (h : f₀.comp f = f₁) (ht : f = t)
    (h' : f₀.comp t = f₁) :
    pointAt (L.pullback (ColourMap.id 1) f₀) (fullColour 1) ⋙
        restrictTo (L.collage (fullColour 1)) t h' ≅
      LevelPoint.move (LevelHom.id L) hφ h ⋙
        pointAt (L.pullback (ColourMap.id 1) f₁) (fullColour 1) := by
  subst ht h
  obtain rfl : φ = ColourMap.id 1 := hφ
  exact Functor.isoWhiskerRight (pushIdIso (L.pullback (ColourMap.id 1) f₀))
    (pointAt (L.pullback (ColourMap.id 1) f₀) (fullColour 1) ⋙
      restrictPoints ((L.pullback (ColourMap.id 1) f₀).collage (fullColour 1)) f)

/-- The comparisons with restrictions are compatible with composition. -/
theorem atMove_comp (hφ : φ.comp (ColourMap.id 1) = ColourMap.id 1) (h : f₀.comp f = f₁)
    (ht : f = t) (h' : f₀.comp t = f₁) (hφ' : φ'.comp (ColourMap.id 1) = ColourMap.id 1)
    (i : f₁.comp f' = f₂) (it : f' = t') (i' : f₁.comp t' = f₂)
    (hψ : ψ.comp (ColourMap.id 1) = ColourMap.id 1) (j : f₀.comp g = f₂) (jt : g = v)
    (j' : f₀.comp v = f₂) (e : φ'.comp φ = ψ) (e' : f.comp f' = g) (e'' : t.comp t' = v)
    (x : LevelPoint (L.pullback (ColourMap.id 1) f₀)) :
    (eqToIso (restrictTo_comp (L.collage (fullColour 1)) h' i' e'' j')).hom.app
          (x.point (fullColour 1)) ≫ (atMove L hψ j jt j').hom.app x =
      (restrictTo (L.collage (fullColour 1)) t' i').map ((atMove L hφ h ht h').hom.app x) ≫
        (atMove L hφ' i it i').hom.app ((LevelPoint.move (LevelHom.id L) hφ h).obj x) ≫
          Hom.app ((LevelPoint.moveComp (LevelHom.idCompIso (LevelHom.id L)) hφ h hφ' i hψ j e
            e').hom.app x) (fullColour 1) := by
  subst ht h it i jt e'
  obtain rfl : φ = ColourMap.id 1 := hφ
  obtain rfl : φ' = ColourMap.id 1 := hφ'
  obtain rfl : ψ = ColourMap.id 1 := hψ
  refine point_hom_ext fun i j h => ?_
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.id_comp]

end LevelPoint

/-- The points at the one colour of the points of a level diagram. -/
def onePoints (L : LevelData k 1 (Fin (a + 1))) :
    CatTrans (levelPoints (chainPlaces.{u} a) L) (pointDiagram (L.collage (fullColour 1))) where
  app _ := LevelPoint.pointAt _ (fullColour 1)
  naturality {s t} e := LevelPoint.atMove L (f₀ := chain s) (f₁ := chain t)
    (placeHom (chainPlaces a) e).comp_colourMap (placeHom (chainPlaces a) e).comp_index
    (index_chainPlaces e) (chain_comp e)
  naturality_comp {s t r e f g} T x := LevelPoint.atMove_comp L (f₀ := chain s) (f₁ := chain t)
    (f₂ := chain r)
    (placeHom (chainPlaces a) e).comp_colourMap (placeHom (chainPlaces a) e).comp_index
    (index_chainPlaces e) (chain_comp e) (placeHom (chainPlaces a) f).comp_colourMap
    (placeHom (chainPlaces a) f).comp_index (index_chainPlaces f) (chain_comp f)
    (placeHom (chainPlaces a) g).comp_colourMap (placeHom (chainPlaces a) g).comp_index
    (index_chainPlaces g) (chain_comp g)
    (congrArg Place.Hom.colourMap (placeHom_comp (chainPlaces a) T))
    (congrArg Place.Hom.index (placeHom_comp (chainPlaces a) T)) (chainMap_comp T) x

end ComparisonTheorems.TCPresentation.Points
