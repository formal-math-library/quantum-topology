/-
The derived direct image of the constant sheaf as a functor of the continuous map.
-/
import Canon.Lemmas.DeligneWeight.Godement.Composition
import Canon.Lemmas.DeligneWeight.SheafForm.SectionsPullBack
import Canon.Lemmas.DeligneWeight.Total.MapFunctor

/-!
# The derived direct image of the constant sheaf

The direct image of Godement's resolution of `ℚ` along a continuous map `j : U → X` is the complex
`R j_* ℚ`.  It is functorial in `j`, and so are its derived global sections.

## Main definitions

* `FurtherNotions.DeligneWeight.derivedImage j`: the complex `R j_* ℚ`.
* `FurtherNotions.DeligneWeight.derivedFunctor`: the functor `j ↦ RΓ(X, R j_* ℚ)` with the canonical
  truncations of `R j_* ℚ`.
-/

open ComparisonTheorems.DeligneWeight CategoryTheory Opposite TopCat.Presheaf TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

namespace FurtherNotions.DeligneWeight

/-- The complex `R j_* ℚ` for a continuous map `j`: the direct image of Godement's resolution of
`ℚ`. -/
abbrev derivedImage (j : Arrow TopCat.{0}) (q : ℕ) : RationalPresheaf j.right :=
  j.hom _* godement (constantPresheaf j.left) (q + 1)

/-- The coboundary of the complex `R j_* ℚ`. -/
abbrev derivedImageCoboundary (j : Arrow TopCat.{0}) (q : ℕ) :
    derivedImage j q ⟶ derivedImage j (q + 1) :=
  (pushforward _ j.hom).map (godementCoboundary (constantPresheaf j.left) (q + 1))

/-- It is a complex. -/
theorem derivedImageCoboundary_comp (j : Arrow TopCat.{0}) (q : ℕ) :
    derivedImageCoboundary j q ≫ derivedImageCoboundary j (q + 1) = 0 :=
  ((pushforward _ j.hom).map_comp _ _).symm.trans
    (congrArg (pushforward _ j.hom).map (godementCoboundary_comp (constantPresheaf j.left) (q + 1)))

variable {j'' j' j : Arrow TopCat.{0}}

/-- The inverse images of an open set along the two composites of a square agree. -/
theorem map_obj_le (f : j' ⟶ j) (V : Opens j.right) :
    (Opens.map j'.hom).obj ((Opens.map f.right).obj V) ≤
      (Opens.map f.left).obj ((Opens.map j.hom).obj V) := fun x hx => by
  have h : j.hom (f.left x) = f.right (j'.hom x) := ConcreteCategory.congr_hom (Arrow.w f) x
  exact (congrArg (· ∈ V) h).mpr hx

/-- The pull-back of the complex `R j_* ℚ` along a map of continuous maps. -/
def derivedImageMap (f : j' ⟶ j) (q : ℕ) :
    derivedImage j q ⟶ f.right _* derivedImage j' q where
  app V := (godementPullback f.left (constantPresheaf j'.left) (q + 1)).app
    (op ((Opens.map j.hom).obj V.unop)) ≫
      (godement (constantPresheaf j'.left) (q + 1)).map (homOfLE (map_obj_le f V.unop)).op
  naturality _ W i := ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun x =>
    congrFun (ConcreteCategory.congr_hom ((godementPullback f.left (constantPresheaf j'.left)
      (q + 1)).naturality ((Opens.map j.hom).map i.unop).op) s) ⟨x.1, map_obj_le f W.unop x.2⟩

/-- The pull-backs commute with the coboundaries. -/
theorem derivedImageCoboundary_comp_derivedImageMap (f : j' ⟶ j) (q : ℕ) :
    derivedImageCoboundary j q ≫ derivedImageMap f (q + 1) =
      derivedImageMap f q ≫ (pushforward _ f.right).map (derivedImageCoboundary j' q) := by
  refine NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (godementCoboundary_comp_godementPullback f.left (constantPresheaf j'.left) (q + 1))
    (op ((Opens.map j.hom).obj V.unop))) s
  have h' := (godementCoboundary (constantPresheaf j'.left) (q + 1)).naturality
    (homOfLE (map_obj_le f V.unop)).op
  exact (congrArg ((godement (constantPresheaf j'.left) (q + 2)).map
    (homOfLE (map_obj_le f V.unop)).op) h).trans (ConcreteCategory.congr_hom h' _).symm

/-- The pull-backs of the complexes `R j_* ℚ` are functorial. -/
theorem derivedImageMap_comp (g : j'' ⟶ j') (f : j' ⟶ j) (q : ℕ) :
    derivedImageMap (g ≫ f) q =
      derivedImageMap f q ≫ (pushforward _ f.right).map (derivedImageMap g q) := by
  refine NatTrans.ext <| funext fun V => ModuleCat.hom_ext <| LinearMap.ext fun s =>
    funext fun x => ?_
  have h := godementPullback_comp_apply g.left f.left (constantPresheaf j''.left) (q + 1)
    ((Opens.map j.hom).obj V.unop) s
  have h' := ConcreteCategory.congr_hom
    ((godementPullback g.left (constantPresheaf j''.left) (q + 1)).naturality
      (homOfLE (map_obj_le f V.unop)).op)
    ((godementPullback f.left (constantPresheaf j'.left) (q + 1)).app
      (op ((Opens.map j.hom).obj V.unop)) s)
  refine (congrFun h ⟨x.1, map_obj_le (g ≫ f) V.unop x.2⟩).trans ?_
  exact (congrFun h' ⟨x.1, map_obj_le g ((Opens.map f.right).obj V.unop) x.2⟩).symm

/-- The functor that gives the complex `RΓ(X, R j_* ℚ)` for a continuous map `j` to `X`, with the
canonical truncations of `R j_* ℚ`. -/
def derivedFunctor : MapFunctor.{0} where
  obj j := derivedSections (derivedImageCoboundary j) (derivedImageCoboundary_comp j) canonicalSteps
  map f := derivedPullBack (derivedImageMap f) (derivedImageCoboundary_comp_derivedImageMap f) _ _ _
  map_comp g f a := funext fun b => funext fun q =>
    pullSection_comp (derivedImageMap_comp g f) (b + 1) q (a b q)

end FurtherNotions.DeligneWeight

end
