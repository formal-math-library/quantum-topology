/-
Quasi-equivalences of dg categories on twisted complexes.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Functors
import Canon.Lemmas.CategoryTheory.Twisted.Rank

/-!
# Quasi-equivalences on twisted complexes

A dg functor that is a quasi-isomorphism on complexes of morphisms is one on the morphisms between
twisted complexes.

## Main results

* `CategoryTheory.Twisted.isHomologyIso_map`
-/

universe t w v v' u u'

noncomputable section

namespace CategoryTheory.Twisted

open ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension Sums

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D] (F : C ⥤ D) [IsDGFunctor F]
  {X Y : Twisted R (Sums.{t} R C)} {r : X.obj.ι → ℕ} {s : Y.obj.ι → ℕ}

theorem closedDegZero_map {X Y : C} {f : X ⟶ Y} (hf : closedDegZero C f) :
    closedDegZero D (F.map f) :=
  ⟨IsDGFunctor.map_mem hf.1, by rw [← IsDGFunctor.map_d, hf.2, F.map_zero]⟩

/-- The image of a twisted direct sum. -/
abbrev image (X : Twisted R (Sums.{t} R C)) : Twisted R (Sums.{t} R D) :=
  (map (Sums.map F)).obj X

theorem HasRank.image (hX : X.HasRank r) : (image F X).HasRank r := fun i j h =>
  (congrArg F.map (hX i j h)).trans (F.map_zero _ _)

/-- The image of a morphism from an object. -/
def mapRow (Z : C) (Y : Twisted R (Sums.{t} R C)) :
    (of R Z ⟶ Y) →ₗ[R] (of R (F.obj Z) ⟶ image F Y) :=
  (Sums.map F).mapLinearMap R (X := Sums.of Z) (Y := Y.obj)

theorem mapRow_d {Z : C} (f : of R Z ⟶ Y) :
    mapRow F Z Y (d (of R Z) Y f) = d (of R (F.obj Z)) (image F Y) (mapRow F Z Y f) := by
  let G := Sums.map.{t} F
  let f' : Sums.of Z ⟶ Y.obj := f
  have h : G.map (d _ _ f' + f' ≫ Y.twist) = d _ _ (G.map f') + G.map f' ≫ G.map Y.twist := by
    rw [G.map_add, G.map_comp, IsDGFunctor.map_d]
  exact (congrArg G.map (diff_ofObj _ Y f')).trans
    (h.trans (diff_ofObj (Sums.of (F.obj Z)) (image F Y) (G.map f')).symm)

theorem isHomologyIso_mapRow (hY : Y.HasRank s) {Z : C}
    (h : ∀ j, IsHomologyIso (d Z (Y.obj.obj j)) (d (F.obj Z) (F.obj (Y.obj.obj j)))
      (F.mapLinearMap R)) :
    IsHomologyIso (d (of R Z) Y) (d (of R (F.obj Z)) (image F Y)) (mapRow F Z Y) :=
  (isSum hY Z).isHomologyIso (isSum (hY.image F) (F.obj Z)) (LinearMap.ext (mapRow_d F))
    (g := fun j => F.mapLinearMap R (X := Z) (Y := Y.obj.obj j)) (fun _ _ _ => rfl) h

/-- **Quasi-isomorphisms on morphisms extend to twisted complexes.** -/
theorem isHomologyIso_map (hX : X.HasRank r) (hY : Y.HasRank s)
    (h : ∀ i j, IsHomologyIso (d (X.obj.obj i) (Y.obj.obj j))
      (d (F.obj (X.obj.obj i)) (F.obj (Y.obj.obj j))) (F.mapLinearMap R)) :
    IsHomologyIso (d X Y) (d (image F X) (image F Y))
      ((map (Sums.map F)).mapLinearMap R) :=
  (isProduct hX Y).isHomologyIso (isProduct (hX.image F) (image F Y)) IsDGFunctor.map_mem
    (LinearMap.ext (IsDGFunctor.map_d (F := map (Sums.map F))))
    (g := fun i => mapRow F (X.obj.obj i) Y)
    (fun _ _ _ hf => IsDGFunctor.map_mem (F := Sums.map F) hf) (fun _ _ _ => rfl)
    fun i => isHomologyIso_mapRow F hY (h i)

end CategoryTheory.Twisted
