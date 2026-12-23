/-
A pseudofunctor realises retracts by their images.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Realisation

/-!
# Images of retracts under pseudofunctors

A pseudofunctor `F` restricts to a multiplicative functor on the endomorphisms of `R`, and the
image of a retract `X` of `R` realises it, the point `x` going to `F x`.

## Main definitions

* `CategoryTheory.Bicategory.EndoMap.ofPseudofunctor`: the restriction of `F`.
* `CategoryTheory.Bicategory.PointFamily.image`: the images of the points.
* `CategoryTheory.Bicategory.Realisation.image`: the image realises the retract.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : M ⥤ᵖ D) {R X Y : M}

/-- The image of an inverse associator. -/
private theorem map₂_associator_inv {a b c d : M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv = (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≫
      (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫
        (F.mapComp (f ≫ g) h).inv := by
  rw [F.mapComp_assoc_left_inv]
  simp

/-- A pseudofunctor on the endomorphisms of an object. -/
@[simps, reducible]
def EndoMap.ofPseudofunctor (R : M) : EndoMap R (F.obj R) where
  functor :=
    { obj := fun c => F.map c
      map := fun η => F.map₂ η }
  comp c d := F.mapComp c d
  comp_naturality_left η d := by simp
  comp_naturality_right c _ _ η := by simp
  comp_assoc c d e := by simp

namespace PointFamily

variable (R X) in
/-- The images of the points under a pseudofunctor. -/
@[simps, reducible]
def image : PointFamily (EndoMap.ofPseudofunctor F R) X (F.obj X) where
  functor :=
    { obj := fun x => F.map x
      map := fun θ => F.map₂ θ }
  act c x := (F.mapComp c x).symm
  act_naturality_left η x := by simp
  act_naturality_right c _ _ θ := by simp
  act_assoc c d x := by simp

/-- The images of composites with `f` are the images followed by `F f`. -/
def imagePostcomp (f : X ⟶ Y) :
    (image F R X).postcomp (F.map f) ≅ (image F R Y).precomp f :=
  isoMk (NatIso.ofComponents (fun x => (F.mapComp x f).symm) fun θ => by
    change F.map₂ θ ▷ F.map f ≫ (F.mapComp _ f).inv = (F.mapComp _ f).inv ≫ F.map₂ (θ ▷ f)
    simp) fun c x => by
    change F.map c ◁ (F.mapComp x f).inv ≫ (F.mapComp c (x ≫ f)).inv ≫
        F.map₂ (α_ c x f).inv =
      ((α_ _ _ _).inv ≫ (F.mapComp c x).inv ▷ F.map f) ≫ (F.mapComp (c ≫ x) f).inv
    simp [map₂_associator_inv]

theorem imagePostcomp_hom_app (f : X ⟶ Y) (x : R ⟶ X) :
    (imagePostcomp F f).hom.nat.app x = (F.mapComp x f).inv := rfl

end PointFamily

namespace Realisation

/-- The image of a retract realises it. -/
@[simps, reducible]
def image (r : PointRetraction R X) : Realisation (EndoMap.ofPseudofunctor F R) r where
  obj := F.obj X
  points := PointFamily.image F R X
  back := F.map r.back
  pointsBack := PointFamily.isoMk
    (NatIso.ofComponents (fun x => (F.mapComp x r.back).symm) fun θ => by simp) fun c x => by
      simp [map₂_associator_inv]
  sec := (F.mapId X).inv ≫ F.map₂ r.sec ≫ (F.mapComp r.back r.point).hom
  ret := (F.mapComp r.back r.point).inv ≫ F.map₂ r.ret ≫ (F.mapId X).hom
  sec_ret := by simp [← PrelaxFunctor.map₂_comp_assoc, r.sec_ret]
  ret_points x := by
    simp [PointFamily.absorb, Pseudofunctor.map₂_right_unitor]
  sec_points x := by
    have h : F.map₂ (ρ_ x).inv ≫ (F.mapComp x (𝟙 X)).hom =
        (ρ_ (F.map x)).inv ≫ F.map x ◁ (F.mapId X).inv := by
      rw [← cancel_epi (F.map₂ (ρ_ x).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
        PrelaxFunctor.map₂_id, Category.id_comp, Pseudofunctor.map₂_right_unitor]
      simp
    simp [PointFamily.emit, map₂_associator_inv, reassoc_of% h]

end Realisation

end CategoryTheory.Bicategory

end
