import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackProduct
import Canon.DerivedGeometry.PrestackProductDefs

/-!
# Tests of products of prestacks

* A map into a product is given by its two components and determined by them.
* A point of the product over an algebra is exactly a pair of points over that algebra.
* The product with the point is the other factor.
* The square of a prestack with two points over an algebra has a point off the diagonal.
-/

namespace DerivedGeometry.PrestackProductSanity

universe u

open CategoryTheory Simplicial Opposite Limits SSet

variable {k : Type u} [CommRing k] {X Y W : Prestack k}

/-- The first component of a map into a product. -/
theorem lift_fst (f : W ⟶ X) (g : W ⟶ Y) : Prestack.prod.lift f g ≫ Prestack.prod.fst X Y = f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- The second component of a map into a product. -/
theorem lift_snd (f : W ⟶ X) (g : W ⟶ Y) : Prestack.prod.lift f g ≫ Prestack.prod.snd X Y = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

/-- A map into a product is determined by its components. -/
theorem hom_ext (f g : W ⟶ Prestack.prod X Y)
    (h₁ : f ≫ Prestack.prod.fst X Y = g ≫ Prestack.prod.fst X Y)
    (h₂ : f ≫ Prestack.prod.snd X Y = g ≫ Prestack.prod.snd X Y) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    (congrArg (fun m : W ⟶ X => Prestack.Hom.points m) h₁)
    (congrArg (fun m : W ⟶ Y => Prestack.Hom.points m) h₂)))

/-- The product with the point is the other factor. -/
theorem nonempty_point_prod_iso (Y : Prestack k) :
    Nonempty (Prestack.prod (Prestack.point k) Y ≅ Y) :=
  ⟨{ hom := Prestack.prod.snd _ _
     inv := Prestack.prod.lift (Prestack.toPoint Y) (𝟙 Y)
     hom_inv_id := hom_ext _ _
       (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
         ((Category.comp_id _).symm.trans ((Over.w _).trans
           ((Category.comp_id _).symm.trans (Over.w _)).symm))))
       (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
     inv_hom_id := lift_snd _ _ }⟩

/-- A pair of points over one algebra is a point of the product. -/
theorem exists_point (a : X.points _⦋0⦌) (b : Y.points _⦋0⦌)
    (h : X.proj.app _ a = Y.proj.app _ b) :
    ∃ p : (Prestack.prod X Y).points _⦋0⦌,
      (Prestack.Hom.points (Prestack.prod.fst X Y)).app _ p = a ∧
        (Prestack.Hom.points (Prestack.prod.snd X Y)).app _ p = b := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b)
    (yonedaEquiv.injective (by simp [h]))), ?_, ?_⟩
  · refine (yonedaEquiv_comp _ _).symm.trans ?_
    exact (congrArg yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _)
  · refine (yonedaEquiv_comp _ _).symm.trans ?_
    exact (congrArg yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _)

/-- The prestack with two points over each reduced algebra. -/
noncomputable abbrev twoPoints (k : Type u) [CommRing k] : Prestack k :=
  (ClassicalPrestack.ofFunctor
    ((Functor.const (CommAlgCat.{u} k)).obj (ULift.{u} Bool))).deRham

/-- One of the two points over an animated algebra. -/
noncomputable def pointAt (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (b : Bool) :
    (twoPoints k).points _⦋0⦌ :=
  ⟨(ComposableArrows.mk₀ ⟨((animatedAlgebras.reducedPiZero k).app _ A).obj 0, ⟨b⟩⟩, A),
    ComposableArrows.ext₀ rfl⟩

/-- The square of a prestack with two points has a point with different components. -/
theorem exists_off_diagonal (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ p : (Prestack.prod (twoPoints k) (twoPoints k)).points _⦋0⦌,
      (Prestack.Hom.points (Prestack.prod.fst (twoPoints k) (twoPoints k))).app _ p ≠
        (Prestack.Hom.points (Prestack.prod.snd (twoPoints k) (twoPoints k))).app _ p := by
  obtain ⟨p, hp, hp'⟩ := exists_point (X := twoPoints k) (Y := twoPoints k) (pointAt A false)
    (pointAt A true) rfl
  refine ⟨p, fun e => ?_⟩
  rw [hp, hp'] at e
  have e1 := congrArg (fun q : (twoPoints k).points _⦋0⦌ => (q.1.1.obj 0).2) e
  have e2 : (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ := e1
  exact Bool.false_ne_true (congrArg ULift.down e2)

end DerivedGeometry.PrestackProductSanity
