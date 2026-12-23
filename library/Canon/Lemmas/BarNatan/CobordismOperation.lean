/-
The operation of a planar arc diagram on the morphisms of the cobordism categories: values,
identities and composition.
-/
import Canon.BarNatan.MorphismOperation

/-!
# The operation of a planar arc diagram on morphisms of the cobordism categories

The operation `BarNatan.ArcDiagram.coblMap` of a planar arc diagram on families of morphisms of
the categories `Cob3l` is the action on morphisms of the multilinear extension of the functor of
the diagram on cobordisms; so it respects identities and composition.

## Main results

* `BarNatan.ArcDiagram.mapClass_eq_coblMap`: the operation on the classes of formal combinations
  of cobordisms.
* `BarNatan.ArcDiagram.coblMap_eq_cobLift_map`: the operation on morphisms of `Cob3l` is the
  action of the multilinear extension of the functor on cobordisms.
* `BarNatan.ArcDiagram.coblMap_id`, `BarNatan.ArcDiagram.coblMap_comp`: it respects identities
  and composition.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The class of the combination glued from formal combinations of cobordisms is the value of the
operation of a planar arc diagram at the morphisms that they represent, whichever combinations
represent them. -/
theorem mapClass_eq_coblMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i)
    (x : ∀ i, Cobordism (X i).smoothing (Y i).smoothing →₀ ℤ)
    (hx : ∀ i, (CategoryTheory.Quotient.functor (localRel (ks i))).map
      (X := (X i).as) (Y := (Y i).as) (x i) = f i) :
    D.mapClass x = D.coblMap hD f := by
  obtain rfl : (fun i => (CategoryTheory.Quotient.functor (localRel (ks i))).map
      (X := (X i).as) (Y := (Y i).as) (x i)) = f := funext hx
  unfold coblMap
  exact (congrFun (congrFun
    (Quotient.finLiftOn_mk (S := fun i => Cob3l.homSetoid (X i) (Y i)) x) _) _).symm

/-- The operation of a planar arc diagram on families of morphisms of the categories `Cob3l` is
the action on morphisms of the multilinear extension of its functor on cobordisms. -/
theorem coblMap_eq_cobLift_map (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    D.coblMap hD f = (D.cobLift hD).map (X := X) (Y := Y) f :=
  (D.mapClass_eq_coblMap hD f _ fun i =>
      (CategoryTheory.Quotient.functor (localRel (ks i))).map_preimage (f i)).symm.trans
    ((D.mapClass_eq_cobLift_map hD _).trans
      (congrArg ((D.cobLift hD).map (X := X) (Y := Y)) (funext fun i =>
        (CategoryTheory.Quotient.functor (localRel (ks i))).map_preimage (f i))))

/-- The operation of a planar arc diagram sends a family of identities to the identity. -/
theorem coblMap_id (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (X : ∀ i, Cob3l (ks i)) :
    D.coblMap hD (fun i => 𝟙 (X i)) = 𝟙 (Cob3l.of (D.smoothing fun i => (X i).smoothing)) :=
  (D.coblMap_eq_cobLift_map hD _).trans ((D.cobLift hD).map_id X)

/-- The operation of a planar arc diagram respects composition, hole by hole. -/
theorem coblMap_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y Z : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    D.coblMap hD (fun i => f i ≫ g i) = D.coblMap hD f ≫ D.coblMap hD g :=
  (D.coblMap_eq_cobLift_map hD _).trans
    (((D.cobLift hD).map_comp (X := X) (Y := Y) (Z := Z) f g).trans
    (congrArg₂ (· ≫ ·) (D.coblMap_eq_cobLift_map hD f).symm
      (D.coblMap_eq_cobLift_map hD g).symm))

end ArcDiagram

end BarNatan
