/-
Sheaves on functors to sets: families of objects over the elements of a functor.
-/
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# A sheaf theory on functors to sets

Let `J` be a category and let the spaces be the functors `X : J ⥤ Type w`: sets (`J` a point), sets
with an action of a group `G` (`J` the group), functors of points (`J` the algebras over a ring).  A
sheaf on `X` with values in `V` is a functor `M` on the category of elements of `X`: an object
`M (j, x)` for every `x : X j`, functorial in `j`.  The inverse image `f^*` is composition with `f`,
and the direct image `f_!` takes the direct sums over the fibres.  Here `f_!` is left adjoint to
`f^*`, and both are compatible with identities and composites.

Base change and the projection formula are in the files `BaseChange` and `Projection`.

## Main definitions

* `ComplementaryLemmas.FunctorSheaves.pull`: the inverse image.
* `ComplementaryLemmas.FunctorSheaves.push`: the direct image.
* `ComplementaryLemmas.FunctorSheaves.pushAdj`: the direct image is left adjoint to the inverse image.
* `ComplementaryLemmas.FunctorSheaves.pushId`, `ComplementaryLemmas.FunctorSheaves.pushComp`: the direct images
  along identities and composites.

## Main results

* `ComplementaryLemmas.FunctorSheaves.pushComp_assoc`: the isomorphisms for composites are associative.
-/

universe w v₁ u₁ v u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

variable {J : Type u₁} [Category.{v₁} J] (V : Type u) [Category.{v} V] {X Y Z : J ⥤ Type w}

/-- The inverse image of a family along a map of functors. -/
abbrev pull (f : X ⟶ Y) : (Y.Elements ⥤ V) ⥤ (X.Elements ⥤ V) :=
  (Functor.whiskeringLeft _ _ V).obj (CategoryOfElements.map f)

theorem pull_id (X : J ⥤ Type w) : pull V (𝟙 X) = 𝟭 _ :=
  rfl

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) : pull V (f ≫ g) = pull V g ⋙ pull V f :=
  rfl

/-- The fibre of a map of functors over an element. -/
abbrev Fiber (f : X ⟶ Y) (y : Y.Elements) : Type w := {x : X.obj y.1 // f.app y.1 x = y.2}

/-- The transport of a fibre along a map of elements. -/
def Fiber.map (f : X ⟶ Y) {y y' : Y.Elements} (φ : y ⟶ y') (x : Fiber f y) : Fiber f y' :=
  ⟨X.map φ.1 x.1, by rw [NatTrans.naturality_apply, x.2, φ.2]⟩

variable {V}

/-- The value of a family at a point of a fibre. -/
abbrev onFiber (f : X ⟶ Y) (M : X.Elements ⥤ V) (y : Y.Elements) (x : Fiber f y) : V :=
  M.obj ⟨y.1, x.1⟩

/-- The transport of the values of a family along a map of elements. -/
def onFiberMap (f : X ⟶ Y) (M : X.Elements ⥤ V) {y y' : Y.Elements} (φ : y ⟶ y') (x : Fiber f y) :
    onFiber f M y x ⟶ onFiber f M y' (x.map f φ) :=
  M.map ⟨φ.1, rfl⟩

variable [HasCoproducts.{w} V]

/-- The transport followed by the inclusion, for any way of writing the transported point. -/
theorem map_ι (f : X ⟶ Y) (M : X.Elements ⥤ V) {y y' : Y.Elements} (φ : y ⟶ y')
    {x : Fiber f y} {x' : Fiber f y'} (ψ : X.elementsMk y.1 x.1 ⟶ X.elementsMk y'.1 x'.1)
    (h : ψ.1 = φ.1) :
    M.map ψ ≫ Sigma.ι (onFiber f M y') x' =
      onFiberMap f M φ x ≫ Sigma.ι (onFiber f M y') (x.map f φ) := by
  obtain rfl : x' = x.map f φ := Subtype.ext
    (ψ.2.symm.trans (congrArg (fun a => X.map a x.1) h))
  obtain rfl : ψ = ⟨φ.1, rfl⟩ := Subtype.ext h
  rfl

/-- The sums of a family over the fibres of a map of functors. -/
def pushObj (f : X ⟶ Y) (M : X.Elements ⥤ V) : Y.Elements ⥤ V where
  obj y := ∐ onFiber f M y
  map {y y'} φ := Sigma.desc fun x => onFiberMap f M φ x ≫ Sigma.ι (onFiber f M y') (x.map f φ)
  map_id y := by
    refine Sigma.hom_ext _ _ fun x => ?_
    rw [Sigma.ι_desc, ← map_ι f M (𝟙 y) (x := x) (x' := x) (𝟙 _) rfl, M.map_id,
      Category.id_comp, Category.comp_id]
  map_comp {y y' y''} φ ψ := by
    refine Sigma.hom_ext _ _ fun x => ?_
    rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, ← map_ι f M (φ ≫ ψ)
      (x' := (x.map f φ).map f ψ) ((⟨φ.1, rfl⟩ : X.elementsMk y.1 x.1 ⟶ X.elementsMk y'.1 _) ≫
        ⟨ψ.1, rfl⟩) rfl, M.map_comp, Category.assoc]
    rfl

section

variable (f : X ⟶ Y) (M : X.Elements ⥤ V)

/-- The inclusion of the value at a point of the fibre. -/
def incl (y : Y.Elements) (x : Fiber f y) : onFiber f M y x ⟶ (pushObj f M).obj y :=
  Sigma.ι (onFiber f M y) x

variable {f M}

/-- A map out of the sum over a fibre. -/
def desc {y : Y.Elements} {W : V} (k : ∀ x, onFiber f M y x ⟶ W) : (pushObj f M).obj y ⟶ W :=
  Sigma.desc k

@[reassoc (attr := simp)]
theorem incl_desc {y : Y.Elements} {W : V} (k : ∀ x, onFiber f M y x ⟶ W) (x : Fiber f y) :
    incl f M y x ≫ desc k = k x :=
  Sigma.ι_desc _ _

theorem hom_ext {y : Y.Elements} {W : V} {a b : (pushObj f M).obj y ⟶ W}
    (h : ∀ x, incl f M y x ≫ a = incl f M y x ≫ b) : a = b :=
  Sigma.hom_ext _ _ h

variable (f M)

/-- The maps of the sums over the fibres, on each summand. -/
@[reassoc]
theorem incl_pushObj_map {y y' : Y.Elements} (φ : y ⟶ y') (x : Fiber f y) :
    incl f M y x ≫ (pushObj f M).map φ = onFiberMap f M φ x ≫ incl f M y' (x.map f φ) :=
  Sigma.ι_desc _ _

/-- The transport followed by the inclusion, for any way of writing the transported point. -/
theorem map_incl {y y' : Y.Elements} (φ : y ⟶ y') {x : Fiber f y} {x' : Fiber f y'}
    (ψ : X.elementsMk y.1 x.1 ⟶ X.elementsMk y'.1 x'.1) (h : ψ.1 = φ.1) :
    M.map ψ ≫ incl f M y' x' = incl f M y x ≫ (pushObj f M).map φ :=
  (map_ι f M φ ψ h).trans (incl_pushObj_map f M φ x).symm

end

/-- The sums of a map of families over the fibres. -/
def pushMap (f : X ⟶ Y) {M N : X.Elements ⥤ V} (α : M ⟶ N) : pushObj f M ⟶ pushObj f N where
  app y := desc fun x => α.app (X.elementsMk y.1 x.1) ≫ incl f N y x
  naturality y y' φ := hom_ext fun x => by
    rw [incl_pushObj_map_assoc, incl_desc, incl_desc_assoc, Category.assoc, incl_pushObj_map]
    exact α.naturality_assoc _ _

/-- The sum of a map of families over a fibre, on each summand. -/
@[reassoc]
theorem incl_pushMap (f : X ⟶ Y) {M N : X.Elements ⥤ V} (α : M ⟶ N) (y : Y.Elements)
    (x : Fiber f y) :
    incl f M y x ≫ (pushMap f α).app y = α.app (X.elementsMk y.1 x.1) ≫ incl f N y x :=
  incl_desc _ _

variable (V) in
/-- **The direct image** of a family along a map of functors, the sums over the fibres. -/
def push (f : X ⟶ Y) : (X.Elements ⥤ V) ⥤ (Y.Elements ⥤ V) where
  obj := pushObj f
  map := pushMap f
  map_id M := by
    ext y
    refine hom_ext fun x => ?_
    rw [incl_pushMap]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp α β := by
    ext y
    refine hom_ext fun x => ?_
    rw [NatTrans.comp_app, incl_pushMap, incl_pushMap_assoc, incl_pushMap, NatTrans.comp_app,
      Category.assoc]

/-- The map from the image of a point of the fibre over `y` to `y`. -/
def toBase (f : X ⟶ Y) {y : Y.Elements} (x : Fiber f y) :
    (CategoryOfElements.map f).obj (X.elementsMk y.1 x.1) ⟶ y :=
  ⟨𝟙 y.1, (Y.map_id_apply y.1 _).trans x.2⟩

/-- A family maps to the inverse image of its direct image. -/
def unitApp (f : X ⟶ Y) (M : X.Elements ⥤ V) : M ⟶ CategoryOfElements.map f ⋙ pushObj f M where
  app x := incl f M ((CategoryOfElements.map f).obj x) ⟨x.2, rfl⟩
  naturality x x' φ := map_incl f M ((CategoryOfElements.map f).map φ)
    (x := ⟨x.2, rfl⟩) (x' := ⟨x'.2, rfl⟩) φ rfl

/-- The maps to the base are natural. -/
theorem map_toBase (f : X ⟶ Y) {y y' : Y.Elements} (φ : y ⟶ y') (x : Fiber f y) :
    (CategoryOfElements.map f).map (⟨φ.1, rfl⟩ : X.elementsMk y.1 x.1 ⟶ X.elementsMk y'.1 _) ≫
      toBase f (x.map f φ) = toBase f x ≫ φ :=
  Subtype.ext ((Category.comp_id φ.1).trans (Category.id_comp φ.1).symm)

/-- The direct image of an inverse image maps to the family. -/
def counitApp (f : X ⟶ Y) (N : Y.Elements ⥤ V) : pushObj f (CategoryOfElements.map f ⋙ N) ⟶ N where
  app y := desc fun x => N.map (toBase f x)
  naturality y y' φ := hom_ext fun x => by
    rw [incl_pushObj_map_assoc, incl_desc, incl_desc_assoc]
    exact (N.map_comp _ _).symm.trans ((congrArg N.map (map_toBase f φ x)).trans (N.map_comp _ _))

/-- The counit on each summand. -/
@[reassoc]
theorem incl_counitApp (f : X ⟶ Y) (N : Y.Elements ⥤ V) (y : Y.Elements) (x : Fiber f y) :
    incl f (CategoryOfElements.map f ⋙ N) y x ≫ (counitApp f N).app y = N.map (toBase f x) :=
  incl_desc _ _

variable (V) in
/-- The direct image is left adjoint to the inverse image. -/
def pushAdj (f : X ⟶ Y) : push V f ⊣ pull V f where
  unit :=
    { app M := unitApp f M
      naturality M N α := by
        ext x
        exact (incl_pushMap f α ((CategoryOfElements.map f).obj x) ⟨x.2, rfl⟩).symm }
  counit :=
    { app N := counitApp f N
      naturality M N α := by
        ext y
        refine hom_ext fun x => ?_
        refine (incl_pushMap_assoc f (Functor.whiskerLeft (CategoryOfElements.map f) α) y x
          ((counitApp f N).app y)).trans ?_
        exact (congrArg _ (incl_counitApp f N y x)).trans ((α.naturality (toBase f x)).symm.trans
          (incl_counitApp_assoc f M y x (α.app y)).symm) }
  left_triangle_components M := by
    ext y
    refine hom_ext fun x => ?_
    refine (incl_pushMap_assoc f (unitApp f M) y x _).trans ?_
    refine (congrArg _ (incl_counitApp f (pushObj f M) y x)).trans ?_
    refine (map_incl f M (toBase f x) (x := ⟨x.1, rfl⟩) (x' := x) (𝟙 _) rfl).symm.trans ?_
    exact (congrArg (· ≫ _) (M.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  right_triangle_components N := by
    ext x
    exact (incl_counitApp f N ((CategoryOfElements.map f).obj x) ⟨x.2, rfl⟩).trans
      (N.map_id _)

variable (V)

/-- The direct image along the identity does nothing. -/
def pushId (X : J ⥤ Type w) : push V (𝟙 X) ≅ 𝟭 (X.Elements ⥤ V) :=
  Adjunction.leftAdjointIdIso (pushAdj V (𝟙 X)) (Iso.refl _)

/-- The direct image along a composite is the composite of the direct images. -/
def pushComp (f : X ⟶ Y) (g : Y ⟶ Z) : push V f ⋙ push V g ≅ push V (f ≫ g) :=
  Adjunction.leftAdjointCompIso (pushAdj V f) (pushAdj V g) (pushAdj V (f ≫ g)) (Iso.refl _)

/-- The isomorphisms for composites are associative. -/
theorem pushComp_assoc {W : J ⥤ Type w} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    Functor.isoWhiskerLeft (push V f) (pushComp V g h) ≪≫ pushComp V f (g ≫ h) =
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pushComp V f g) (push V h) ≪≫
        pushComp V (f ≫ g) h :=
  Adjunction.leftAdjointCompIso_assoc (pushAdj V f) (pushAdj V g) (pushAdj V h)
    (pushAdj V (f ≫ g)) (pushAdj V (g ≫ h)) (pushAdj V (f ≫ g ≫ h)) _ _ _ _ (by
      ext M x
      exact (Category.id_comp _).symm)

end ComplementaryLemmas.FunctorSheaves
