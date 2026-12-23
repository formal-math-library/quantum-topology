import Canon.Lemmas.CategoryTheory.FiberedCategory.Restriction
import Canon.Lemmas.CategoryTheory.FiberedCategory.StackDescent
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategoryStack
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The pseudofunctor of the fibres

The fibres of a fibred category form a pseudofunctor, whose total category is the fibred category.
The pseudofunctor of a stack in groupoids is a stack.

## Main definitions

* `CategoryTheory.Functor.Fiber.pullback f`: the inverse image of the objects of a fibre.
* `CategoryTheory.Functor.Fiber.fibres p`: the pseudofunctor of the fibres of `p`.
* `CategoryTheory.Functor.Fiber.totalFibres p`: the functor from its total category, fully faithful.

## Main results

* `CategoryTheory.Functor.Fiber.isStack_fibres`: the pseudofunctor of a stack is a stack.
-/

open CategoryTheory Functor IsPreFibered Opposite Bicategory
open Pseudofunctor.CoGrothendieck

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Fiber

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮} {R S T : 𝒮}

theorem obj_eq (a : Fiber p S) : p.obj (fiberInclusion.obj a) = S := a.2

instance (a : Fiber p S) : p.IsHomLift (𝟙 S) (𝟙 (fiberInclusion.obj a)) := IsHomLift.id a.2

/-- A morphism over an identity, as a morphism of the fibre. -/
def ofHom {a b : Fiber p S} (m : fiberInclusion.obj a ⟶ fiberInclusion.obj b)
    (hm : p.IsHomLift (𝟙 S) m) : a ⟶ b :=
  ⟨m, hm⟩

@[simp]
theorem map_ofHom {a b : Fiber p S} (m : fiberInclusion.obj a ⟶ fiberInclusion.obj b)
    (hm : p.IsHomLift (𝟙 S) m) : fiberInclusion.map (ofHom m hm) = m :=
  rfl

section Pullback

variable [p.IsFibered]

/-- The inverse image of the objects of a fibre. -/
def pullback (f : R ⟶ S) : Fiber p S ⥤ Fiber p R where
  obj a := .mk (pullbackObj_proj (obj_eq a) f)
  map {a b} m := homMk p R (IsCartesian.map p f (pullbackMap (obj_eq b) f)
    (pullbackMap (obj_eq a) f ≫ fiberInclusion.map m))
  map_id a := hom_ext (by
    have := IsHomLift.id (pullbackObj_proj (obj_eq a) f)
    exact (IsCartesian.map_uniq p f (pullbackMap (obj_eq a) f) _ (𝟙 _) (by simp)).symm)
  map_comp {a b c} m n := hom_ext (IsCartesian.map_uniq p f (pullbackMap (obj_eq c) f) _
    (IsCartesian.map p f (pullbackMap (obj_eq b) f) (pullbackMap (obj_eq a) f ≫ _) ≫
      IsCartesian.map p f (pullbackMap (obj_eq c) f) (pullbackMap (obj_eq b) f ≫ _))
    (by simp)).symm

/-- The cartesian morphism from the inverse image. -/
def pullbackHom (f : R ⟶ S) (a : Fiber p S) :
    fiberInclusion.obj ((pullback f).obj a) ⟶ fiberInclusion.obj a :=
  pullbackMap (obj_eq a) f

instance (f : R ⟶ S) (a : Fiber p S) : p.IsCartesian f (pullbackHom f a) :=
  inferInstanceAs (p.IsCartesian f (pullbackMap (obj_eq a) f))

section

variable {f : R ⟶ S} {a b : Fiber p S} {c : Fiber p R}

@[reassoc (attr := simp)]
theorem pullback_map_comp (m : a ⟶ b) : fiberInclusion.map ((pullback f).map m) ≫ pullbackHom f b =
    pullbackHom f a ≫ fiberInclusion.map m := by
  exact IsCartesian.fac p f (pullbackMap (obj_eq b) f)
    (pullbackMap (obj_eq a) f ≫ fiberInclusion.map m)

theorem pullback_hom_ext {m n : c ⟶ (pullback f).obj a}
    (h : fiberInclusion.map m ≫ pullbackHom f a = fiberInclusion.map n ≫ pullbackHom f a) : m = n :=
  hom_ext (IsCartesian.ext p f (pullbackHom f a) _ _ h)

theorem eqToHom_comp_pullbackHom {f g : R ⟶ S} (h : f = g)
    (e : (pullback f).obj a = (pullback g).obj a) :
    fiberInclusion.map (eqToHom e) ≫ pullbackHom g a = pullbackHom f a := by
  subst h
  exact Category.id_comp _

variable (f) in
/-- The morphism to the inverse image that is given by a morphism over `f`. -/
def lift (m : fiberInclusion.obj c ⟶ fiberInclusion.obj a) (hm : p.IsHomLift f m) :
    c ⟶ (pullback f).obj a :=
  ofHom (IsCartesian.map p f (pullbackHom f a) m) inferInstance

@[reassoc (attr := simp)]
theorem lift_comp (m : fiberInclusion.obj c ⟶ fiberInclusion.obj a) (hm : p.IsHomLift f m) :
    fiberInclusion.map (lift f m hm) ≫ pullbackHom f a = m :=
  IsCartesian.fac p f (pullbackHom f a) m

theorem pullback_hom_ext₂ {g : S ⟶ T} {a : Fiber p T}
    {m n : c ⟶ (pullback f).obj ((pullback g).obj a)}
    (h : fiberInclusion.map m ≫ pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a =
      fiberInclusion.map n ≫ pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a) : m = n :=
  hom_ext (IsCartesian.ext p (f ≫ g) (pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a) _ _ h)

end

/-- The inverse image of an object under an identity. -/
def pullbackObjId (a : Fiber p S) : (pullback (𝟙 S)).obj a ≅ a where
  hom := ofHom (pullbackHom (𝟙 S) a) inferInstance
  inv := lift (𝟙 S) (𝟙 (fiberInclusion.obj a)) inferInstance
  hom_inv_id := pullback_hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

@[simp]
theorem map_pullbackObjId_hom (a : Fiber p S) :
    fiberInclusion.map (pullbackObjId a).hom = pullbackHom (𝟙 S) a :=
  rfl

theorem pullbackObjId_inv_comp (a : Fiber p S) :
    fiberInclusion.map (pullbackObjId a).inv ≫ pullbackHom (𝟙 S) a = 𝟙 _ :=
  lift_comp _ _

/-- The inverse image of an object under a composite. -/
def pullbackObjComp (f : R ⟶ S) (g : S ⟶ T) (a : Fiber p T) :
    (pullback (f ≫ g)).obj a ≅ (pullback f).obj ((pullback g).obj a) where
  hom := ofHom (IsCartesian.map p (f ≫ g)
    (pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a) (pullbackHom (f ≫ g) a)) inferInstance
  inv := lift (f ≫ g) (pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a) inferInstance
  hom_inv_id := pullback_hom_ext (by simp)
  inv_hom_id := pullback_hom_ext₂ (by simp)

@[reassoc (attr := simp)]
theorem pullbackObjComp_hom_comp (f : R ⟶ S) (g : S ⟶ T) (a : Fiber p T) :
    fiberInclusion.map (pullbackObjComp f g a).hom ≫
      pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a = pullbackHom (f ≫ g) a :=
  IsCartesian.fac p (f ≫ g) (pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a) _

@[reassoc (attr := simp)]
theorem pullbackObjComp_inv_comp (f : R ⟶ S) (g : S ⟶ T) (a : Fiber p T) :
    fiberInclusion.map (pullbackObjComp f g a).inv ≫ pullbackHom (f ≫ g) a =
      pullbackHom f ((pullback g).obj a) ≫ pullbackHom g a :=
  lift_comp _ _

/-- The inverse image under an identity. -/
def pullbackId (S : 𝒮) : pullback (p := p) (𝟙 S) ≅ 𝟭 (Fiber p S) :=
  NatIso.ofComponents pullbackObjId fun _ ↦ hom_ext (by simp)

/-- The inverse image under a composite. -/
def pullbackComp (f : R ⟶ S) (g : S ⟶ T) : pullback (p := p) (f ≫ g) ≅ pullback g ⋙ pullback f :=
  NatIso.ofComponents (pullbackObjComp f g) fun _ ↦ pullback_hom_ext₂ (by simp)

theorem pullback_comp_id (f : R ⟶ S) (a : Fiber p S) :
    fiberInclusion.map ((pullbackObjComp f (𝟙 _) a).hom ≫
      (pullback f).map (pullbackObjId a).hom ≫ 𝟙 _) ≫ pullbackHom f a =
        pullbackHom (f ≫ 𝟙 S) a := by
  simp

theorem pullback_id_comp (f : R ⟶ S) (a : Fiber p S) :
    fiberInclusion.map ((pullbackObjComp (𝟙 _) f a).hom ≫
      (pullbackObjId ((pullback f).obj a)).hom ≫ 𝟙 _) ≫ pullbackHom f a =
        pullbackHom (𝟙 R ≫ f) a := by
  simp

theorem pullback_assoc {U : 𝒮} (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (a : Fiber p U) :
    fiberInclusion.map ((pullbackObjComp f (g ≫ h) a).hom ≫
      (pullback f).map (pullbackObjComp g h a).hom ≫ 𝟙 _ ≫
        (pullbackObjComp f g ((pullback h).obj a)).inv ≫ (pullbackObjComp (f ≫ g) h a).inv) ≫
          pullbackHom ((f ≫ g) ≫ h) a = pullbackHom (f ≫ g ≫ h) a := by
  simp

variable (p) in
/-- The fibres of a fibred category, as a pseudofunctor. -/
def fibres : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂} :=
  LocallyDiscrete.mkPseudofunctor (fun S ↦ Cat.of (Fiber p S.unop))
    (fun f ↦ (pullback f.unop).toCatHom)
    (fun S ↦ Cat.Hom.isoMk (pullbackId S.unop))
    (fun f g ↦ Cat.Hom.isoMk (pullbackComp g.unop f.unop))
    (fun f g h ↦ by
      ext a
      rw [Cat.eqToHom_app]
      exact pullback_hom_ext ((pullback_assoc h.unop g.unop f.unop a).trans
        (eqToHom_comp_pullbackHom (Category.assoc _ _ _).symm _).symm))
    (fun f ↦ by
      ext a
      rw [Cat.eqToHom_app]
      exact pullback_hom_ext ((pullback_comp_id f.unop a).trans
        (eqToHom_comp_pullbackHom (Category.comp_id _) _).symm))
    (fun f ↦ by
      ext a
      rw [Cat.eqToHom_app]
      exact pullback_hom_ext ((pullback_id_comp f.unop a).trans
        (eqToHom_comp_pullbackHom (Category.id_comp _) _).symm))

section

variable {a : Fiber p R} {b : Fiber p S} {f : R ⟶ S}

theorem map_comp_pullbackHom {c : Fiber p T} {g : S ⟶ T} (m : a ⟶ (pullback f).obj b)
    (n : b ⟶ (pullback g).obj c) :
    fiberInclusion.map (m ≫ (pullback f).map n ≫ (pullbackObjComp f g c).inv) ≫
      pullbackHom (f ≫ g) c =
    (fiberInclusion.map m ≫ pullbackHom f b) ≫ fiberInclusion.map n ≫ pullbackHom g c := by
  simp

theorem isHomLift_comp_pullbackHom (m : a ⟶ (pullback f).obj b) :
    p.IsHomLift f (fiberInclusion.map m ≫ pullbackHom f b) :=
  inferInstance

theorem eq_of_comp_pullbackHom_eq {g : R ⟶ S} {m : a ⟶ (pullback f).obj b}
    {n : a ⟶ (pullback g).obj b}
    (h : fiberInclusion.map m ≫ pullbackHom f b = fiberInclusion.map n ≫ pullbackHom g b) :
    f = g := by
  rw [IsHomLift.fac p f (fiberInclusion.map m ≫ pullbackHom f b),
    IsHomLift.fac p g (fiberInclusion.map n ≫ pullbackHom g b)]
  simp only [h]

end

variable (p) in
/-- The functor from the total category of the fibres to the fibred category. -/
def totalFibres : ∫ᶜ fibres p ⥤ 𝒳 where
  obj a := fiberInclusion.obj a.fiber
  map {_ b} f := fiberInclusion.map f.fiber ≫ pullbackHom f.base b.fiber
  map_id a := pullbackObjId_inv_comp a.fiber
  map_comp f g := map_comp_pullbackHom f.fiber g.fiber

theorem map_totalFibres_map {a b : ∫ᶜ fibres p} (f : a ⟶ b) :
    p.map ((totalFibres p).map f) ≫ eqToHom (obj_eq b.fiber) = eqToHom (obj_eq a.fiber) ≫ f.base :=
  (@IsHomLift.commSq _ _ _ _ p _ _ _ _ f.base _ (isHomLift_comp_pullbackHom f.fiber)).w

instance : (totalFibres p).Faithful where
  map_injective {_ _} f g h := by
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨g₁, g₂⟩ := g
    obtain rfl : f₁ = g₁ := eq_of_comp_pullbackHom_eq h
    exact congrArg _ (pullback_hom_ext h)

instance : (totalFibres p).Full where
  map_surjective {a b} m :=
    let f : a.base ⟶ b.base := eqToHom (obj_eq a.fiber).symm ≫ p.map m ≫ eqToHom (obj_eq b.fiber)
    have h := IsHomLift.of_fac p f m (obj_eq a.fiber) (obj_eq b.fiber) rfl
    ⟨⟨f, lift f m h⟩, lift_comp m h⟩

end Pullback

/-- The fibres of a category fibred in groupoids are groupoids. -/
instance isIso_of_isFiberedInGroupoids [p.IsFiberedInGroupoids] {a b : Fiber p S} (m : a ⟶ b) :
    IsIso m := by
  have : IsIso (fiberInclusion.map m) := IsStronglyCartesian.isIso_of_base_isIso p (𝟙 S) _
  exact ⟨ofHom (CategoryTheory.inv (fiberInclusion.map m)) inferInstance, hom_ext (by simp),
    hom_ext (by simp)⟩

theorem isGroupoid_fibres [p.IsFiberedInGroupoids] (T : 𝒮) : IsGroupoid ((fibres p).obj ⟨op T⟩) :=
  ⟨fun m ↦ isIso_of_isFiberedInGroupoids m⟩

/-- **The pseudofunctor of the fibres of a stack in groupoids is a stack.** -/
theorem isStack_fibres [Limits.HasPullbacks 𝒮] {J : GrothendieckTopology 𝒮}
    [hp : p.IsStackInGroupoids J] : (fibres p).IsStack J := by
  refine (isStackInGroupoids_forget_iff isGroupoid_fibres).1 (isStackInGroupoids_of_restriction
    (F := 𝟭 𝒮) (Φ := totalFibres p) (fun a ↦ eqToIso (obj_eq a.fiber)) map_totalFibres_map
    (fun t x hx ↦ ?_) hp.gluesHom hp.gluesObj (idCoverPreserving J))
  exact ⟨⟨t, ⟨x, hx⟩⟩, rfl, Iso.refl _, (congrArg (· ≫ eqToHom hx) (p.map_id x)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)⟩

end CategoryTheory.Functor.Fiber
