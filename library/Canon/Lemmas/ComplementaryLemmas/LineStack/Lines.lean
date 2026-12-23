import Canon.CategoryTheory.Bicategory.PseudofunctorCore
import Canon.Lemmas.ComplementaryLemmas.LineStack.Basic
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.StackCoherence
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# The groupoids of invertible modules
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory ChangeOfRings

namespace ComplementaryLemmas

variable {C : Type w} [Category.{v} C] (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Modules over the values of a presheaf of rings, with their extensions of scalars. -/
abbrev modulesOver : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  𝒪.toPseudofunctor.comp CommRingCat.moduleCatExtendScalarsPseudofunctor

/-- Invertible modules. -/
def invertibleOver : (modulesOver 𝒪).ObjectProperty where
  prop T := fun (M : ModuleCat.{u} (𝒪.obj T.as)) => Module.Invertible (𝒪.obj T.as) M

/-- Extensions of scalars of invertible modules are invertible. -/
theorem invertible_extendScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} R) (h : Module.Invertible R M) :
    Module.Invertible S ((ModuleCat.extendScalars f).obj M) :=
  let := f.toAlgebra
  inferInstanceAs (Module.Invertible S (TensorProduct R S M))

instance : (invertibleOver 𝒪).IsClosedUnderMapObj where
  map_obj hM f := invertible_extendScalars (𝒪.map f.as).hom _ hM

/-- The groupoids of invertible modules over the values of a presheaf of rings. -/
def lines : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (invertibleOver 𝒪).fullsubcategory.coreLocallyDiscrete

namespace Lines

variable {𝒪} {T Y Z : C}

/-- The module of an object. -/
abbrev mod (x : (lines 𝒪).obj ⟨op T⟩) : ModuleCat.{u} (𝒪.obj (op T)) := x.of.obj

/-- The linear map of a morphism. -/
def lin {x y : (lines 𝒪).obj ⟨op T⟩} (φ : x ⟶ y) : mod x ⟶ mod y := φ.iso.hom.hom

/-- The pullback of a section. -/
def res (f : Y ⟶ T) (x : (lines 𝒪).obj ⟨op T⟩) (m : mod x) :
    mod (((lines 𝒪).map f.op.toLoc).toFunctor.obj x) :=
  oneTmul (𝒪.map f.op).hom m

theorem eqToHom_tmul {R S : Type u} [CommRing R] [CommRing S] {φ₁ φ₂ : R →+* S} (e : φ₁ = φ₂)
    (M : ModuleCat.{u} R)
    (h : (ModuleCat.extendScalars φ₁).obj M = (ModuleCat.extendScalars φ₂).obj M)
    (s : S) (x : M) : (eqToHom h).hom (s ⊗ₜ[R, φ₁] x) = s ⊗ₜ[R, φ₂] x := by
  subst e
  rfl

/-- The structure isomorphisms of extensions of scalars. -/
theorem extendScalars_mapComp {R S U : LocallyDiscrete CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ U)
    (M : ModuleCat.{u} R.as) :
    (CommRingCat.moduleCatExtendScalarsPseudofunctor.mapComp a b).hom.toNatTrans.app M =
      (ModuleCat.extendScalarsComp a.as.hom b.as.hom).hom.app M := by
  rw [CommRingCat.moduleCatExtendScalarsPseudofunctor_mapComp]
  rfl

variable (g : Z ⟶ Y) (f : Y ⟶ T) (x : (lines 𝒪).obj ⟨op T⟩)

/-- The structure isomorphisms of the groupoids of invertible modules. -/
theorem lin_mapComp_hom : ∃ h,
    lin (((lines 𝒪).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) = eqToHom h ≫
      (ModuleCat.extendScalarsComp (𝒪.map f.op).hom (𝒪.map g.op).hom).hom.app (mod x) := by
  have h := (congrArg (fun φ => φ.hom) (Pseudofunctor.coreLocallyDiscrete_mapComp_app
    (invertibleOver 𝒪).fullsubcategory f.op.toLoc g.op.toLoc x)).trans
      (Pseudofunctor.fullsubcategory_mapComp_app (invertibleOver 𝒪) f.op.toLoc g.op.toLoc x.of)
  obtain ⟨h', e'⟩ := Pseudofunctor.comp_mapComp_app 𝒪
    CommRingCat.moduleCatExtendScalarsPseudofunctor f.op.toLoc g.op.toLoc x.of.obj
  exact ⟨h', (h.trans e').trans (congrArg (_ ≫ ·) (extendScalars_mapComp _ _ _))⟩

theorem lin_mapComp_hom_res (m : mod x) :
    lin (((lines 𝒪).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) (res (g ≫ f) x m) =
      res g _ (res f x m) := by
  have e : (𝒪.map (g ≫ f).op).hom = (𝒪.map g.op).hom.comp (𝒪.map f.op).hom :=
    congrArg CommRingCat.Hom.hom (𝒪.map_comp f.op g.op)
  obtain ⟨h, e'⟩ := lin_mapComp_hom g f x
  rw [e']
  refine (congrArg ((ModuleCat.extendScalarsComp (𝒪.map f.op).hom (𝒪.map g.op).hom).hom.app
    (mod x)) (eqToHom_tmul e (mod x) h 1 m)).trans ?_
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul _ _ _ _

end Lines

/-- The groupoids of invertible modules, with their sections. -/
def lineStack : LineStack (lines 𝒪) 𝒪 where
  sec _ :=
    { obj := fun x => Lines.mod (𝒪 := 𝒪) x
      map := fun φ => Lines.lin (𝒪 := 𝒪) φ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invertible x := x.of.property
  exists_obj M h := ⟨⟨⟨M, h⟩⟩, ⟨Iso.refl _⟩⟩
  faithful _ := ⟨fun h => Core.hom_ext (ObjectProperty.hom_ext _ h)⟩
  exists_map e := ⟨⟨ObjectProperty.isoMk _ e⟩, rfl⟩
  isGroupoid T :=
    inferInstanceAs (IsGroupoid (Core ((invertibleOver 𝒪).fullsubcategory.obj ⟨op T⟩)))
  res f x := Lines.res f x
  exists_iso _ _ := ⟨Iso.refl _, fun _ => rfl⟩
  map_res _ _ _ _ _ := rfl
  mapComp_res g f x m := Lines.lin_mapComp_hom_res g f x m

end ComplementaryLemmas
