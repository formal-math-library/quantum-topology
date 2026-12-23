import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import Mathlib.RingTheory.PicardGroup

/-!
# Stacks of invertible modules

* `ComplementaryLemmas.LineStack`: the invertible modules over a presheaf of rings, with their sections
  and pullbacks.
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory ChangeOfRings
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace ComplementaryLemmas

/-- The element `1 ⊗ m` of an extension of scalars. -/
def oneTmul {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {M : ModuleCat.{u} R} (m : M) :
    (ModuleCat.extendScalars f).obj M := (1 : S) ⊗ₜ[R, f] m

variable {C : Type w} [Category.{v} C]

/-- A pseudofunctor whose value at `T` is the groupoid of invertible modules over `𝒪(T)`, with the
extensions of scalars along the restrictions. -/
structure LineStack (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) where
  /-- The module of an object. -/
  sec (T : C) : F.obj ⟨op T⟩ ⥤ ModuleCat.{u} (𝒪.obj (op T))
  invertible {T : C} (x : F.obj ⟨op T⟩) : Module.Invertible (𝒪.obj (op T)) ((sec T).obj x)
  exists_obj {T : C} (M : ModuleCat.{u} (𝒪.obj (op T))) (h : Module.Invertible (𝒪.obj (op T)) M) :
    ∃ x, Nonempty ((sec T).obj x ≅ M)
  faithful (T : C) : (sec T).Faithful
  exists_map {T : C} {x y : F.obj ⟨op T⟩} (e : (sec T).obj x ≅ (sec T).obj y) :
    ∃ φ : x ⟶ y, (sec T).map φ = e.hom
  isGroupoid (T : C) : IsGroupoid (F.obj ⟨op T⟩)
  /-- The pullback of a section. -/
  res {Y T : C} (f : Y ⟶ T) (x : F.obj ⟨op T⟩) :
    (sec T).obj x → (sec Y).obj ((F.map f.op.toLoc).toFunctor.obj x)
  exists_iso {Y T : C} (f : Y ⟶ T) (x : F.obj ⟨op T⟩) :
    ∃ e : (ModuleCat.extendScalars (𝒪.map f.op).hom).obj ((sec T).obj x) ≅
      (sec Y).obj ((F.map f.op.toLoc).toFunctor.obj x),
      ∀ m, e.hom (oneTmul (𝒪.map f.op).hom m) = res f x m
  map_res {Y T : C} (f : Y ⟶ T) {x y : F.obj ⟨op T⟩} (φ : x ⟶ y) (m : (sec T).obj x) :
    (sec Y).map ((F.map f.op.toLoc).toFunctor.map φ) (res f x m) = res f y ((sec T).map φ m)
  mapComp_res {Z Y T : C} (g : Z ⟶ Y) (f : Y ⟶ T) (x : F.obj ⟨op T⟩) (m : (sec T).obj x) :
    (sec Z).map ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) (res (g ≫ f) x m) =
      res g _ (res f x m)

section Scalars

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {M : ModuleCat.{u} R}

theorem oneTmul_add (m n : M) : oneTmul f (m + n) = oneTmul f m + oneTmul f n :=
  TensorProduct.tmul_add _ _ _

theorem smul_oneTmul (s : S) (m : M) : s • oneTmul f m = s ⊗ₜ[R, f] m :=
  (ModuleCat.ExtendScalars.smul_tmul f _ _ _).trans
    (congrArg (fun t : S => t ⊗ₜ[R, f] m) (mul_one s))

theorem oneTmul_smul (r : R) (m : M) : oneTmul f (r • m) = f r • oneTmul f m := by
  rw [smul_oneTmul]
  let := Module.compHom S f
  exact (TensorProduct.smul_tmul (R := R) r (1 : S) m).symm.trans
    (congrArg (fun t : S => t ⊗ₜ[R, f] m) (mul_one _))

/-- The elements `1 ⊗ m` generate. -/
theorem oneTmul_induction {p : (ModuleCat.extendScalars f).obj M → Prop} (hz : p 0)
    (ha : ∀ a b, p a → p b → p (a + b)) (hs : ∀ (s : S) (m : M), p (s • oneTmul f m))
    (y : (ModuleCat.extendScalars f).obj M) : p y :=
  TensorProduct.induction_on (motive := p) y hz (fun s m => smul_oneTmul f s m ▸ hs s m) ha

/-- The universal property of an extension of scalars. -/
theorem exists_oneTmul (N : ModuleCat.{u} S) (g : M →+ N)
    (hg : ∀ (r : R) m, g (r • m) = f r • g m) : ∃ h : (ModuleCat.extendScalars f).obj M ⟶ N, ∀ m, h (oneTmul f m) = g m := by
  let g' : M ⟶ (ModuleCat.restrictScalars f).obj N :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj N)
      { toFun := g, map_add' := g.map_add, map_smul' := hg }
  refine ⟨((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm g', fun m => ?_⟩
  refine (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply _ _).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

end Scalars

namespace LineStack

variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}}
  (L : LineStack F 𝒪) {Z Y T : C}

/-- Pullback of an object. -/
abbrev pull (f : Y ⟶ T) (x : F.obj ⟨op T⟩) : F.obj ⟨op Y⟩ := (F.map f.op.toLoc).toFunctor.obj x

/-- The module of sections of an object. -/
abbrev S (x : F.obj ⟨op T⟩) : ModuleCat.{u} (𝒪.obj (op T)) := (L.sec T).obj x

theorem res_add (f : Y ⟶ T) (x : F.obj ⟨op T⟩) (m n : L.S x) :
    L.res f x (m + n) = L.res f x m + L.res f x n := by
  obtain ⟨e, he⟩ := L.exists_iso f x
  rw [← he, ← he, ← he, oneTmul_add, map_add]

theorem res_smul (f : Y ⟶ T) (x : F.obj ⟨op T⟩) (r : 𝒪.obj (op T)) (m : L.S x) :
    L.res f x (r • m) = (𝒪.map f.op).hom r • L.res f x m := by
  obtain ⟨e, he⟩ := L.exists_iso f x
  rw [← he, ← he, oneTmul_smul, map_smul]

theorem res_zero (f : Y ⟶ T) (x : F.obj ⟨op T⟩) : L.res f x 0 = 0 :=
  (AddMonoidHom.mk' (L.res f x) (L.res_add f x)).map_zero

/-- The pullbacks of sections generate. -/
theorem induction (f : Y ⟶ T) (x : F.obj ⟨op T⟩) {p : L.S (pull f x) → Prop} (h0 : p 0)
    (ha : ∀ a b, p a → p b → p (a + b)) (hs : ∀ (s : 𝒪.obj (op Y)) m, p (s • L.res f x m)) (y) :
    p y := by
  obtain ⟨e, he⟩ := L.exists_iso f x
  have h := oneTmul_induction (𝒪.map f.op).hom (p := fun z => p (e.hom z)) (by rwa [map_zero])
    (fun a b h h' => by rw [map_add]; exact ha _ _ h h')
    (fun s m => by rw [map_smul, he]; exact hs s m) (e.inv y)
  rwa [← ConcreteCategory.comp_apply, e.inv_hom_id] at h

/-- The universal property of a pullback. -/
theorem exists_ext (f : Y ⟶ T) (x : F.obj ⟨op T⟩) (N : ModuleCat.{u} (𝒪.obj (op Y)))
    (g : L.S x →+ N) (hg : ∀ (r : 𝒪.obj (op T)) m, g (r • m) = (𝒪.map f.op).hom r • g m) :
    ∃ h : L.S (pull f x) ⟶ N, ∀ m, h (L.res f x m) = g m := by
  obtain ⟨e, he⟩ := L.exists_iso f x
  obtain ⟨h, hh⟩ := exists_oneTmul (𝒪.map f.op).hom N g hg
  refine ⟨e.inv ≫ h, fun m => ?_⟩
  rw [← he, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply e.hom e.inv, e.hom_inv_id]
  exact hh m

/-- Maps from a pullback are determined by the pullbacks of sections. -/
theorem sec_ext {f : Y ⟶ T} {x : F.obj ⟨op T⟩} {N : ModuleCat.{u} (𝒪.obj (op Y))}
    {φ ψ : L.S (pull f x) ⟶ N} (h : ∀ m, φ (L.res f x m) = ψ (L.res f x m)) : φ = ψ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  refine L.induction f x (p := fun z => φ z = ψ z) ?_ (fun a b ha hb => ?_) (fun s m => ?_) z
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, ha, hb]
  · rw [map_smul, map_smul, h]

/-- Maps from a pullback are determined by the pullbacks of sections. -/
theorem hom_ext {f : Y ⟶ T} {x : F.obj ⟨op T⟩} {y : F.obj ⟨op Y⟩} {φ ψ : pull f x ⟶ y}
    (h : ∀ m, (L.sec Y).map φ (L.res f x m) = (L.sec Y).map ψ (L.res f x m)) : φ = ψ :=
  have := L.faithful Y
  (L.sec Y).map_injective (L.sec_ext h)

/-- Maps from a twofold pullback are determined by the pullbacks of sections. -/
theorem hom_ext₂ {g : Z ⟶ Y} {f : Y ⟶ T} {x : F.obj ⟨op T⟩} {y : F.obj ⟨op Z⟩}
    {φ ψ : pull g (pull f x) ⟶ y} (h : ∀ m, (L.sec Z).map φ (L.res g _ (L.res f x m)) =
      (L.sec Z).map ψ (L.res g _ (L.res f x m))) : φ = ψ :=
  L.hom_ext fun z => L.induction f x
    (p := fun z => (L.sec Z).map φ (L.res g _ z) = (L.sec Z).map ψ (L.res g _ z))
    (by rw [L.res_zero, map_zero, map_zero]) (fun a b ha hb => by
      rw [L.res_add, map_add, map_add, ha, hb]) (fun s m => by
      rw [L.res_smul, map_smul, map_smul, h]) z

variable {g : Z ⟶ Y} {f : Y ⟶ T} {k : Z ⟶ T} (hk : f.op.toLoc ≫ g.op.toLoc = k.op.toLoc)
  {x : F.obj ⟨op T⟩}

theorem mapComp'_res (m : L.S x) :
    (L.sec Z).map ((F.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc hk).hom.toNatTrans.app x)
      (L.res k x m) = L.res g _ (L.res f x m) := by
  obtain rfl : g ≫ f = k := congrArg (fun q => q.as.unop) hk
  have h : F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc hk =
    F.mapComp f.op.toLoc g.op.toLoc := F.mapComp'_eq_mapComp _ _
  rw [h]
  exact L.mapComp_res g f x m

/-- The transition from a pullback to the pullback to a further object. -/
def tr (y : L.S (pull f x)) : L.S (pull k x) :=
  (L.sec Z).map ((F.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc hk).inv.toNatTrans.app x)
    (L.res g _ y)

theorem map_hom_tr (y : L.S (pull f x)) :
    (L.sec Z).map ((F.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc hk).hom.toNatTrans.app x)
      (L.tr hk y) = L.res g _ y := by
  rw [tr, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
    CategoryTheory.Functor.map_id]
  rfl

theorem tr_res (m : L.S x) : L.tr hk (L.res f x m) = L.res k x m := by
  rw [tr, ← L.mapComp'_res hk, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    Cat.Hom.hom_inv_id_toNatTrans_app, CategoryTheory.Functor.map_id]
  rfl

theorem tr_add (y z : L.S (pull f x)) : L.tr hk (y + z) = L.tr hk y + L.tr hk z := by
  rw [tr, L.res_add, map_add]
  rfl

theorem tr_smul (s : 𝒪.obj (op Y)) (y : L.S (pull f x)) :
    L.tr hk (s • y) = (𝒪.map g.op).hom s • L.tr hk y := by
  rw [tr, L.res_smul, map_smul]
  rfl

end LineStack

end ComplementaryLemmas
