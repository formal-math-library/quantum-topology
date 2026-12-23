import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Families of objects of a triangulated category

The families of objects of a pretriangulated category `T` indexed by a set `I`, that is, the
sheaves on the discrete space `I` with values in `T`, form a pretriangulated category: everything
is read at each index.
-/

universe v u

open CategoryTheory Limits MonoidalCategory Pretriangulated
open scoped ZeroObject

noncomputable section

namespace ComplementaryLemmas

/-- A family of objects of `T` indexed by `I`: a sheaf with values in `T` on the discrete
space `I`. -/
structure Family (T : Type u) (I : Type) : Type u where
  /-- The object at an index. -/
  obj : I → T

namespace Family

variable {T : Type u} [Category.{v} T] {I : Type}

/-- A map of families: a map at each index. -/
@[ext]
structure Hom (K L : Family T I) : Type v where
  /-- The map at an index. -/
  app (i : I) : K.obj i ⟶ L.obj i

instance : Category.{v} (Family T I) where
  Hom := Hom
  id K := ⟨fun i => 𝟙 (K.obj i)⟩
  comp a b := ⟨fun i => a.app i ≫ b.app i⟩

@[simp]
theorem id_app (K : Family T I) (i : I) : (𝟙 K : K ⟶ K).app i = 𝟙 (K.obj i) := rfl

@[simp]
theorem comp_app {K L M : Family T I} (a : K ⟶ L) (b : L ⟶ M) (i : I) :
    (a ≫ b).app i = a.app i ≫ b.app i := rfl

/-- Two maps of families are equal if they are equal at each index. -/
@[ext]
theorem hom_ext {K L : Family T I} {a b : K ⟶ L} (h : ∀ i, a.app i = b.app i) : a = b :=
  Hom.ext (funext h)

/-- The member of a family at an index, as a functor. -/
@[simps]
def eval (T : Type u) [Category.{v} T] (i : I) : Family T I ⥤ T where
  obj K := K.obj i
  map a := a.app i

/-- The functor of families given at each index by a functor. -/
@[simps]
def mapFamily {S : Type*} [Category* S] (F : S ⥤ T) (I : Type) : Family S I ⥤ Family T I where
  obj K := ⟨fun i => F.obj (K.obj i)⟩
  map a := ⟨fun i => F.map (a.app i)⟩

/-- Isomorphic functors give isomorphic functors of families. -/
@[simps]
def mapFamilyIso {S : Type*} [Category* S] {F G : S ⥤ T} (e : F ≅ G) (I : Type) :
    mapFamily F I ≅ mapFamily G I where
  hom :=
    { app K := ⟨fun i => e.hom.app (K.obj i)⟩
      naturality _ _ a := hom_ext fun i => e.hom.naturality (a.app i) }
  inv :=
    { app K := ⟨fun i => e.inv.app (K.obj i)⟩
      naturality _ _ a := hom_ext fun i => e.inv.naturality (a.app i) }
  hom_inv_id := NatTrans.ext (funext fun K => hom_ext fun i => e.hom_inv_id_app (K.obj i))
  inv_hom_id := NatTrans.ext (funext fun K => hom_ext fun i => e.inv_hom_id_app (K.obj i))

/-- An isomorphism of families from isomorphisms at each index. -/
@[simps]
def isoMk {K L : Family T I} (e : ∀ i, K.obj i ≅ L.obj i) : K ≅ L where
  hom := ⟨fun i => (e i).hom⟩
  inv := ⟨fun i => (e i).inv⟩

@[simp]
theorem app_eqToHom {K L : Family T I} (h : K = L) (i : I) :
    (eqToHom h : K ⟶ L).app i = eqToHom (congrArg (fun M => M.obj i) h) := by
  subst h
  rfl

instance [HasZeroObject T] : HasZeroObject (Family T I) := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := T)
  exact ⟨⟨fun _ => Z⟩, fun K => ⟨⟨⟨⟨fun _ => hZ.to_ _⟩⟩, fun _ => hom_ext fun _ =>
    hZ.eq_of_src _ _⟩⟩, fun K => ⟨⟨⟨⟨fun _ => hZ.from_ _⟩⟩, fun _ => hom_ext fun _ =>
      hZ.eq_of_tgt _ _⟩⟩⟩

section Monoidal

variable [MonoidalCategory T]

/-- The tensor product of families at each index. -/
instance : MonoidalCategory (Family T I) where
  tensorObj K L := ⟨fun i => K.obj i ⊗ L.obj i⟩
  tensorHom a b := ⟨fun i => a.app i ⊗ₘ b.app i⟩
  tensorHom_def a b := hom_ext fun i => MonoidalCategory.tensorHom_def (a.app i) (b.app i)
  whiskerLeft K _ _ a := ⟨fun i => K.obj i ◁ a.app i⟩
  whiskerRight a L := ⟨fun i => a.app i ▷ L.obj i⟩
  tensorUnit := ⟨fun _ => 𝟙_ T⟩
  associator K L M := isoMk fun i => α_ (K.obj i) (L.obj i) (M.obj i)
  leftUnitor K := isoMk fun i => λ_ (K.obj i)
  rightUnitor K := isoMk fun i => ρ_ (K.obj i)

end Monoidal

section Preadditive

variable [Preadditive T]

/-- Maps of families are added at each index. -/
def homEquiv (K L : Family T I) : (K ⟶ L) ≃ (∀ i, K.obj i ⟶ L.obj i) where
  toFun a := a.app
  invFun a := ⟨a⟩

instance (K L : Family T I) : AddCommGroup (K ⟶ L) := (homEquiv K L).addCommGroup

@[simp]
theorem add_app {K L : Family T I} (a b : K ⟶ L) (i : I) : (a + b).app i = a.app i + b.app i := rfl

@[simp]
theorem neg_app {K L : Family T I} (a : K ⟶ L) (i : I) : (-a).app i = -a.app i := rfl

instance : Preadditive (Family T I) where

@[simp]
theorem zero_app {K L : Family T I} (i : I) : (0 : K ⟶ L).app i = 0 := rfl

/-- The members of the zero family are zero. -/
theorem isZero_app [HasZeroObject T] (i : I) : IsZero ((0 : Family T I).obj i) :=
  (IsZero.iff_id_eq_zero _).2
    (congrArg (fun a => Hom.app a i) ((isZero_zero (Family T I)).eq_of_src (𝟙 _) 0))

end Preadditive

section Shift

variable [HasShift T ℤ]

/-- The shift of families at each index. -/
def shiftCore (T : Type u) [Category.{v} T] [HasShift T ℤ] (I : Type) :
    ShiftMkCore (Family T I) ℤ where
  F n := mapFamily (shiftFunctor T n) I
  zero := mapFamilyIso (shiftFunctorZero T ℤ) I
  add n m := mapFamilyIso (shiftFunctorAdd T n m) I
  assoc_hom_app n m p K := hom_ext fun i => by
    simp only [comp_app, app_eqToHom]
    exact (shiftFunctorAdd_assoc_hom_app n m p (K.obj i)).trans (by
      simp only [shiftFunctorAdd', Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app,
        Category.assoc]
      rfl)
  zero_add_hom_app n K := hom_ext fun i => by
    simp only [comp_app, app_eqToHom]
    exact shiftFunctorAdd_zero_add_hom_app n (K.obj i)
  add_zero_hom_app n K := hom_ext fun i => by
    simp only [comp_app, app_eqToHom]
    exact shiftFunctorAdd_add_zero_hom_app n (K.obj i)

instance : HasShift (Family T I) ℤ := hasShiftMk _ _ (shiftCore T I)

@[simp]
theorem shift_obj_obj (n : ℤ) (K : Family T I) (i : I) :
    ((shiftFunctor (Family T I) n).obj K).obj i = (shiftFunctor T n).obj (K.obj i) := rfl

@[simp]
theorem shift_map_app (n : ℤ) {K L : Family T I} (a : K ⟶ L) (i : I) :
    ((shiftFunctor (Family T I) n).map a).app i = (shiftFunctor T n).map (a.app i) := rfl

theorem shiftZero_hom_app (K : Family T I) (i : I) :
    ((shiftFunctorZero (Family T I) ℤ).hom.app K).app i =
      (shiftFunctorZero T ℤ).hom.app (K.obj i) := by
  rw [ShiftMkCore.shiftFunctorZero_eq]
  rfl

theorem shiftZero_inv_app (K : Family T I) (i : I) :
    ((shiftFunctorZero (Family T I) ℤ).inv.app K).app i =
      (shiftFunctorZero T ℤ).inv.app (K.obj i) := by
  rw [ShiftMkCore.shiftFunctorZero_eq]
  rfl

theorem shiftAdd_hom_app (n m : ℤ) (K : Family T I) (i : I) :
    ((shiftFunctorAdd (Family T I) n m).hom.app K).app i =
      (shiftFunctorAdd T n m).hom.app (K.obj i) := by
  rw [ShiftMkCore.shiftFunctorAdd_eq]
  rfl

theorem shiftAdd_inv_app (n m : ℤ) (K : Family T I) (i : I) :
    ((shiftFunctorAdd (Family T I) n m).inv.app K).app i =
      (shiftFunctorAdd T n m).inv.app (K.obj i) := by
  rw [ShiftMkCore.shiftFunctorAdd_eq]
  rfl

instance [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] (n : ℤ) :
    (shiftFunctor (Family T I) n).Additive where
  map_add := hom_ext fun _ => (shiftFunctor T n).map_add

end Shift

section Pretriangulated

variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The triangle at an index of a triangle of families. -/
@[simps]
def triangleAt (i : I) (X : Triangle (Family T I)) : Triangle T where
  obj₁ := X.obj₁.obj i
  obj₂ := X.obj₂.obj i
  obj₃ := X.obj₃.obj i
  mor₁ := X.mor₁.app i
  mor₂ := X.mor₂.app i
  mor₃ := X.mor₃.app i

/-- An isomorphism of triangles of families at an index. -/
def triangleAtIso (i : I) {X Y : Triangle (Family T I)} (e : X ≅ Y) :
    triangleAt i X ≅ triangleAt i Y :=
  Triangle.isoMk _ _ ((eval T i).mapIso (Triangle.π₁.mapIso e))
    ((eval T i).mapIso (Triangle.π₂.mapIso e)) ((eval T i).mapIso (Triangle.π₃.mapIso e))
    (congrArg (fun a => Hom.app a i) e.hom.comm₁) (congrArg (fun a => Hom.app a i) e.hom.comm₂)
    (congrArg (fun a => Hom.app a i) e.hom.comm₃)

/-- The families of objects of a pretriangulated category are pretriangulated: a triangle is
distinguished if it is so at each index. -/
instance : Pretriangulated (Family T I) where
  distinguishedTriangles := {X | ∀ i, triangleAt i X ∈ distTriang T}
  isomorphic_distinguished X hX Y e i :=
    isomorphic_distinguished _ (hX i) _ (triangleAtIso i e)
  contractible_distinguished K i :=
    isomorphic_distinguished _ (contractible_distinguished (K.obj i)) _ <|
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((isZero_app i).iso (isZero_zero T))
        ((Category.comp_id _).trans (Category.id_comp _).symm) ((isZero_zero T).eq_of_tgt _ _)
        ((isZero_app i).eq_of_src _ _)
  distinguished_cocone_triangle a := by
    choose Z b c h using fun i => distinguished_cocone_triangle (a.app i)
    exact ⟨⟨Z⟩, ⟨b⟩, ⟨c⟩, h⟩
  rotate_distinguished_triangle X :=
    forall_congr' fun i => rotate_distinguished_triangle (triangleAt i X)
  complete_distinguished_triangle_morphism X Y hX hY a b comm := by
    choose c hc hc' using fun i => complete_distinguished_triangle_morphism _ _ (hX i) (hY i)
      (a.app i) (b.app i) (congrArg (fun a => Hom.app a i) comm)
    exact ⟨⟨c⟩, hom_ext hc, hom_ext hc'⟩

end Pretriangulated

end Family

end ComplementaryLemmas
