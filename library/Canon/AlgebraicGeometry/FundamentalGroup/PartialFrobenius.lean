import Mathlib.Algebra.CharP.Lemmas
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry

variable (p : ℕ) [hp : Fact p.Prime]

def frobeniusOfCastEqZero (R : Type*) [CommRing R] (h : (p : R) = 0) : R →+* R where
  __ := powMonoidHom p
  map_zero' := zero_pow hp.out.ne_zero
  map_add' x y := by
    obtain ⟨r, hr⟩ := (Commute.all x y).exists_add_pow_prime_eq hp.out
    change (x + y) ^ p = x ^ p + y ^ p
    rw [hr, h, zero_mul, zero_mul, zero_mul, add_zero]

noncomputable def Scheme.absoluteFrobenius (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0) : X ⟶ X :=
  have hU (U : X.Opensᵒᵖ) : ((p : ℕ) : X.presheaf.obj U) = 0 := by
    rw [← map_natCast (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op).hom, h, map_zero]
  let α : X.toPresheafedSpace.Hom X.toPresheafedSpace :=
    { base := 𝟙 _
      c :=
        { app U := CommRingCat.ofHom (frobeniusOfCastEqZero p _ (hU U))
          naturality U V i := by
            ext x
            exact (map_pow (X.presheaf.map i).hom x p).symm } }
  ⟨⟨α, fun x => ⟨fun a ha => by
    obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq a
    rw [PresheafedSpace.stalkMap_germ_apply] at ha
    have e : X.presheaf.germ ((TopologicalSpace.Opens.map α.base).obj U) x hxU (α.c.app (op U) s)
        = X.presheaf.germ U x hxU s ^ p := map_pow (X.presheaf.germ U x hxU).hom s p
    rwa [e, isUnit_pow_iff hp.out.ne_zero] at ha⟩⟩⟩

noncomputable def Scheme.partialFrobenius {n : ℕ} (Xs : Fin n → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) (i : Fin n) : ∏ᶜ Xs ⟶ ∏ᶜ Xs :=
  Limits.Pi.map (Function.update (fun j => 𝟙 (Xs j)) i ((Xs i).absoluteFrobenius p (hXs i)))

structure FiniteEtaleCoverWithIsos {X : Scheme.{u}} {ι : Type*} (F : ι → (X ⟶ X)) where
  Y : Scheme.{u}
  f : Y ⟶ X
  isFinite : IsFinite f
  etale : Etale f
  φ : ι → (Y ⟶ Y)
  isPullback : ∀ i, IsPullback (φ i) f f (F i)
  comm : ∀ i j, φ i ≫ φ j = φ j ≫ φ i

namespace FiniteEtaleCoverWithIsos

variable {X : Scheme.{u}} {ι : Type*} {F : ι → (X ⟶ X)}

@[ext]
structure Hom (A B : FiniteEtaleCoverWithIsos F) where
  hom : A.Y ⟶ B.Y
  w : hom ≫ B.f = A.f
  comm : ∀ i, A.φ i ≫ hom = hom ≫ B.φ i

instance : Category (FiniteEtaleCoverWithIsos F) where
  Hom := Hom
  id A := ⟨𝟙 _, Category.id_comp _, fun _ => by rw [Category.id_comp, Category.comp_id]⟩
  comp a b := ⟨a.hom ≫ b.hom, by rw [Category.assoc, b.w, a.w], fun i => by
    rw [← Category.assoc, a.comm, Category.assoc, b.comm, Category.assoc]⟩
  id_comp a := Hom.ext (Category.id_comp a.hom)
  comp_id a := Hom.ext (Category.comp_id a.hom)
  assoc a b c := Hom.ext (Category.assoc a.hom b.hom c.hom)

noncomputable def fiber (F : ι → (X ⟶ X)) {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ X) :
    FiniteEtaleCoverWithIsos F ⥤ Type u where
  obj A := {y : Spec (CommRingCat.of Ω) ⟶ A.Y // y ≫ A.f = s}
  map g := TypeCat.ofHom fun y => ⟨y.1 ≫ g.hom, by rw [Category.assoc, g.w, y.2]⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (Category.comp_id y.1)
  map_comp a b :=
    ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (Category.assoc y.1 a.hom b.hom).symm

end FiniteEtaleCoverWithIsos

abbrev PartialFrobeniusCover {n : ℕ} [NeZero n] (Xs : Fin n → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) : Type _ :=
  ObjectProperty.FullSubcategory
    fun A : FiniteEtaleCoverWithIsos (Scheme.partialFrobenius p Xs hXs) =>
    (List.ofFn (α := End A.Y) fun i => A.φ i).prod = A.Y.absoluteFrobenius p (by
      rw [← map_natCast (A.f ≫ Pi.π Xs 0).appTop.hom, hXs 0, map_zero])

abbrev partialFrobeniusFundamentalGroup {n : ℕ} [NeZero n] (Xs : Fin n → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ ∏ᶜ Xs) : Type (u + 1) :=
  Aut (ObjectProperty.ι _ ⋙ FiniteEtaleCoverWithIsos.fiber _ s :
    PartialFrobeniusCover p Xs hXs ⥤ Type u)

noncomputable def Scheme.baseChangeRelativeFrobenius (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0)
    (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] :
    X ⨯ Spec (CommRingCat.of k) ⟶ X ⨯ Spec (CommRingCat.of k) :=
  prod.map (X.absoluteFrobenius p h) (𝟙 _)

abbrev RelativeFrobeniusCover (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0)
    (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] : Type _ :=
  FiniteEtaleCoverWithIsos fun _ : Unit => X.baseChangeRelativeFrobenius p h k

abbrev relativeFrobeniusFundamentalGroup (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0)
    (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ X ⨯ Spec (CommRingCat.of k)) : Type (u + 1) :=
  Aut (FiniteEtaleCoverWithIsos.fiber (fun _ : Unit => X.baseChangeRelativeFrobenius p h k) s)

end AlgebraicGeometry
