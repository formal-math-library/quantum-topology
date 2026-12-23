/-
Direct summands of contravariant dg functors as functors to complexes.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Projection
import Canon.Lemmas.ChainFactorization.DerivedExtension.SplitPairing

/-!
# Summands of contravariant dg functors

A contravariant dg functor `X` with projections of its complexes whose images are closed under the
action has these images as a contravariant dg functor.  The images need not have a complement that
is closed under the action.  Quasi-isomorphisms that commute with the projections restrict to
quasi-isomorphisms of the images.

## Main definitions

* `ChainFactorization.DerivedExtension.Summand`: such projections.
* `ChainFactorization.DerivedExtension.Summand.functor`: the images.
* `ChainFactorization.DerivedExtension.Summand.pairing`: a pairing of images.

## Main results

* `ChainFactorization.DerivedExtension.Summand.isHomologyIso_map`.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A]

/-- Projections of the complexes of a contravariant dg functor whose images are closed under the
action. -/
structure Summand (X : ContravariantFunctor.{u, u, u, u} R A) where
  /-- The projection at an object. -/
  proj : ∀ a : A, X.obj a →ₗ[R] X.obj a
  proj_proj : ∀ {a : A} (x : X.obj a), proj a (proj a x) = proj a x
  proj_mem : ∀ {a : A} {n : ℤ} {x : X.obj a}, x ∈ X.deg a n → proj a x ∈ X.deg a n
  d_proj : ∀ {a : A} (x : X.obj a), X.d a (proj a x) = proj a (X.d a x)
  proj_act : ∀ {a a' : A} (φ : a ⟶ a') (x : X.obj a'),
    proj a (X.act φ (proj a' x)) = X.act φ (proj a' x)

namespace Summand

variable {X : ContravariantFunctor.{u, u, u, u} R A} (S : Summand X)

/-- The projection of the complex at an object. -/
@[reducible]
def complexProj (a : A) : (ofFamily X.toComplexFamily a).Projection where
  proj := S.proj a
  proj_proj := S.proj_proj
  proj_mem := S.proj_mem
  d_proj := S.d_proj

theorem mem_range {a : A} {x : X.obj a} : x ∈ LinearMap.range (S.proj a) ↔ S.proj a x = x :=
  (S.complexProj a).mem_range

/-- **The images of the projections as a contravariant dg functor.** -/
@[reducible]
def functor : ContravariantFunctor.{u, u, u, u} R A where
  obj a := (S.complexProj a).image.carrier
  deg a := (S.complexProj a).image.deg
  decomposition a := (S.complexProj a).image.decomposition
  d a := (S.complexProj a).image.d
  d_mem {a _ _} h := (S.complexProj a).image.d_mem h
  d_d {a} x := (S.complexProj a).image.d_d x
  act {a a'} := LinearMap.mk₂ R (fun φ x => ⟨X.act φ x.1, S.mem_range.2 (by
      rw [← S.mem_range.1 x.2, S.proj_act])⟩)
    (fun φ ψ x => Subtype.ext (LinearMap.congr_fun (map_add X.act φ ψ) x.1))
    (fun c φ x => Subtype.ext (LinearMap.congr_fun (map_smul X.act c φ) x.1))
    (fun φ x y => Subtype.ext (map_add (X.act φ) x.1 y.1))
    fun c φ x => Subtype.ext (map_smul (X.act φ) c x.1)
  act_mem hφ hx := X.act_mem hφ hx
  d_act φ x hx := Subtype.ext (X.d_act φ hx)
  act_id x := Subtype.ext (X.act_id x.1)
  act_comp φ ψ x := Subtype.ext (X.act_comp φ ψ x.1)

/-- The inclusion of the images. -/
def incl : ContravariantFunctor.Hom S.functor X where
  app a := Submodule.subtype _
  app_mem h := h
  d_app _ := rfl
  app_act _ _ := rfl

/-- A transformation with values in the images. -/
def lift {Z : ContravariantFunctor.{u, u, u, u} R A} (r : ContravariantFunctor.Hom Z X)
    (h : ∀ a z, S.proj a (r.app a z) = r.app a z) : ContravariantFunctor.Hom Z S.functor where
  app a := (r.app a).codRestrict _ fun z => S.mem_range.2 (h a z)
  app_mem hz := r.app_mem hz
  d_app z := Subtype.ext (r.d_app z)
  app_act φ z := Subtype.ext (r.app_act φ z)

end Summand

variable [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B] [Preadditive B]
  [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {X X' X'' : ContravariantFunctor.{u, u, u, u} R A}
  {Y : ContravariantFunctor.{u, u, u, u} R B}

namespace Summand

/-- A transformation over a functor that commutes with the projections. -/
def map (S : Summand X) (T : Summand Y) (r : ContravariantFunctor.Hom X (precomp f Y))
    (h : ∀ a x, r.app a (S.proj a x) = T.proj (f.obj a) (r.app a x)) :
    ContravariantFunctor.Hom S.functor (precomp f T.functor) where
  app a := (r.app a).restrict (GComplex.Projection.apply_mem_range (P := S.complexProj a)
    (Q := T.complexProj (f.obj a)) (h a))
  app_mem hx := r.app_mem hx
  d_app x := Subtype.ext (r.d_app x.1)
  app_act φ x := Subtype.ext (r.app_act φ x.1)

/-- Quasi-isomorphisms that commute with the projections are quasi-isomorphisms on the images. -/
theorem isHomologyIso_map (S : Summand X) (T : Summand Y)
    {r : ContravariantFunctor.Hom X (precomp f Y)}
    (h : ∀ a x, r.app a (S.proj a x) = T.proj (f.obj a) (r.app a x)) {a : A}
    (hr : IsHomologyIso (X.d a) (Y.d (f.obj a)) (r.app a)) :
    IsHomologyIso (S.functor.d a) (T.functor.d (f.obj a)) ((S.map T r h).app a) :=
  GComplex.Projection.isHomologyIso_restrict (P := S.complexProj a) (Q := T.complexProj (f.obj a))
    (h a) hr

/-- A pairing that sends the images of projections into that of a third one. -/
def pairing (S : Summand X) (S' : Summand X') (S'' : Summand X'') (π : Pairing X X' X'')
    (h : ∀ a a' x x', S''.proj _ (π.mul a a' (S.proj a x) (S'.proj a' x')) =
      π.mul a a' (S.proj a x) (S'.proj a' x')) :
    Pairing S.functor S'.functor S''.functor where
  mul a a' := LinearMap.mk₂ R (fun x y => ⟨π.mul a a' x.1 y.1, S''.mem_range.2 (by
      rw [← S.mem_range.1 x.2, ← S'.mem_range.1 y.2, h])⟩)
    (fun x y z => Subtype.ext (LinearMap.congr_fun (map_add (π.mul a a') x.1 y.1) z.1))
    (fun c x y => Subtype.ext (LinearMap.congr_fun (map_smul (π.mul a a') c x.1) y.1))
    (fun x y z => Subtype.ext (map_add (π.mul a a' x.1) y.1 z.1))
    fun c x y => Subtype.ext (map_smul (π.mul a a' x.1) c y.1)
  mul_mem hx hy := π.mul_mem hx hy
  d_mul y hx := Subtype.ext (π.d_mul y.1 hx)
  mul_act ψ x _ hφ hy := Subtype.ext (π.mul_act ψ x.1 hφ hy)

end Summand

end ChainFactorization.DerivedExtension
