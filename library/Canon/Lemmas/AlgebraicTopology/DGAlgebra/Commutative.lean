/-
Commutative differential graded algebras as commutative monoids in cochain complexes.
-/
import Canon.Lemmas.AlgebraicTopology.DGAlgebra.CochainMonoid
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.Complexes
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Commutative differential graded algebras

A dg algebra is graded commutative exactly when its monoid in cochain complexes is commutative for
the symmetry with the sign rule of Koszul.  So the commutative dg algebras are equivalent to the
commutative monoids in cochain complexes.

## Main results

* `DGAlgCat.CochainMonoid.isGradedCommutative_iff`: graded commutativity of the monoid.
* `CommDGAlgCat.exists_equivalence_commMon`: the equivalence of categories.
-/

open CategoryTheory Limits MonoidalCategory ComplementaryLemmas.TensorComplexes
open scoped TensorProduct

universe u

noncomputable section

namespace DGAlgCat.CochainMonoid

variable {R : Type u} [CommRing R] {X : CochainComplex (ModuleCat.{u} R) ℤ}

/-- The symmetric monoidal structure with the sign rule of Koszul. -/
local instance : SymmetricCategory (CochainComplex (ModuleCat.{u} R) ℤ) := complexSymmetric

/-- The products after the symmetry. -/
theorem degreeMul_braiding (μ : X ⊗ X ⟶ X) {p q n : ℤ} (h : p + q = n) (x : X.X p) (y : X.X q) :
    degreeMul ((β_ X X).hom ≫ μ) h x y =
      ((p * q).negOnePow : ℤ) • degreeMul μ ((add_comm q p).trans h) y x := by
  have e := congr((μ.f n).hom (ModuleCat.Hom.hom $(ι_braidingX_hom X X p q n h) (x ⊗ₜ y)))
  refine e.trans ?_
  rw [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul]
  rfl

/-- The product of two elements in the opposite order, as a product of cochains. -/
theorem incl_degreeMul_braiding (A : DGAlgCat.{u} R) {p q n : ℤ} (h : p + q = n)
    (x : (cochains A).X p) (y : (cochains A).X q) :
    incl A n (degreeMul ((β_ (cochains A) (cochains A)).hom ≫ mulCochains A) h x y) =
      ((p * q).negOnePow : ℤ) • (incl A q y * incl A p x) := by
  rw [degreeMul_braiding, map_zsmul, incl_mulCochains]

/-- **Graded commutativity**: a dg algebra is graded commutative exactly when its monoid in cochain
complexes is commutative. -/
theorem isGradedCommutative_iff (A : DGAlgCat.{u} R) :
    A.IsGradedCommutative ↔ IsCommMonObj ((toMon R).obj A).X := by
  constructor
  · intro h
    refine ⟨hom_ext_degreeMul fun {p q n} hn x y => incl_injective A n ?_⟩
    refine (incl_degreeMul_braiding A hn x y).trans (Eq.trans ?_ (incl_mulCochains A hn x y).symm)
    rw [h (incl_mem A p x) (incl_mem A q y), neg_mul_neg]
  · intro h m n x y hx hy
    obtain ⟨p, rfl⟩ : ∃ p, m = -p := ⟨-m, (neg_neg m).symm⟩
    obtain ⟨q, rfl⟩ : ∃ q, n = -q := ⟨-n, (neg_neg n).symm⟩
    have e := congrArg (fun μ => incl A (p + q) (degreeMul (X := cochains A) μ rfl
      (⟨x, hx⟩ : A.deg (-p)) (⟨y, hy⟩ : A.deg (-q)))) h.mul_comm
    rw [neg_mul_neg]
    exact (incl_mulCochains A rfl _ _).symm.trans (e.symm.trans (incl_degreeMul_braiding A rfl _ _))

/-- The commutative monoid in cochain complexes of a commutative dg algebra. -/
def toCommMon (R : Type u) [CommRing R] :
    CommDGAlgCat.{u} R ⥤ CommMon (CochainComplex (ModuleCat.{u} R) ℤ) where
  obj A := @CommMon.mk _ _ _ _ ((toMon R).obj A.obj).X _ ((isGradedCommutative_iff A.obj).1 A.2)
  map f := CommMon.homMk ((toMon R).map f.hom)

instance : (toCommMon R).Faithful where
  map_injective h := ObjectProperty.hom_ext _ ((toMon R).map_injective congr(($h).hom))

instance : (toCommMon R).Full where
  map_surjective f := by
    obtain ⟨g, hg⟩ := (toMon R).map_surjective f.hom
    exact ⟨ObjectProperty.homMk g, InducedCategory.hom_ext hg⟩

instance : (toCommMon R).EssSurj where
  mem_essImage M := by
    let e : (toMon R).obj ((toMon R).objPreimage M.toMon) ≅ M.toMon := (toMon R).objObjPreimageIso _
    have h : IsCommMonObj ((toMon R).obj ((toMon R).objPreimage M.toMon)).X := ⟨by
      rw [← cancel_mono e.hom.hom, Category.assoc, e.hom.isMonHom_hom.mul_hom,
        ← BraidedCategory.braiding_naturality_assoc]
      exact congrArg _ M.comm.mul_comm⟩
    exact ⟨⟨_, (isGradedCommutative_iff _).2 h⟩,
      ⟨(CommMon.fullyFaithfulForget₂Mon _).preimageIso e⟩⟩

instance : (toCommMon R).IsEquivalence where

end DGAlgCat.CochainMonoid

open DGAlgCat.CochainMonoid in
attribute [local instance] complexSymmetric in
/-- **Commutative dg algebras are the commutative monoids** in cochain complexes of modules, for the
symmetry with the sign rule of Koszul: there is an equivalence of categories under which the
cochains of degree `n` are the elements of degree `-n`, with the same differential and the same
products. -/
theorem CommDGAlgCat.exists_equivalence_commMon (R : Type u) [CommRing R] :
    ∃ (e : CommDGAlgCat.{u} R ≌ CommMon (CochainComplex (ModuleCat.{u} R) ℤ))
      (i : ∀ (A : CommDGAlgCat.{u} R) (n : ℤ), (e.functor.obj A).X.X n →ₗ[R] A.obj.carrier),
      ∀ A : CommDGAlgCat.{u} R,
        (∀ n, Function.Injective (i A n) ∧ LinearMap.range (i A n) = A.obj.deg (-n)) ∧
        (∀ n x, i A (n + 1) ((e.functor.obj A).X.d n (n + 1) x) = A.obj.d (i A n x)) ∧
        ∀ p q x y, i A (p + q) ((e.functor.obj A).mon.mul.f (p + q)
          (HomologicalComplex.ιTensorObj (e.functor.obj A).X (e.functor.obj A).X p q (p + q) rfl
            (x ⊗ₜ[R] y))) = i A p x * i A q y :=
  ⟨(toCommMon R).asEquivalence, fun A => incl A.obj, fun A =>
    ⟨fun n => ⟨incl_injective A.obj n, Submodule.range_subtype _⟩, incl_d A.obj,
      fun _ _ => incl_mulCochains A.obj rfl⟩⟩
