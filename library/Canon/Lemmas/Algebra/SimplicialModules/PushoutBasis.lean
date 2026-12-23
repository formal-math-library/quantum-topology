import Canon.Lemmas.Algebra.SimplicialModules.SmulHom
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.IsTensorProduct

/-!
# Base change of free modules along pushouts of rings

In a pushout square of rings, a free module over one middle ring, tensored with the other over
the corner, is the free module over the pushout on the same basis.

## Main results

* `SimplicialDifferential.bijective_of_isPushout_of_basis`.
* `SimplicialDifferential.smulHom_bijective_of_isPushout`.
-/

universe u

open CategoryTheory Opposite Simplicial TensorProduct

namespace SimplicialDifferential

section Rings

variable {A B R S N T ι : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra A B] [Algebra A R] [Algebra A S] [Algebra B S] [Algebra R S] [IsScalarTower A B S]
  [IsScalarTower A R S] [Algebra.IsPushout A B R S] [AddCommGroup N] [Module A N] [Module B N]
  [AddCommGroup T] [Module S T]

/-- A semilinear map that sends a basis to a basis extends bijectively to the tensor product. -/
theorem bijective_of_isPushout_of_basis (e : Module.Basis ι B N) (b : Module.Basis ι S T)
    (hAN : ∀ (a : A) (y : N), a • y = algebraMap A B a • y)
    (g : N →+ T) (hg : ∀ (β : B) y, g (β • y) = algebraMap B S β • g y)
    (he : ∀ i, g (e i) = b i) (Φ : N ⊗[A] R →+ T)
    (hΦ : ∀ y r, Φ (y ⊗ₜ[A] r) = algebraMap R S r • g y) : Function.Bijective Φ := by
  classical
  have : IsScalarTower A B N :=
    ⟨fun a β y => by rw [Algebra.smul_def, mul_smul, hAN a (β • y)]⟩
  let E₁ : N ⊗[A] R ≃ₗ[A] (ι →₀ B) ⊗[A] R :=
    TensorProduct.congr (e.repr.restrictScalars A) (LinearEquiv.refl A R)
  let E₂ : (ι →₀ B) ⊗[A] R ≃ₗ[A] ι →₀ B ⊗[A] R := TensorProduct.finsuppLeft A A B R ι
  let E₃ : (ι →₀ B ⊗[A] R) ≃+ (ι →₀ S) :=
    Finsupp.mapRange.addEquiv (Algebra.IsPushout.equiv A B R S).toAddEquiv
  let E : N ⊗[A] R ≃+ T :=
    (E₁.toAddEquiv.trans E₂.toAddEquiv).trans (E₃.trans b.repr.symm.toAddEquiv)
  suffices Φ = E.toAddMonoidHom by
    rw [this]
    exact E.bijective
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y r =>
    obtain ⟨f, rfl⟩ := e.repr.symm.surjective y
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | single i β =>
      rw [hΦ, Module.Basis.repr_symm_single, hg, he, smul_smul, mul_comm]
      simp [E, E₁, E₂, E₃, TensorProduct.finsuppLeft_apply_tmul,
        Algebra.IsPushout.equiv_tmul]

end Rings

variable {A B R S : SimplicialObject CommRingCat.{u}}
  {u : A ⋙ forget₂ CommRingCat RingCat ⟶ B ⋙ forget₂ CommRingCat RingCat}
  {v : A ⋙ forget₂ CommRingCat RingCat ⟶ R ⋙ forget₂ CommRingCat RingCat}
  {u' : R ⋙ forget₂ CommRingCat RingCat ⟶ S ⋙ forget₂ CommRingCat RingCat}
  {T : PresheafOfModules.{u} (B ⋙ forget₂ CommRingCat RingCat)}
  {T' : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)}

/-- Base change of modules with bases along a pushout of rings is bijective. -/
theorem smulHom_bijective_of_isPushout
    (g : (PresheafOfModules.restrictScalars u).obj T ⟶
      (PresheafOfModules.restrictScalars v).obj ((PresheafOfModules.restrictScalars u').obj T'))
    {n : SimplexCategoryᵒᵖ} {f : B.obj n ⟶ S.obj n}
    (hpush : IsPushout (CommRingCat.ofHom (u.app n).hom) (CommRingCat.ofHom (v.app n).hom) f
      (CommRingCat.ofHom (u'.app n).hom))
    {ι : Type u} (e : Module.Basis ι (B.obj n) (T.obj n))
    (b : Module.Basis ι (S.obj n) (T'.obj n)) (g₀ : T.obj n →+ T'.obj n)
    (hg₀ : ∀ y, g₀ y = g.app n y) (hg : ∀ (β : B.obj n) y, g₀ (β • y) = f.hom β • g₀ y)
    (he : ∀ i, g₀ (e i) = b i) : Function.Bijective ((smulHom v g).app n) := by
  let algB : Algebra (A.obj n) (B.obj n) := (u.app n).hom.toAlgebra
  let algR : Algebra (A.obj n) (R.obj n) := (v.app n).hom.toAlgebra
  let algS : Algebra (B.obj n) (S.obj n) := f.hom.toAlgebra
  let algS' : Algebra (R.obj n) (S.obj n) := (u'.app n).hom.toAlgebra
  let algT : Algebra (A.obj n) (S.obj n) :=
    (f.hom.comp (CommRingCat.ofHom (u.app n).hom).hom).toAlgebra
  have : IsScalarTower (A.obj n) (B.obj n) (S.obj n) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (A.obj n) (R.obj n) (S.obj n) :=
    IsScalarTower.of_algebraMap_eq fun r => ConcreteCategory.congr_hom hpush.w r
  have : Algebra.IsPushout (A.obj n) (B.obj n) (R.obj n) (S.obj n) :=
    CommRingCat.isPushout_iff_isPushout.1 hpush
  let modN : Module (A.obj n) (T.obj n) := Module.compHom _ (algebraMap (A.obj n) (B.obj n))
  exact bijective_of_isPushout_of_basis (A := A.obj n) (R := R.obj n) (S := S.obj n)
    (N := T.obj n) (T := T'.obj n) e b (fun _ _ => rfl) g₀ hg he
    ((smulHom v g).app n).hom.toAddMonoidHom
    fun y r => by
      rw [hg₀]
      rfl

end SimplicialDifferential
