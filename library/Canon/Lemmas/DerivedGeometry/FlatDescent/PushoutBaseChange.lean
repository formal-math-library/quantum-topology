import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Base change along a pushout of rings

If a square of rings `R → S`, `R → A`, `S → B`, `A → B` is a pushout, the base change of an
`A`-module along `A → B` is its base change along `R → S`.

## Main results

* `LinearMap.IsSemilinearBaseChange.of_isPushout`.
-/

universe u

open CategoryTheory TensorProduct

namespace LinearMap

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {α : R →+* S} {ρ : R →+* A} {v : S →+* B} {β : A →+* B}
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] [Module R M]
  [Module S N]

/-- A base change along one side of a pushout square of rings is one along the opposite side. -/
theorem IsSemilinearBaseChange.of_isPushout (hM : ∀ (r : R) (m : M), r • m = ρ r • m)
    (hN : ∀ (s : S) (x : N), s • x = v s • x)
    (h : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom ρ) (CommRingCat.ofHom v)
      (CommRingCat.ofHom β))
    {g : M →ₛₗ[β] N} (hg : g.IsSemilinearBaseChange) (g' : M →ₛₗ[α] N)
    (hg' : ∀ m, g' m = g m) : g'.IsSemilinearBaseChange := by
  let := α.toAlgebra
  let := ρ.toAlgebra
  let := v.toAlgebra
  let := β.toAlgebra
  let := (β.comp ρ).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun r =>
    (ConcreteCategory.congr_hom h.w r).symm
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun r m => (hM r m).symm
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.1 h
  rw [isSemilinearBaseChange_iff] at hg ⊢
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    (hg.comp (Algebra.IsPushout.cancelBaseChange R S A B M).symm.bijective)
  simp only [Function.comp_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
    rw [Algebra.IsPushout.cancelBaseChange_symm_tmul]
    show v s • g m = s • g' m
    rw [hg', hN]
  | add x y hx hy => simp only [map_add, hx, hy]

end LinearMap
