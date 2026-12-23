import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentComplex
import Mathlib.RingTheory.IsTensorProduct

/-!
# Effectivity of descent data, as a base change

Let `X` be a descent datum along a flat `R`-algebra `S` whose degree zero term is an `S`-module,
the codegeneracy turning `s ⊗ x` into `s • x`.  A module that maps bijectively onto the kernel of
the first differential then has the degree zero term as its base change to `S`.

## Main results

* `AlgebraicTopology.AlternatingCofaceMapComplex.IsDescentDatum.isBaseChange`.
-/

universe w v

open CategoryTheory Simplicial TensorProduct

namespace AlgebraicTopology.AlternatingCofaceMapComplex

variable {R : Type v} [CommRing R] {X : CosimplicialObject (ModuleCat.{w} R)}
  {S : Type*} [CommRing S] [Algebra R S]
  {e : ∀ n : ℕ, S ⊗[R] (X.obj ⦋n⦌) ≃ₗ[R] (X.obj ⦋n + 1⦌)}

/-- Effectivity: the degree zero term is the base change of any module that maps bijectively
onto the kernel of the first differential. -/
theorem IsDescentDatum.isBaseChange [Module.Flat R S] (he : IsDescentDatum e)
    [Module S (X.obj ⦋0⦌)] [IsScalarTower R S (X.obj ⦋0⦌)]
    (hσ : ∀ (s : S) (x : X.obj ⦋0⦌), (X.σ 0).hom (e 0 (s ⊗ₜ x)) = s • x)
    {N : Type*} [AddCommGroup N] [Module R N] {f : N →ₗ[R] (X.obj ⦋0⦌)}
    (hf : Function.Injective f) (hex : Function.Exact f (objD X 0).hom) :
    IsBaseChange S f := by
  let f' : N →ₗ[R] LinearMap.ker (objD X 0).hom :=
    f.codRestrict _ fun x => hex.apply_apply_eq_zero x
  have hf' : Function.Bijective f' := by
    refine ⟨fun a b h => hf (congrArg Subtype.val h :), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hex y.1).1 y.2
    exact ⟨x, Subtype.ext hx⟩
  let E : N ≃ₗ[R] LinearMap.ker (objD X 0).hom := LinearEquiv.ofBijective f' hf'
  let F : S ⊗[R] N → X.obj ⦋0⦌ := fun y =>
    (X.σ 0).hom (e 0 ((LinearMap.ker (objD X 0).hom).subtype.lTensor S (f'.lTensor S y)))
  have hF : Function.Bijective F :=
    he.bijective_lTensor_ker.comp (E.lTensor S).bijective
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective
    (LinearMap.liftBaseChange S f) ?_) fun n =>
    (LinearMap.liftBaseChange_tmul _ _ _ n).trans (one_smul S (f n))
  have h : ⇑(LinearMap.liftBaseChange S f) = F := by
    refine funext fun y => ?_
    induction y using TensorProduct.induction_on with
    | zero => simp only [F, map_zero]
    | tmul s n =>
      rw [LinearMap.liftBaseChange_tmul]
      exact (hσ s (f n)).symm
    | add a b ha hb => simp only [map_add, ha, hb, F]
  rwa [h]

end AlgebraicTopology.AlternatingCofaceMapComplex
