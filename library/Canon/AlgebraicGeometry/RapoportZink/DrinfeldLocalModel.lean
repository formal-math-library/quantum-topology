import Canon.AlgebraicGeometry.RapoportZink.ReducedNorm
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Grassmannian

/-!
# The Drinfeld local model

The functor of points of the local model for the unit group of the central division algebra of
invariant `1/n` over a `p`-adic field.
-/

open ComplementaryLemmas CategoryTheory TensorProduct

universe u

namespace RapoportZink

/-- An `R`-valued point of the *Drinfeld local model* `M_Dr`, for an `O_F`-algebra `R`: an
`O_D ⊗ R`-linear quotient `M` of `O_D ⊗ R`, projective of rank `n` over `R`, on which the elements
of `O_D` act with determinant equal to their reduced norm, as polynomial functions on `O_D`. The
point is recorded by the kernel of `O_D ⊗ R → M`, a submodule stable under left multiplication.

In the source `D` is the central division algebra of invariant `1/n`, `n ≥ 2`, over a finite
extension `F` of `ℚ_p`. The determinant condition is condition 2 of Definition 21.6.8 there, of
which the Drinfeld local model is a case; the description on p. 214 does not repeat it. It follows
from the other conditions for `n = 2`, but not for `n = 3`. Here `O_F` is any domain and `O_D` any
algebra over it; there are no points unless `D` becomes a matrix algebra `M_n` over the algebraic
closure of `F` and the reduced norm takes values in `O_F` on `O_D`.

See more: scholze-weinstein-berkeley p.214
See more: scholze-weinstein-berkeley p.211 -/
@[ext]
structure DrinfeldLocalModelPoint (OF OD : Type*) [CommRing OF] [IsDomain OF] [Ring OD]
    [Algebra OF OD] (n : ℕ) (R : Type u) [CommRing R] [Algebra OF R] where
  toGrassmannian : Module.Grassmannian R (R ⊗[OF] OD) n
  mul_mem : ∀ c x, x ∈ toGrassmannian.toSubmodule → c * x ∈ toGrassmannian.toSubmodule
  det_eq : ∀ (m : ℕ) (b : Fin m → OD), ∃ P : MvPolynomial (Fin m) OF, IsReducedNormForm OF n b P ∧
    HasDeterminantForm n (fun i => toGrassmannian.toSubmodule.mapQ toGrassmannian.toSubmodule
      (LinearMap.mulLeft R (1 ⊗ₜ b i)) fun x hx => mul_mem (1 ⊗ₜ b i) x hx)
      (P.map (algebraMap OF R))

/-- The quotient map of the base change of a point commutes with left multiplication by `O_D`. -/
theorem _root_.ComplementaryLemmas.baseChangeMkQ_one_tmul_mul {OF OD : Type*} [CommRing OF] [Ring OD]
    [Algebra OF OD] {R S : Type u} [CommRing R] [Algebra OF R] [CommRing S] [Algebra OF S]
    [Algebra R S] [IsScalarTower OF R S] {N : Submodule R (R ⊗[OF] OD)} (d : OD)
    (hN : N ≤ N.comap (LinearMap.mulLeft R (1 ⊗ₜ d))) (x : S ⊗[OF] OD) :
    Module.Grassmannian.baseChangeMkQ S N ((1 ⊗ₜ d) * x) =
      (N.mapQ N (LinearMap.mulLeft R (1 ⊗ₜ d)) hN).baseChange S
        (Module.Grassmannian.baseChangeMkQ S N x) := by
  have e : Module.Grassmannian.baseChangeMkQ S N ∘ₗ
      LinearMap.mulLeft S (1 ⊗ₜ[OF] d : S ⊗[OF] OD) =
        (N.mapQ N (LinearMap.mulLeft R (1 ⊗ₜ d)) hN).baseChange S ∘ₗ
          Module.Grassmannian.baseChangeMkQ S N := by
    ext d'
    simp only [Module.Grassmannian.baseChangeMkQ, AlgebraTensorModule.curry_apply,
      LinearMap.restrictScalars_comp, curry_apply, LinearMap.coe_comp,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
      Submodule.mkQ_apply]
    show _ = (1 : S) ⊗ₜ[R] (Submodule.Quotient.mk ((1 ⊗ₜ[OF] d) * (1 ⊗ₜ[OF] d')) :
      R ⊗[OF] OD ⧸ N)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact LinearMap.congr_fun e x

/-- The base change of a point of the Drinfeld local model along `f : R → S`: the quotient
`S ⊗ M` of `O_D ⊗ S`. -/
noncomputable def DrinfeldLocalModelPoint.map {OF OD : Type*} [CommRing OF] [IsDomain OF]
    [Ring OD] [Algebra OF OD] {n : ℕ} {R S : Type u} [CommRing R] [Algebra OF R] [CommRing S]
    [Algebra OF S] (f : R →ₐ[OF] S) (P : DrinfeldLocalModelPoint OF OD n R) :
    DrinfeldLocalModelPoint OF OD n S where
  toGrassmannian := Module.Grassmannian.map f P.toGrassmannian
  mul_mem c x hx := by
    let : Algebra R S := f.toAlgebra
    have : IsScalarTower OF R S := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    let κ := Module.Grassmannian.baseChangeMkQ S P.toGrassmannian.toSubmodule
    change κ (c * x) = 0
    induction c using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero]
    | tmul s d =>
      rw [show (s ⊗ₜ[OF] d : S ⊗[OF] OD) * x = s • ((1 ⊗ₜ d) * x) by
        rw [Algebra.smul_def, ← mul_assoc, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self,
          RingHom.id_apply], map_smul, baseChangeMkQ_one_tmul_mul d
            fun y hy => P.mul_mem (1 ⊗ₜ d) y hy, show κ x = 0 from hx, map_zero, smul_zero]
    | add c c' hc hc' => rw [add_mul, map_add, hc, hc', add_zero]
  det_eq m b := by
    let : Algebra R S := f.toAlgebra
    have : IsScalarTower OF R S := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    obtain ⟨Q, hQ, h⟩ := P.det_eq m b
    refine ⟨Q, hQ, ?_⟩
    replace h := h.baseChange S
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
    refine h.of_equiv (Module.Grassmannian.baseChangeMkQEquiv P.toGrassmannian.toSubmodule)
      fun i x => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact baseChangeMkQ_one_tmul_mul (b i) (fun y hy => P.mul_mem (1 ⊗ₜ b i) y hy) x

/-- The functor of points of the *Drinfeld local model*: it sends an `O_F`-algebra `R` to the set of
`O_D ⊗ R`-linear quotients of `O_D ⊗ R`, projective of rank `n` over `R`, on which `O_D` acts with
determinant the reduced norm (`DrinfeldLocalModelPoint`), and a homomorphism to base change. The
source's `M_Dr` is the scheme that represents this functor; that it exists is not part of the
definition.

See more: scholze-weinstein-berkeley p.214
See more: scholze-weinstein-berkeley p.211 -/
noncomputable def drinfeldLocalModelFunctor (OF OD : Type u) [CommRing OF] [IsDomain OF] [Ring OD]
    [Algebra OF OD] (n : ℕ) : CommAlgCat.{u} OF ⥤ Type u where
  obj R := DrinfeldLocalModelPoint OF OD n R
  map f := ↾fun P => P.map f.hom
  map_id R := ConcreteCategory.hom_ext _ _ fun P =>
    DrinfeldLocalModelPoint.ext (Module.Grassmannian.map_id _ R P.toGrassmannian)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun P =>
    DrinfeldLocalModelPoint.ext (Module.Grassmannian.map_comp _ f.hom g.hom P.toGrassmannian)

end RapoportZink
