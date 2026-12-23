/-
Composites and tensor products of oriented homomorphisms.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.VonNeumann.SpatialTensor.Oriented

/-!
# Oriented homomorphisms

Composites and tensor products of the homomorphisms and antihomomorphisms that nets and defects
assign to embeddings.

## Main results

* `ConformalNet.IsOrientedHom.comp`: composites.
* `ConformalNet.IsOrientedHom.exists_tensor`: the tensor product of two injective ones.
* `ConformalNet.IsOrientedHom.tensor_ext`: values on the two factors determine them.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {M N P M' N' : VonNeumannAlgCat.{0}} {p q r : Prop}

/-- The spatial tensor product of two algebras, as an algebra with its space. -/
def tensorAlg (M N : VonNeumannAlgCat.{0}) : VonNeumannAlgCat.{0} where
  space := HilbertTensor M.space N.space
  alg := spatialTensor M.alg N.alg

namespace IsOrientedHom

/-- A composite of oriented homomorphisms, oriented as the two factors agree. -/
theorem comp {g : N.Elements →ₗ[ℂ] P.Elements} {f : M.Elements →ₗ[ℂ] N.Elements}
    (hg : IsOrientedHom p g) (hf : IsOrientedHom q f) (hr : r ↔ (p ↔ q)) :
    IsOrientedHom r (g ∘ₗ f) where
  map_one := (congrArg g hf.map_one).trans hg.map_one
  map_star x := (congrArg g (hf.map_star x)).trans (hg.map_star _)
  map_mul h x y := by
    show g (f (x * y)) = g (f x) * g (f y)
    by_cases hp : p
    · rw [hf.map_mul ((hr.1 h).1 hp), hg.map_mul hp]
    · rw [hf.map_mul_rev fun hq => hp ((hr.1 h).2 hq), hg.map_mul_rev hp]
  map_mul_rev h x y := by
    show g (f (x * y)) = g (f y) * g (f x)
    by_cases hp : p
    · rw [hf.map_mul_rev fun hq => h (hr.2 (iff_of_true hp hq)), hg.map_mul hp]
    · rw [hf.map_mul (of_not_not fun hq => h (hr.2 (iff_of_false hp hq))), hg.map_mul_rev hp]
  normal := hg.normal.comp_map (φ := f) hf.normal

/-- A homomorphism, as a normal homomorphism of star algebras. -/
def toNormalStarAlgHom {f : M.Elements →ₗ[ℂ] N.Elements} (hf : IsOrientedHom p f) (hp : p) :
    NormalStarAlgHom M.alg N.alg :=
  ⟨{ toFun := f
     map_one' := hf.map_one
     map_mul' := hf.map_mul hp
     map_zero' := map_zero f
     map_add' := map_add f
     commutes' := fun c => by
       rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
       exact (_root_.map_smul f c 1).trans (congrArg (c • ·) hf.map_one)
     map_star' := hf.map_star }, hf.normal⟩

/-- **Injective oriented homomorphisms have a tensor product.** -/
theorem exists_tensor {φ : M.Elements →ₗ[ℂ] M'.Elements} {ψ : N.Elements →ₗ[ℂ] N'.Elements}
    (hφ : IsOrientedHom p φ) (hψ : IsOrientedHom p ψ) (hφi : Function.Injective φ)
    (hψi : Function.Injective ψ) :
    ∃ Φ : (tensorAlg M N).Elements →ₗ[ℂ] (tensorAlg M' N').Elements,
      IsOrientedHom p Φ ∧ Function.Injective Φ ∧
        (∀ x, Φ (leftFactor N.alg x) = leftFactor N'.alg (φ x)) ∧
          ∀ y, Φ (rightFactor M.alg y) = rightFactor M'.alg (ψ y) := by
  by_cases hp : p
  · refine (NormalStarAlgHom.exists_tensor (hφ.toNormalStarAlgHom hp)
      (hψ.toNormalStarAlgHom hp)).elim fun Φ hΦ => ?_
    exact ⟨NormalStarAlgHom.toLinear (M := tensorAlg M N) (N := tensorAlg M' N') Φ,
      ⟨_root_.map_one Φ.toStarAlgHom, fun x => StarHomClass.map_star Φ.toStarAlgHom x,
        fun _ x y => _root_.map_mul Φ.toStarAlgHom x y, fun h => absurd hp h, Φ.isNormal⟩,
      NormalStarAlgHom.injective_of_factors _ _ hφi hψi Φ hΦ.1 hΦ.2, hΦ.1, hΦ.2⟩
  · refine (exists_tensor_antihom φ ψ hφ.map_one hψ.map_one hφ.map_star hψ.map_star
      (hφ.map_mul_rev hp) (hψ.map_mul_rev hp) hφ.normal hψ.normal hφi hψi).elim fun Φ hΦ => ?_
    exact ⟨Φ, ⟨hΦ.1, hΦ.2.1, fun h => absurd h hp, fun _ => hΦ.2.2.1, hΦ.2.2.2.1⟩,
      hΦ.2.2.2.2⟩

/-- **Values on the two factors determine an oriented homomorphism of a tensor product.** -/
theorem tensor_ext {Φ Ψ : (tensorAlg M N).Elements →ₗ[ℂ] P.Elements}
    (hΦ : IsOrientedHom p Φ) (hΨ : IsOrientedHom p Ψ)
    (hl : ∀ x, Φ (leftFactor N.alg x) = Ψ (leftFactor N.alg x))
    (hr : ∀ y, Φ (rightFactor M.alg y) = Ψ (rightFactor M.alg y)) : Φ = Ψ := by
  by_cases hp : p
  · have h : hΦ.toNormalStarAlgHom hp = hΨ.toNormalStarAlgHom hp := spatialTensor_hom_ext hl hr
    exact LinearMap.ext fun z => congrArg (fun f => f z) h
  · exact spatialTensor_antihom_ext Φ Ψ hΦ.map_one hΦ.map_star (hΦ.map_mul_rev hp) hΦ.normal
      hΨ.map_one hΨ.map_star (hΨ.map_mul_rev hp) hΨ.normal hl hr

end IsOrientedHom

end ConformalNet
