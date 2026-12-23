/-
Ribbon structures, integrals and bead sums restricted along an injective map of Hopf algebras.
-/
import Canon.Hennings.Bead
import Canon.Hopf.Integral
import Canon.Lemmas.Export.Invariant.LegSubalgebra
import Canon.Lemmas.Hopf.RibbonMap
import Mathlib.RingTheory.Flat.Basic

/-!
# Restricting a ribbon structure along an injective map of Hopf algebras

Let `f : A → B` be an injective homomorphism of algebras between Hopf algebras over a field that
commutes with the coproducts, the counits and the antipodes, `A` being finite-dimensional. A
two-tensor and an element of `A` are a universal R-matrix and a ribbon element of `A` if their
images are such for `B`. A right integral on `B` restricts to one on `A`, and the bead sum of a
code commutes with `f`.

## Main results

* `Hopf.IsRibbonElement.of_map`: ribbon structures are reflected.
* `Hopf.IsRightIntegralOn.comp_map`: right integrals restrict.
* `Hennings.bracket_map`: bead sums commute with `f`.
-/

open TensorProduct HopfAlgebra Coalgebra

variable {k A B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  (f : A →ₐ[k] B)

namespace Hopf

variable {R : A ⊗[k] A} {v : A}

/-- An injective homomorphism out of a finite-dimensional Hopf algebra that commutes with the
structure maps reflects ribbon structures. -/
theorem IsRibbonElement.of_map [Module.Finite k A] (hf : Function.Injective f)
    (hΔ : ∀ a : A, comul (R := k) (f a) = Algebra.TensorProduct.map f f (comul (R := k) a))
    (hε : ∀ a : A, counit (R := k) (f a) = counit (R := k) a)
    (hS : ∀ a : A, antipode k (f a) = f (antipode k a))
    (hv : IsRibbonElement k (Algebra.TensorProduct.map f f R) (f v)) :
    IsRibbonElement k R v := by
  have h₂ : Function.Injective (Algebra.TensorProduct.map f f) :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap f.toLinearMap hf hf
  have h₃ : Function.Injective
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) :=
    TensorProduct.map_injective_of_flat_flat (Algebra.TensorProduct.map f f).toLinearMap
      f.toLinearMap h₂ hf
  exact
  { isUnit := Export.HopfLegs.isUnit_of_map h₂ hv.isUnit
    mul_comul := fun x => h₂ <| by
      rw [map_mul, map_mul, ← comm_map, ← hΔ]; exact hv.mul_comul (f x)
    comul_fst := h₃ <| by
      rw [← comul_rTensor_map f hΔ, map_mul, ← leg13_map, ← leg23_map]; exact hv.comul_fst
    comul_snd := h₃ <| by
      rw [← assoc_symm_comul_lTensor_map f hΔ, map_mul, ← leg13_map, ← leg12_map]
      exact hv.comul_snd
    isUnit_ribbon := Export.HopfLegs.isUnit_of_map hf hv.isUnit_ribbon
    central := fun x => hf <| by rw [map_mul, map_mul]; exact hv.central (f x)
    sq := hf <| by rw [map_mul, map_mul, ← hS, ← drinfeldElement_map f hS]; exact hv.sq
    antipode_eq := hf <| by rw [← hS]; exact hv.antipode_eq
    counit_eq := by rw [← hε]; exact hv.counit_eq
    comul_mul := h₂ <| by
      rw [map_mul, map_mul, ← comm_map, ← hΔ, Algebra.TensorProduct.map_tmul]
      exact hv.comul_mul }

/-- A right integral restricts along an injective homomorphism that commutes with the
coproducts. -/
theorem IsRightIntegralOn.comp_map (hf : Function.Injective f)
    (hΔ : ∀ a : A, comul (R := k) (f a) = Algebra.TensorProduct.map f f (comul (R := k) a))
    {φ : B →ₗ[k] k} (hφ : IsRightIntegralOn k φ) :
    IsRightIntegralOn k (φ ∘ₗ f.toLinearMap) := by
  intro x
  refine hf ((?_ : _ = TensorProduct.lid k B (φ.rTensor B (comul (f x)))).trans ?_)
  · rw [hΔ]
    generalize comul (R := k) x = Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a b => simp
  · rw [hφ (f x), LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul, map_one]

end Hopf

namespace Hennings

variable (hS : ∀ a : A, antipode k (f a) = f (antipode k a))

include hS in
/-- Powers of the antipode commute with a homomorphism that commutes with the antipodes. -/
theorem antipodePow_map (G : Aˣ) (h : ℤ) (x : A) :
    antipodePow k (Units.map (f : A →* B) G) h (f x) = f (antipodePow k G h x) := by
  simp only [antipodePow, ← map_zpow, Units.coe_map, MonoidHom.coe_coe, map_mul]
  split <;> simp [hS]

include hS in
/-- The bead sum of a code commutes with a homomorphism that commutes with the antipodes. -/
theorem bracket_map {ι : Type*} [Fintype ι] {m n : ℕ} (φ : B →ₗ[k] k) (G : Aˣ) (s t : ι → A)
    (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) :
    bracket φ (Units.map (f : A →* B) G) (f ∘ s) (f ∘ t) pos W code =
      bracket (φ ∘ₗ f.toLinearMap) G s t pos W code := by
  refine Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  have hb : ∀ p, bead k (Units.map (f : A →* B) G) (f ∘ s) (f ∘ t) pos g p =
      f (bead k G s t pos g p) := fun p => by
    simp only [bead, Function.comp_apply]
    rw [← antipodePow_map f hS]
    congr 1
    split
    · rfl
    split <;> simp [hS]
  simp only [word, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_list_prod,
    List.map_map, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]
  congr 3
  exact List.map_congr_left fun p _ => hb p

end Hennings
