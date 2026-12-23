/-
Derivations of jet algebras.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Derivations of jet algebras

A derivation `D` of `H` times `tˢ` is a derivation of the algebra of jets of order `m`: it takes
the coefficient of `tⁿ` at `h` to that of `tⁿ⁻ˢ` at `D h`. For a Hopf algebra the point derivations
give such derivations of `H` by translating on the left, which differentiate the matrix of a
comodule by multiplying it on the left.

## Main results

* `HopfAlgebra.exists_rightInvariantDerivation`: the derivation `f ↦ (ξ ⊗ id) (Δ f)`.
* `AlgebraicGeometry.JetAlgebra.exists_derivation`: the derivation of the jets.
-/

universe u

noncomputable section

open scoped TensorProduct
open Coalgebra

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A point derivation translated on the left is a derivation of the functions. -/
theorem exists_rightInvariantDerivation (ξ : PointDerivation k H) :
    ∃ D : Derivation k H H, ∀ f,
      D f = TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H (comul f)) := by
  let Z : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (PointDerivation.toForm k H ξ).rTensor H
  let V : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor H
  have hV : ∀ f : H, V (comul f) = f := fun f => by simp [V, rTensor_counit_comul]
  have hmul : ∀ u w, Z (u * w) = V u * Z w + V w * Z u := fun u w => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]; ring
      | tmul c d =>
        simp only [Z, V, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          PointDerivation.toForm_mul, TensorProduct.lid_tmul, Algebra.smul_def, map_add, map_mul]
        ring
  refine ⟨Derivation.mk' (Z ∘ₗ comul) fun a b => ?_, fun f => rfl⟩
  change Z (comul (a * b)) = a * Z (comul b) + b * Z (comul a)
  rw [Bialgebra.comul_mul, hmul, hV, hV]

end HopfAlgebra

namespace AlgebraicGeometry.JetAlgebra

open PowerSeries

variable {k H : Type u} [CommRing k] [CommRing H] [Algebra k H] {m : ℕ}

/-- **A derivation of the functions times `tˢ` is a derivation of the jets.** -/
theorem exists_derivation (D : Derivation k H H) (s : ℕ) :
    ∃ δ : Derivation k (JetAlgebra k H m) (JetAlgebra k H m), ∀ (a : H), ∀ n < m,
      δ (coordinate a n) = if s ≤ n then coordinate (D a) (n - s) else 0 := by
  let J := JetAlgebra k H m
  let A : H → PowerSeries J := fun a => PowerSeries.mk fun n => coordinate a n
  let B : H → PowerSeries J := fun a => PowerSeries.X ^ s * A (D a)
  let Ψ : H → PowerSeries (TrivSqZeroExt J J) := fun a => PowerSeries.mk fun n =>
    TrivSqZeroExt.inl (coeff n (A a)) + TrivSqZeroExt.inr (coeff n (B a))
  have hfst : ∀ a n, (coeff n (Ψ a)).fst = coeff n (A a) := fun a n => by simp [Ψ]
  have hsnd : ∀ a n, (coeff n (Ψ a)).snd = coeff n (B a) := fun a n => by simp [Ψ]
  have hA : ∀ a b, ∀ n < m, coeff n (A (a * b)) = coeff n (A a * A b) := fun a b n hn => by
    simp [A, coeff_mul, coordinate_mul a b hn]
  have hX : ∀ (S T : PowerSeries J) n, n < m → (∀ i < m, coeff i S = coeff i T) →
      coeff n (PowerSeries.X ^ s * S) = coeff n (PowerSeries.X ^ s * T) := fun S T n hn h => by
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs
    · exact h _ (by omega)
    · rfl
  have h0 : ∀ i, coordinate (k := k) (m := m) (0 : H) i = 0 := fun i => by
    simpa using coordinate_smul (k := k) (m := m) (0 : k) (0 : H) i
  obtain ⟨φ, hφ⟩ := exists_of_truncated (k := k) (H := H) (m := m) Ψ
    (fun a b n _ => TrivSqZeroExt.ext (by simp [hfst, A, coordinate_add])
      (by simp [hsnd, B, A, coordinate_add, coeff_X_pow_mul']; split_ifs <;> simp))
    (fun c a n _ => TrivSqZeroExt.ext (by simp [hfst, A, coordinate_smul])
      (by simp [hsnd, B, A, coordinate_smul, coeff_X_pow_mul']))
    (fun n hn => TrivSqZeroExt.ext
      (by simp [hfst, A, coordinate_one hn, coeff_one]; split <;> simp)
      (by
        rw [hsnd, coeff_one]
        simp [B, A, coeff_X_pow_mul', h0]
        split <;> simp))
    (fun a b n hn => TrivSqZeroExt.ext
      (by rw [hfst, hA a b n hn, coeff_mul, coeff_mul, TrivSqZeroExt.fst_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [TrivSqZeroExt.fst_mul, hfst, hfst])
      (by
        have hD : ∀ i < m, coeff i (A (D (a * b))) = coeff i (A a * A (D b) + A b * A (D a)) :=
          fun i hi => by
            rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, ← hA _ _ i hi, ← hA _ _ i hi]
            simp [A, coordinate_add]
        rw [hsnd, hX _ _ n hn hD,
          show PowerSeries.X ^ s * (A a * A (D b) + A b * A (D a)) = A a * B b + B a * A b by
            simp only [B]; ring,
          map_add, coeff_mul, coeff_mul, coeff_mul, TrivSqZeroExt.snd_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by
          simp [TrivSqZeroExt.snd_mul, hfst, hsnd]))
  have hid : (TrivSqZeroExt.fstHom k J J).comp φ = AlgHom.id k J :=
    algHom_ext fun a n hn => by
      change (φ (coordinate a n)).fst = _
      simp [hφ a n hn, hfst, A]
      rfl
  have hf : ∀ x, (φ x).fst = x := fun x => DFunLike.congr_fun hid x
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom J J).restrictScalars k ∘ₗ φ.toLinearMap)
    fun x y => by simp [hf, mul_comm], fun a n hn => ?_⟩
  change (φ (coordinate a n)).snd = _
  rw [hφ a n hn, hsnd]
  simp [B, A, coeff_X_pow_mul']

end AlgebraicGeometry.JetAlgebra

end
