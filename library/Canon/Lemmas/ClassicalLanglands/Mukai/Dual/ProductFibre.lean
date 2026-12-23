import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The fibre of a product of affine schemes at a rational point

For algebras `C`, `R₀` over a ring `k` and a point `ψ : C → k`, the fibre of the product over
that point is `R₀`; so the local ring of the fibre at a point is that of `R₀`.

## Main results

* `Algebra.TensorProduct.ker_toFibre`.
* `IsLocalization.AtPrime.nonempty_quotient_map_ker_ringEquiv`.
-/

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {k C R : Type*} [CommRing k] [CommRing C] [Algebra k C] [CommRing R] [Algebra k R]

/-- The map to the fibre over a rational point. -/
def toFibre (ψ : C →ₐ[k] k) : C ⊗[k] R →ₐ[k] R :=
  lift ((Algebra.ofId k R).comp ψ) (AlgHom.id k R) fun _ _ => Commute.all _ _

@[simp]
theorem toFibre_tmul (ψ : C →ₐ[k] k) (c : C) (r : R) : toFibre ψ (c ⊗ₜ r) = ψ c • r := by
  simp [toFibre, Algebra.smul_def]

theorem toFibre_surjective (ψ : C →ₐ[k] k) : Function.Surjective (toFibre (R := R) ψ) :=
  fun r => ⟨1 ⊗ₜ r, by simp⟩

/-- The fibre over a rational point is cut out by the ideal of that point. -/
theorem ker_toFibre (ψ : C →ₐ[k] k) :
    RingHom.ker (toFibre (R := R) ψ) =
      (RingHom.ker ψ).map (includeLeftRingHom : C →+* C ⊗[k] R) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
  · suffices ∀ y : C ⊗[k] R, y - (1 : C) ⊗ₜ[k] toFibre ψ y ∈
        (RingHom.ker ψ).map (includeLeftRingHom : C →+* C ⊗[k] R) by
      simpa [RingHom.mem_ker.1 hx] using this x
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c r =>
      have h : c ⊗ₜ[k] r - (1 : C) ⊗ₜ[k] toFibre ψ (c ⊗ₜ r) =
          (c - algebraMap k C (ψ c)) ⊗ₜ[k] (1 : R) * ((1 : C) ⊗ₜ[k] r) := by
        rw [toFibre_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul, Algebra.smul_def, mul_one]
      rw [h]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem includeLeftRingHom
        (show c - algebraMap k C (ψ c) ∈ RingHom.ker ψ by simp [RingHom.mem_ker]))
    | add y z hy hz =>
      simpa [map_add, TensorProduct.tmul_add, add_sub_add_comm] using add_mem hy hz
  · simp [RingHom.mem_ker.1 hc]

end Algebra.TensorProduct

/-- The local ring of a closed subscheme is the quotient of the local ring. -/
theorem IsLocalization.AtPrime.nonempty_quotient_map_ker_ringEquiv {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (hf : Function.Surjective f) (q : Ideal S) [q.IsPrime] :
    Nonempty ((Localization.AtPrime (q.comap f) ⧸
        (RingHom.ker f).map (algebraMap R (Localization.AtPrime (q.comap f)))) ≃+*
      Localization.AtPrime q) := by
  have hmap : Submonoid.map f (q.comap f).primeCompl = q.primeCompl :=
    Submonoid.map_comap_eq_of_surjective hf q.primeCompl
  have : IsLocalization ((q.comap f).primeCompl.map f) (Localization.AtPrime q) :=
    hmap.symm ▸ inferInstance
  have hker := IsLocalization.ker_map (S := Localization.AtPrime (q.comap f))
    (Localization.AtPrime q) f hmap
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective
    (IsLocalization.map_surjective_of_surjective _ _ _ hf))⟩
