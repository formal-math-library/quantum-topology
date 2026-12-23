import Canon.Other.Proofs.QuantumGroup.Cluster.UpperAlgebra
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Specialisations of the based quantum torus of a seed

A ring homomorphism that sends the parameter to `1`, and a multiplicative function on the
exponents, give a ring homomorphism on the based quantum torus of a seed to a commutative ring.

## Main statements

* `Canon.QuantumSeed.exists_laurentTorus_specialization`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {A : Type*} [CommRing A]

/-- Where the parameter becomes `1` the monomials of a seed may take any multiplicative values. -/
theorem exists_laurentTorus_specialization (S : QuantumSeed v F ex) (ψ : k →+* A)
    (hψ : ψ v = 1) (χ : (ι → ℤ) → A) (h0 : χ 0 = 1) (hadd : ∀ a b, χ (a + b) = χ a * χ b) :
    ∃ ρ : S.laurentTorus →+* A, (∀ c : k, ρ (algebraMap k S.laurentTorus c) = ψ c) ∧
      ∀ a, ∀ h : S.M a ∈ S.laurentTorus, ρ ⟨S.M a, h⟩ = χ a := by
  let : Algebra k A := ψ.toAlgebra
  have hpow : ∀ e : ℤ, ψ ((v ^ e : kˣ) : k) = 1 := fun e => by
    change ((Units.map ψ.toMonoidHom (v ^ e) : Aˣ) : A) = 1
    rw [map_zpow, show Units.map ψ.toMonoidHom v = 1 from Units.ext hψ, one_zpow, Units.val_one]
  let e : S.laurentTorus →ₗ[k] Submodule.span k (Set.range S.M) :=
    (S.laurentTorus.val.toLinearMap).codRestrict _ fun x => x.2
  let f : S.laurentTorus →ₗ[k] A :=
    (Finsupp.linearCombination k χ).comp (S.linearIndependent_M.repr.comp e)
  have hf : ∀ (a : ι → ℤ) (h : S.M a ∈ S.laurentTorus), f ⟨S.M a, h⟩ = χ a := fun a h => by
    change Finsupp.linearCombination k χ (S.linearIndependent_M.repr ⟨S.M a, h⟩) = χ a
    rw [S.linearIndependent_M.repr_eq_single a _ rfl, Finsupp.linearCombination_single, one_smul]
  have hone : f 1 = 1 := by
    rw [show (1 : S.laurentTorus) = ⟨S.M 0, S.M_zero ▸ S.laurentTorus.one_mem⟩ from
      Subtype.ext S.M_zero.symm, hf, h0]
  have hmul : ∀ x y : S.laurentTorus, f (x * y) = f x * f y := by
    have hspan : ∀ (x : F) (hx : x ∈ S.laurentTorus), ∀ (a : ι → ℤ) (ha : S.M a ∈ S.laurentTorus),
        f (⟨S.M a, ha⟩ * ⟨x, hx⟩) = χ a * f ⟨x, hx⟩ := by
      intro x hx a ha
      refine Submodule.span_induction (p := fun x hx =>
        f (⟨S.M a, ha⟩ * ⟨x, hx⟩) = χ a * f ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨b, rfl⟩
        have hab : S.M (a + b) ∈ S.laurentTorus := Submodule.subset_span ⟨_, rfl⟩
        have hb : S.M b ∈ S.laurentTorus := Submodule.subset_span ⟨_, rfl⟩
        change f (⟨S.M a, ha⟩ * ⟨S.M b, hb⟩) = χ a * f ⟨S.M b, hb⟩
        rw [show (⟨S.M a, ha⟩ * ⟨S.M b, hb⟩ : S.laurentTorus) =
          ((v ^ (a ⬝ᵥ (S.Λ *ᵥ b)) : kˣ) : k) • ⟨S.M (a + b), hab⟩ from Subtype.ext (S.M_mul a b),
          map_smul, hf (a + b), hf b, hadd, Algebra.smul_def]
        exact (congrArg (· * _) (hpow _)).trans (one_mul _)
      · change f (_ * (0 : S.laurentTorus)) = _ * f (0 : S.laurentTorus)
        rw [mul_zero, map_zero, mul_zero]
      · intro x y hx hy ihx ihy
        change f (_ * (⟨x, hx⟩ + ⟨y, hy⟩ : S.laurentTorus)) =
          _ * f (⟨x, hx⟩ + ⟨y, hy⟩ : S.laurentTorus)
        rw [mul_add, map_add, map_add, mul_add, ihx, ihy]
      · intro c x hx ih
        change f (_ * (c • ⟨x, hx⟩ : S.laurentTorus)) = _ * f (c • ⟨x, hx⟩ : S.laurentTorus)
        rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, ih]
    intro x y
    obtain ⟨x, hx⟩ := x
    refine Submodule.span_induction (p := fun x hx => f (⟨x, hx⟩ * y) = f ⟨x, hx⟩ * f y)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      exact (hspan y y.2 a _).trans (congrArg (· * f y) (hf a _).symm)
    · change f ((0 : S.laurentTorus) * y) = f (0 : S.laurentTorus) * _
      rw [zero_mul, map_zero, zero_mul]
    · intro x x' hx hx' ihx ihx'
      change f ((⟨x, hx⟩ + ⟨x', hx'⟩ : S.laurentTorus) * y) =
        f (⟨x, hx⟩ + ⟨x', hx'⟩ : S.laurentTorus) * _
      rw [add_mul, map_add, map_add, add_mul, ihx, ihx']
    · intro c x hx ih
      change f ((c • ⟨x, hx⟩ : S.laurentTorus) * y) = f (c • ⟨x, hx⟩ : S.laurentTorus) * _
      rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ih]
  refine ⟨(AlgHom.ofLinearMap f hone hmul).toRingHom, fun c => ?_, hf⟩
  exact (AlgHom.ofLinearMap f hone hmul).commutes c

end Canon.QuantumSeed
