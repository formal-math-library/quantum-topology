import Mathlib.RingTheory.Kaehler.Basic

/-!
# Differentials inside the first neighbourhood of the diagonal

An algebra whose kernel as a quotient of `B ⊗ B` is the square of the ideal of the diagonal
contains the differentials of `B` as the kernel of its map to `B`: the differential of `b` is
`1 ⊗ b - b ⊗ 1`.

## Main results

* `KaehlerDifferential.exists_kernelHom`.
-/

open scoped TensorProduct

namespace KaehlerDifferential

variable {R B T : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing T]

/-- **The differentials are the kernel of the first neighbourhood onto the diagonal**, a square
zero ideal. -/
theorem exists_kernelHom (π : B ⊗[R] B →+* T) (hsurj : Function.Surjective π)
    (hker : RingHom.ker π = ideal R B ^ 2) (δ : T →+* B)
    (hδ : ∀ x, δ (π x) = Algebra.TensorProduct.lmul' (S := B) R x) :
    ∃ θ : Ω[B⁄R] →+ T, Function.Injective θ ∧ (∀ ω, δ (θ ω) = 0) ∧
      (∀ x, δ x = 0 → ∃ ω, θ ω = x) ∧ (∀ x y, δ x = 0 → δ y = 0 → x * y = 0) ∧
      (∀ (b : B) (ω : Ω[B⁄R]), θ (b • ω) = π (b ⊗ₜ 1) * θ ω) ∧
      ∀ b, θ (D R B b) = π (1 ⊗ₜ b) - π (b ⊗ₜ 1) := by
  choose s hs using fromIdeal_surjective R B
  have hzero : ∀ x : ideal R B, fromIdeal R B x = 0 ↔ π x = 0 := fun x => by
    rw [← RingHom.mem_ker, hker]
    exact LinearMap.mem_ker.symm.trans (Ideal.mem_toCotangent_ker (I := ideal R B))
  have hwd : ∀ x y : ideal R B, fromIdeal R B x = fromIdeal R B y → π x = π y := fun x y h => by
    have h' := (hzero (x - y)).1 (by rw [map_sub, h, sub_self])
    rwa [Submodule.coe_sub, map_sub, sub_eq_zero] at h'
  let θ : Ω[B⁄R] →+ T :=
    { toFun := fun ω => π (s ω)
      map_zero' := (hwd (s 0) 0 (by rw [hs, map_zero])).trans (map_zero π)
      map_add' := fun ω η =>
        (hwd (s (ω + η)) (s ω + s η) (by rw [hs, map_add, hs, hs])).trans (map_add π _ _) }
  have hθ : ∀ x : ideal R B, θ (fromIdeal R B x) = π x := fun x => hwd _ x (hs _)
  have hdiag : ∀ x : T, δ x = 0 → ∃ y : ideal R B, π y = x := fun x hx => by
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨⟨y, (hδ y).symm.trans hx⟩, rfl⟩
  refine ⟨θ, (injective_iff_map_eq_zero θ).2 fun ω h => ?_, fun ω => ?_, fun x hx => ?_,
    fun x y hx hy => ?_, fun b ω => ?_, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := fromIdeal_surjective R B ω
    exact (hzero x).2 ((hθ x).symm.trans h)
  · exact (hδ _).trans (s ω).2
  · obtain ⟨y, rfl⟩ := hdiag x hx
    exact ⟨_, hθ y⟩
  · obtain ⟨x, rfl⟩ := hdiag x hx
    obtain ⟨y, rfl⟩ := hdiag y hy
    rw [← map_mul, ← RingHom.mem_ker, hker, pow_two]
    exact Ideal.mul_mem_mul x.2 y.2
  · obtain ⟨x, rfl⟩ := fromIdeal_surjective R B ω
    rw [← IsScalarTower.algebraMap_smul (B ⊗[R] B) b (fromIdeal R B x), ← map_smul, hθ, hθ]
    exact map_mul π _ _
  · rw [D_apply]
    exact (hθ _).trans (map_sub π _ _)

end KaehlerDifferential
