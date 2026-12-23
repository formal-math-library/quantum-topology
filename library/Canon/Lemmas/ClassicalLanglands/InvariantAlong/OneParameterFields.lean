import Canon.Lemmas.ClassicalLanglands.InvariantAlong.OneParameter
import Canon.Lemmas.LanglandsStatement.EquivariantModule

/-!
# Fields of one-parameter groups on invariant modules

For a module with the same base change along two maps, restricted to a one-parameter group: the
generator of a multiplicative group acts semisimply with integral eigenvalues, that of an additive
group is nilpotent on every vector.

## Main results

* `IsBaseChange.isMonodromic_of_oneParameter`: the multiplicative group.
* `IsBaseChange.exists_pow_smul_eq_zero_of_oneParameter`: the additive group.
-/

universe u v

namespace IsBaseChange

variable {k : Type v} [Field k] [CharZero k] {R B : Type*} [CommRing R] [CommRing B] [Algebra k R]
  [Algebra R B] {A : Type u} [Ring A] [Algebra k A] {M N : Type*} [AddCommGroup M] [Module R M]
  [Module A M] [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
  {ψ : M →ₗ[R] N} (hψ : IsBaseChange B ψ) (a : R →+* B) (φ : M →+ N)
  (hφ : ∀ r m, φ (r • m) = a r • φ m) (s : B →ₐ[R] R) (g : N →+ M) (hgφ : ∀ m, g (φ m) = m)
  (hg : ∀ (b : B) n, g (b • n) = s b • g n) (v : N →+ N) (δ : B → B)
  (hv : ∀ (b : B) n, v (b • n) = δ b • n + b • v n) (hvψ : ∀ m, v (ψ m) = 0) {E : A}
  (hvφ : ∀ m, v (φ m) = φ (E • m))
include hψ hφ hgφ hg hv hvψ hvφ

/-- Along a multiplicative group the generator acts semisimply with integral eigenvalues. -/
theorem isMonodromic_of_oneParameter
    (hk : ∀ (c : k) (m : M), algebraMap k A c • m = algebraMap k R c • m)
    (ha : ∀ c : k, a (algebraMap k R c) = algebraMap R B (algebraMap k R c))
    (ρ : B →ₗ[R] ℤ →₀ R) (hρ : ∀ b, (ρ b).sum (fun _ r => r) = s b)
    (hδ : ∀ b c, ρ (δ b) c = (c : R) * ρ b c) : Monodromic.IsMonodromic k E M := by
  let _ : Module k M := Module.compHom M (algebraMap k R)
  obtain ⟨θ, hθ, hlin, hE⟩ := hψ.exists_injective_of_oneParameter a φ hφ s g hgφ hg ρ (fun _ => 1)
    (by simpa using hρ) v δ hv hvψ (E • ·) hvφ (fun c => (c : R)) id hδ
  refine Monodromic.isMonodromic_of_laurent θ hθ (fun c m i => ?_) fun m i => ?_
  · rw [hk]
    exact hlin _ (ha c) m i
  · refine (hE m i).trans ?_
    change _ = algebraMap k R (i : k) • θ m i
    rw [map_intCast, id]

omit [CharZero k] [Algebra k A] in
variable (k) in
include k in
/-- Along an additive group the generator is nilpotent on every vector. -/
theorem exists_pow_smul_eq_zero_of_oneParameter (ρ : B →ₗ[R] ℕ →₀ R)
    (hρ : ∀ b, ρ b 0 = s b)
    (hδ : ∀ b c, ρ (δ b) c = (c + 1 : R) * ρ b (c + 1)) (m : M) : ∃ i : ℕ, E ^ i • m = 0 := by
  let _ : Module k M := Module.compHom M (algebraMap k R)
  obtain ⟨θ, hθ, -, hE⟩ := hψ.exists_injective_of_oneParameter a φ hφ s g hgφ hg ρ
    (fun c => if c = 0 then 1 else 0)
    (fun b => by simpa [mul_ite] using hρ b) v δ hv hvψ (E • ·) hvφ
    (fun c => (c + 1 : R)) (· + 1) hδ
  refine Monodromic.exists_pow_smul_eq_zero_of_polynomial (k := k) θ hθ (fun m i => ?_) m
  refine (hE m i).trans ?_
  change _ = algebraMap k R (i + 1 : k) • θ m (i + 1)
  rw [(algebraMap k R).map_add, map_natCast, map_one]

end IsBaseChange
