import Canon.Lemmas.ComplementaryLemmas.Almost.Isomorphism

/-!
# Properties of modules that do not change along almost isomorphisms

Let `I` be an ideal of `A` with `I² = I`, and let two `A`-modules be related by a linear map whose
kernel and cokernel are killed by `I`. If one of them is almost flat or almost projective, so is the
other one. If every element of `I` is a product of two elements of `I`, the same holds for almost
finitely presented modules.
-/

open TensorProduct

universe u v

namespace ComplementaryLemmas.Almost

variable {A : Type u} [CommRing A] {I : Ideal A} {M N : Type v} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- If multiplication by every element of `I` on `N` factors through `M`, and `M` is almost flat,
then `N` is almost flat. -/
theorem almostFlat_of_factor (hI : IsIdempotentElem I)
    (H : ∀ ε ∈ I, ∃ (g : N →ₗ[A] M) (f : M →ₗ[A] N), f ∘ₗ g = ε • LinearMap.id)
    (hM : Module.AlmostFlat I M) : Module.AlmostFlat I N := by
  intro X Y _ _ _ _ φ hφ t ht ε hε
  rw [← hI.eq] at hε
  induction hε using Submodule.mul_induction_on' with
  | mem_mul_mem δ hδ ε hε =>
    obtain ⟨g, f, h⟩ := H ε hε
    have h1 : φ.lTensor M (g.rTensor X t) = 0 := by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
        LinearMap.comp_apply, ht, map_zero]
    have h2 : f.rTensor X (g.rTensor X t) = ε • t := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_smul,
        LinearMap.rTensor_id]
      rfl
    rw [mul_smul, ← h2, ← map_smul, hM φ hφ _ h1 δ hδ, map_zero]
  | add x hx y hy hx' hy' => rw [add_smul, hx', hy', add_zero]

/-- If multiplication by every element of `I` on `N` factors through `M`, and `M` is almost
projective, then `N` is almost projective. -/
theorem almostProjective_of_factor (hI : IsIdempotentElem I)
    (H : ∀ ε ∈ I, ∃ (g : N →ₗ[A] M) (f : M →ₗ[A] N), f ∘ₗ g = ε • LinearMap.id)
    (hM : Module.AlmostProjective I M) : Module.AlmostProjective I N := by
  intro ε hε
  rw [← hI.eq] at hε
  induction hε using Submodule.mul_induction_on' with
  | mem_mul_mem δ hδ ε hε =>
    obtain ⟨g, f, h⟩ := H ε hε
    obtain ⟨s, hs⟩ := hM δ hδ
    refine ⟨Finsupp.lmapDomain A A f ∘ₗ s ∘ₗ g, ?_⟩
    have h1 : Finsupp.linearCombination A id ∘ₗ Finsupp.lmapDomain A A f =
        f ∘ₗ Finsupp.linearCombination A id := by
      ext x
      simp
    rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, ← LinearMap.comp_assoc g, hs,
      LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, h, smul_smul]
  | add x hx y hy hx' hy' =>
    obtain ⟨s, hs⟩ := hx'
    obtain ⟨s', hs'⟩ := hy'
    exact ⟨s + s', by rw [LinearMap.comp_add, hs, hs', add_smul]⟩

/-- If every element of `I` is a product of two elements of `I`, and there are maps from `M` to `N`
with kernel and cokernel killed by any given element of `I`, then `N` is almost finitely presented
when `M` is. -/
theorem almostFinitelyPresented_of_maps (hI : ∀ ε ∈ I, ∃ δ ∈ I, ∃ γ ∈ I, δ * γ = ε)
    (H : ∀ ε ∈ I, ∃ h : M →ₗ[A] N, (∀ x, h x = 0 → ε • x = 0) ∧ ∀ y, ∃ x, h x = ε • y)
    (hM : Module.AlmostFinitelyPresented I M) : Module.AlmostFinitelyPresented I N := by
  intro ε hε
  obtain ⟨δ, hδ, γ, hγ, rfl⟩ := hI ε hε
  obtain ⟨P, hP, p, hp, hp'⟩ := hM δ hδ
  obtain ⟨h, hh, hh'⟩ := H γ hγ
  refine ⟨P, hP, h ∘ₗ p, fun x hx => ?_, fun y => ?_⟩
  · have h1 := hh (p x) hx
    rw [← map_smul] at h1
    rw [mul_smul]
    exact hp _ h1
  · obtain ⟨x, hx⟩ := hh' y
    obtain ⟨z, hz⟩ := hp' x
    exact ⟨z, by rw [LinearMap.comp_apply, hz, map_smul, hx, mul_smul]⟩

variable (hI : IsIdempotentElem I) (f : M →ₗ[A] N)
  (hker : ∀ x, f x = 0 → ∀ ε ∈ I, ε • x = 0) (hcoker : ∀ y, ∀ ε ∈ I, ∃ x, f x = ε • y)
include hI hker hcoker

/-- Being almost flat does not change along a linear map with kernel and cokernel killed by the
idempotent ideal `I`. -/
theorem almostFlat_congr : Module.AlmostFlat I M ↔ Module.AlmostFlat I N := by
  refine ⟨almostFlat_of_factor hI fun ε hε => ?_, almostFlat_of_factor hI fun ε hε => ?_⟩
  · obtain ⟨g, h, -⟩ := exists_almostInverse hI f hker hcoker hε
    exact ⟨g, f, h⟩
  · obtain ⟨g, -, h⟩ := exists_almostInverse hI f hker hcoker hε
    exact ⟨f, g, h⟩

/-- Being almost projective does not change along a linear map with kernel and cokernel killed by
the idempotent ideal `I`. -/
theorem almostProjective_congr : Module.AlmostProjective I M ↔ Module.AlmostProjective I N := by
  refine ⟨almostProjective_of_factor hI fun ε hε => ?_, almostProjective_of_factor hI fun ε hε => ?_⟩
  · obtain ⟨g, h, -⟩ := exists_almostInverse hI f hker hcoker hε
    exact ⟨g, f, h⟩
  · obtain ⟨g, -, h⟩ := exists_almostInverse hI f hker hcoker hε
    exact ⟨f, g, h⟩

/-- Being almost finitely presented does not change along a linear map with kernel and cokernel
killed by `I`, if every element of `I` is a product of two elements of `I`. -/
theorem almostFinitelyPresented_congr (hI' : ∀ ε ∈ I, ∃ δ ∈ I, ∃ γ ∈ I, δ * γ = ε) :
    Module.AlmostFinitelyPresented I M ↔ Module.AlmostFinitelyPresented I N := by
  refine ⟨almostFinitelyPresented_of_maps hI' fun ε hε =>
    ⟨f, fun x hx => hker x hx ε hε, fun y => hcoker y ε hε⟩,
    almostFinitelyPresented_of_maps hI' fun ε hε => ?_⟩
  obtain ⟨g, h, h'⟩ := exists_almostInverse hI f hker hcoker hε
  refine ⟨g, fun x hx => ?_, fun y => ⟨f y, LinearMap.congr_fun h' y⟩⟩
  have := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, hx, map_zero] at this
  exact this.symm

end ComplementaryLemmas.Almost
