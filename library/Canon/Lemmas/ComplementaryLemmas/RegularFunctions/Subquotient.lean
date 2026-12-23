/-
Algebraic representations and their derivatives pass to subspaces and quotients.
-/
import Canon.RepresentationTheory.Lie.RegularFunctions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Subspaces and quotients of algebraic representations

Let `K` be an affine group, given by its regular functions.  An equivariant linear map `f : V → W` of
representations of `K` carries matrix coefficients of `W` to matrix coefficients of `V`.  So if `f` is
injective and `W` is algebraic, `V` is algebraic, and if `f` is surjective and `V` is algebraic, `W` is
algebraic; and the derivatives at the unit correspond.

## Main results

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.of_injective`
* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.of_surjective`
-/

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K V W : Type*} [Field k] [Group K] {S : RegularFunctions k K}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section HasDerivative

variable {ρ : K → Module.End k V} {a : PointDerivation k S.Ring → Module.End k V}
  {σ : K → Module.End k W} {b : PointDerivation k S.Ring → Module.End k W} {f : V →ₗ[k] W}
  {ℓ : Module.Dual k W}

/-- If `W` is differentiable along `ℓ`, then `V` is differentiable along the pull-back of `ℓ` by an
equivariant map `V → W`. -/
theorem HasDerivative.comp (h : S.HasDerivative σ b ℓ) (hρ : ∀ x v, f (ρ x v) = σ x (f v))
    (ha : ∀ ξ v, f (a ξ v) = b ξ (f v)) : S.HasDerivative ρ a (ℓ ∘ₗ f) := fun v ↦ by
  obtain ⟨q, hq, hq'⟩ := h (f v)
  exact ⟨q, fun x ↦ by rw [hq, LinearMap.comp_apply, hρ],
    fun ξ ↦ by rw [hq', LinearMap.comp_apply, ha]⟩

/-- If `V` is differentiable along the pull-back of `ℓ` by an equivariant surjection `V → W`, then `W`
is differentiable along `ℓ`. -/
theorem HasDerivative.of_comp (h : S.HasDerivative ρ a (ℓ ∘ₗ f)) (hf : Function.Surjective f)
    (hρ : ∀ x v, f (ρ x v) = σ x (f v)) (ha : ∀ ξ v, f (a ξ v) = b ξ (f v)) :
    S.HasDerivative σ b ℓ := fun w ↦ by
  obtain ⟨v, rfl⟩ := hf w
  obtain ⟨q, hq, hq'⟩ := h v
  exact ⟨q, fun x ↦ by rw [hq, LinearMap.comp_apply, hρ],
    fun ξ ↦ by rw [hq', LinearMap.comp_apply, ha]⟩

end HasDerivative

variable {ρ : Representation k K V} {a : PointDerivation k S.Ring → Module.End k V}
  {σ : Representation k K W} {b : PointDerivation k S.Ring → Module.End k W}

/-- A representation of `K` with an injective equivariant map to an algebraic representation is
algebraic, with the derivative that the map gives. -/
theorem IsAlgebraic.of_injective (h : S.IsAlgebraic σ b) (f : V →ₗ[k] W) (hf : Function.Injective f)
    (hρ : ∀ x v, f (ρ x v) = σ x (f v)) (ha : ∀ ξ v, f (a ξ v) = b ξ (f v)) :
    S.IsAlgebraic ρ a where
  locallyFinite v := by
    obtain ⟨U, hU, _, hst⟩ := h.locallyFinite (f v)
    refine ⟨U.comap f, hU, Module.Finite.of_injective (f.restrict (p := U.comap f) (q := U)
      fun _ hx ↦ hx) fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy)), fun x w hw ↦ ?_⟩
    rw [Submodule.mem_comap, Submodule.mem_comap, hρ]
    exact hst x hw
  hasDerivative ℓ := by
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
    have e : ℓ = (ℓ ∘ₗ g) ∘ₗ f := by rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]
    rw [e]
    exact (h.hasDerivative _).comp hρ ha

/-- The image of an algebraic representation of `K` under an equivariant surjection is algebraic, with
the derivative that the map gives. -/
theorem IsAlgebraic.of_surjective (h : S.IsAlgebraic ρ a) (f : V →ₗ[k] W)
    (hf : Function.Surjective f) (hρ : ∀ x v, f (ρ x v) = σ x (f v))
    (ha : ∀ ξ v, f (a ξ v) = b ξ (f v)) : S.IsAlgebraic σ b where
  locallyFinite w := by
    obtain ⟨v, rfl⟩ := hf w
    obtain ⟨U, hU, _, hst⟩ := h.locallyFinite v
    refine ⟨U.map f, Submodule.mem_map_of_mem hU, inferInstance, fun x w hw ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨ρ x u, hst x hu, hρ x u⟩
  hasDerivative ℓ := (h.hasDerivative (ℓ ∘ₗ f)).of_comp hf hρ ha

end ComplementaryLemmas.RegularFunctions
