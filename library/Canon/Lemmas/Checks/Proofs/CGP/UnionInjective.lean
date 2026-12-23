/-
The disjoint union of vectors is injective on the tensor product.
-/
import Canon.Lemmas.Checks.CGPCobordism.Proofs.GradedStateSpace

/-!
# The disjoint union map is injective

The disjoint union map `V(S) ⊗ V(T) → V(S ⊔ T)` of the theory of Blanchet, Costantino, Geer and
Patureau-Mirand is injective on the whole tensor product: on a disjoint union of vectors the
disjoint unions of cobordisms from `S` and from `T` take the products of the values, and these
products separate the points of the tensor product.

## Main results

* `Checks.StateUnion.lift_injective`: every disjoint union map is injective on `V(S) ⊗ V(T)`.
-/

open scoped TensorProduct
open BordismB CGP Checks.CGPCobordism

namespace Checks.StateUnion

/-- A linear map on a tensor product is injective if enough products of forms on the two factors
are forms of its values. -/
theorem injective_of_forms {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] (u : V ⊗[K] W →ₗ[K] U)
    {Φ : Set (V →ₗ[K] K)} {Ψ : Set (W →ₗ[K] K)} (hΦ : ∀ x ≠ 0, ∃ f ∈ Φ, f x ≠ 0)
    (hΨ : ∀ y ≠ 0, ∃ g ∈ Ψ, g y ≠ 0)
    (h : ∀ f ∈ Φ, ∀ g ∈ Ψ, ∃ k : U →ₗ[K] K, ∀ x y, k (u (x ⊗ₜ y)) = f x * g y) :
    Function.Injective u := by
  classical
  refine (injective_iff_map_eq_zero u).2 fun t ht => ?_
  let b := Module.Basis.ofVectorSpace K V
  obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft b).symm.surjective t
  refine (LinearEquiv.map_eq_zero_iff _).2 (Finsupp.ext fun i => ?_)
  by_contra hi
  obtain ⟨g, hg, hgi⟩ := hΨ _ hi
  refine hgi ?_
  have h1 : (c.mapRange g (map_zero g)).sum (fun i a => a • b i) = 0 := by
    by_contra hne
    obtain ⟨f, hf, hfx⟩ := hΦ _ hne
    refine hfx ?_
    obtain ⟨k, hk⟩ := h f hf g hg
    have h2 := congrArg k ht
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, map_zero, Finsupp.sum, map_sum,
      map_sum] at h2
    rw [Finsupp.sum_mapRange_index (h := fun i a => a • b i) fun i => zero_smul K _, Finsupp.sum,
      map_sum, ← h2]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hk, map_smul, smul_eq_mul, mul_comm]
  have h3 := Finsupp.ext_iff.1 (linearIndependent_iff.1 b.linearIndependent _ h1) i
  simpa using h3

variable {r : ℕ} [NeZero r]

/-- **The disjoint union map is injective.** -/
theorem lift_injective (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) {S T : DecoratedSurface r}
    {u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)} (hu : IsUnionMap u) :
    Function.Injective (TensorProduct.lift u) := by
  obtain rfl : u = stateUnion S T :=
    StateSpace.linearMap_ext fun M => StateSpace.linearMap_ext fun M' => by
      have := M.1.2
      have := M'.1.2
      obtain ⟨U, hU⟩ := M.2.exists_isDisjointUnion M'.2
      exact (hu _ _ M.2 M'.2 U hU).trans (isUnionMap_stateUnion S T _ _ M.2 M'.2 U hU).symm
  let Φ : ∀ S : DecoratedSurface r, Set (StateSpace r S →ₗ[ℂ] ℂ) := fun S =>
    {f | ∃ (F : DecoratedSurface r) (hF : IsEmpty F.surface.carrier) (N : DecoratedCobordism S F),
      valueForm hF N = f}
  have hΦ : ∀ (S : DecoratedSurface r), ∀ x ≠ 0, ∃ f ∈ Φ S, f x ≠ 0 := fun S x hx => by
    obtain ⟨F, hF, N, h⟩ := exists_valueForm_ne_zero h2 h4 hx
    exact ⟨_, ⟨F, hF, N, rfl⟩, h⟩
  refine injective_of_forms _ (hΦ S) (hΦ T) ?_
  rintro _ ⟨F, hF, N, rfl⟩ _ ⟨F', hF', N', rfl⟩
  obtain ⟨P, hP⟩ := N.exists_isDisjointUnion N'
  exact ⟨valueForm inferInstance P, valueForm_stateUnion h2 h4 hF hF' inferInstance hP⟩

end Checks.StateUnion
