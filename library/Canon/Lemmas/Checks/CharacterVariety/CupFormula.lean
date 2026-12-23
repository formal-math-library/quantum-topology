/-
Goldman's formula for the symplectic product of two cocycles.
-/
import Canon.Lemmas.WittenVolume.CycleSign

/-!
# The pairing of two cocycles by Fox derivatives

Goldman computes the product of two tangent vectors `u`, `v` of `Hom(π, G)` on the fundamental
cycle `∑ᵢ (∂R/∂xᵢ, xᵢ)` of a surface group with the relation `R = 1`; formula (3.4) of the paper is
`-∑ᵢ B (u (#∂R/∂xᵢ), v xᵢ)`, with `#` the inversion of the group elements.  This file proves the
formula for `Goldman.cupPairing` on every chain that represents the fundamental class.

## Main results

* `Checks.CupFormula.cupPairing_eq_neg_sum`: the pairing on any chain.
* `Checks.CupFormula.exists_sign_cupPairing_eq`: formula (3.4); the sign is that of the orientation.
-/

open Goldman
open scoped Manifold ContDiff

noncomputable section

namespace Checks.CupFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  (hB : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
    (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)

section Group

variable {π : Type*} [Group π] {φ : π →* G} {u : π → GroupLieAlgebra 𝓘(ℝ, E) G}
  (hu : ∀ a b, u (a * b) = u a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (u b))

include hu in
/-- A cocycle vanishes at the identity. -/
theorem cocycle_one : u 1 = 0 := by
  simpa using hu 1 1

include hB hu in
/-- The action moved to the first cocycle. -/
theorem apply_adRepresentation (a : π) (Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    B (u a) (LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) Y) = -B (u a⁻¹) Y := by
  have h := hu a a⁻¹
  rw [mul_inv_cancel, cocycle_one hu] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, map_neg, LinearMap.neg_apply, hB]

include hB hu in
/-- The pairing of a cocycle with a cochain, on any chain. -/
theorem cupPairing_eq_neg_sum (c : π × π →₀ ℤ) (v : π → GroupLieAlgebra 𝓘(ℝ, E) G) :
    cupPairing 𝓘(ℝ, E) B φ c u v = -c.sum fun ab n => n • B (u ab.1⁻¹) (v ab.2) := by
  simp only [cupPairing, apply_adRepresentation hB hu, smul_neg, Finsupp.sum_neg]

end Group

/-- The chain of the relator and the chain of its Fox derivatives have the same value on normalised
two-cocycles. -/
theorem handleSum_eq_sum {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] {g : ℕ}
    (a b : Fin g → Γ) {f : Γ → Γ → M}
    (hf : ∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) (h1 : f 1 1 = 0) :
    handleSum a b f = ∑ i : Fin g,
      (f (commutatorPrefix a b i) (a i) -
        f (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (a i) +
        f (commutatorPrefix a b i * a i) (b i) -
        f (commutatorPrefix a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹) (b i)) := by
  have hr : ∀ x, f x 1 = 0 := fun x => by simpa [h1] using hf x 1 1
  have hl : ∀ x, f 1 x = 0 := fun x => by simpa [h1] using hf 1 1 x
  have hi : ∀ p x, f p x⁻¹ - f x x⁻¹ = -f (p * x⁻¹) x := fun p x => by
    have h := hf p x⁻¹ x
    have h' := hf x x⁻¹ x
    rw [inv_mul_cancel, hr] at h h'
    rw [mul_inv_cancel, hl] at h'
    rw [add_zero] at h h'
    rw [← sub_eq_zero, sub_neg_eq_add, sub_add_eq_add_sub, add_comm (f p x⁻¹), ← h, h', zero_add,
      sub_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := hi (commutatorPrefix a b i * a i * b i) (a i)
  have hb := hi (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (b i)
  rw [sub_eq_add_neg _ (f (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (a i)), ← ha,
    sub_eq_add_neg _ (f (commutatorPrefix a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹) (b i)), ← hb]
  abel

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0)

include hS hB in
/-- **Formula (3.4)**: the pairing of two cocycles on a chain that represents the fundamental class,
by the Fox derivatives of the relation; the sign `s` depends on the orientation and the generators
alone. -/
theorem exists_sign_cupPairing_eq (hg : 1 ≤ g) (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ c, IsFundamentalGroupCycle oS x c →
      ∀ (φ : (FundamentalGroup S x)ᵐᵒᵖ →* G)
        (u v : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra 𝓘(ℝ, E) G),
        (∀ a b, u (a * b) = u a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (u b)) →
        (∀ a b, v (a * b) = v a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (v b)) →
        ∀ (a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ), (∀ i, e (a i) = surfaceA g i) →
          (∀ i, e (b i) = surfaceB g i) →
          cupPairing 𝓘(ℝ, E) B φ c u v = -s * ∑ i : Fin g,
            (B (u (commutatorPrefix a b i)⁻¹) (v (a i)) -
              B (u (commutatorPrefix a b i * a i * b i * (a i)⁻¹)⁻¹) (v (a i)) +
              B (u (commutatorPrefix a b i * a i)⁻¹) (v (b i)) -
              B (u (commutatorPrefix a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹)⁻¹) (v (b i))) := by
  obtain ⟨s, hs, hval⟩ := exists_sign_linearCombination_eq_handleSum oS hS hg e
  refine ⟨s, hs, fun c hc φ u v hu hv a b ha hb => ?_⟩
  obtain rfl : a = fun i => e.symm (surfaceA g i) := funext fun i => by
    rw [← ha, e.symm_apply_apply]
  obtain rfl : b = fun i => e.symm (surfaceB g i) := funext fun i => by
    rw [← hb, e.symm_apply_apply]
  set f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ :=
    fun p q => B (u p) (LieGroup.adRepresentation 𝓘(ℝ, E) G (φ p) (v q)) with hf
  have hf1 : f 1 1 = 0 := by
    show B (u 1) _ = 0
    rw [cocycle_one hu, map_zero, LinearMap.zero_apply]
  have hfc : ∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b := fun a b d => by
    simp only [hf, hu, hv, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, hB]
    ring
  have h := hval c hc f hfc hf1
  have he : handleSum (surfaceA g) (surfaceB g) (fun p q => f (e.symm p) (e.symm q)) =
      handleSum (fun i => e.symm (surfaceA g i)) (fun i => e.symm (surfaceB g i)) f := by
    have hp : ∀ n, e.symm (commutatorPrefix (surfaceA g) (surfaceB g) n) =
        commutatorPrefix (fun i => e.symm (surfaceA g i)) (fun i => e.symm (surfaceB g i)) n :=
      map_commutatorPrefix e.symm.toMonoidHom _ _
    simp only [handleSum, map_mul, map_inv, hp]
  rw [he, handleSum_eq_sum _ _ hfc hf1] at h
  rw [cupPairing, ← Finsupp.linearCombination_apply, h]
  simp only [hf, apply_adRepresentation hB hu]
  rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

end Surface

end Checks.CupFormula

end
