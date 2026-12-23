/-
Tests for the principal nilpotent element of a pinning.
-/
import Canon.ClassicalLanglands.Pinning.Principal
import Canon.ClassicalLanglands.Pinning.Sanity

/-!
# Tests for the principal nilpotent element

* It is the sum over any finite set of characters that contains the simple roots.
* It is zero without simple roots and the pinning vector with one simple root; a map of pinnings
  carries it to the principal nilpotent.
* For the pinned `GL₂` it is the elementary matrix at `(0, 1)`, which is not zero.
-/

noncomputable section

namespace HopfAlgebra.PrincipalNilpotentSanity

universe u

section General

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)

/-- The vectors outside the simple roots vanish. -/
theorem rootVector_eq_zero {α : X} (h : α ∉ P.simpleRoots) : P.rootVector α = 0 :=
  not_not.1 fun hne => h ((P.rootVector_ne_zero_iff α).1 hne)

/-- It is the sum over any finite set that contains the simple roots. -/
theorem principalNilpotent_eq_sum (s : Finset X) (hs : P.simpleRoots ⊆ s) :
    P.principalNilpotent = ∑ α ∈ s, P.rootVector α :=
  finsum_eq_sum_of_support_subset _ fun α hα => hs ((P.rootVector_ne_zero_iff α).1 hα)

/-- Without simple roots, as for a torus, it is zero. -/
theorem principalNilpotent_eq_zero (h : P.simpleRoots = ∅) : P.principalNilpotent = 0 :=
  (principalNilpotent_eq_sum P ∅ (by simp [h])).trans Finset.sum_empty

/-- With one simple root it is the vector of that root, which is not zero. -/
theorem principalNilpotent_ne_zero {α : X} (h : P.simpleRoots = {α}) :
    P.principalNilpotent ≠ 0 := by
  rw [principalNilpotent_eq_sum P {α} (by simp [h]), Finset.sum_singleton]
  exact (P.rootVector_ne_zero_iff α).2 (by simp [h])

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']

/-- A map of pinnings carries the element to the element. -/
theorem toForm_principalNilpotent {P' : Pinning k H' X'} {φ : H' ≃ₐc[k] H} {f : X' ≃ₗ[ℤ] X}
    (h : P.IsMappedBy P' φ f) (hfin : P'.simpleRoots.Finite) (a : H') :
    PointDerivation.toForm k H P.principalNilpotent (φ a) =
      PointDerivation.toForm k H' P'.principalNilpotent a := by
  classical
  rw [principalNilpotent_eq_sum P' hfin.toFinset (by simp),
    principalNilpotent_eq_sum P (hfin.toFinset.image f) (fun α hα => by
      obtain ⟨β, rfl⟩ := f.surjective α
      simp only [Finset.coe_image, Set.Finite.coe_toFinset]
      exact Set.mem_image_of_mem f ((PinningSanity.IsMappedBy.apply_mem_simpleRoots_iff h β).1 hα)),
    Finset.sum_image fun x _ y _ e => f.injective e, map_sum, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun α _ => h.rootVector_apply α a

end General

/-- With one simple root it is the vector of that root. -/
theorem principalNilpotent_eq_rootVector : ∀ (k H X : Type) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : Pinning k H X) (α : X), P.simpleRoots = {α} → P.principalNilpotent = P.rootVector α :=
  fun k H X _ _ _ _ _ _ _ P α h => by
    rw [principalNilpotent_eq_sum P {α} (by simp [h]), Finset.sum_singleton]

section GL2

open PinningSanity

/-- For the pinned `GL₂` it is the elementary matrix at `(0, 1)`. -/
theorem principalNilpotent_glTwo (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    (pinning K).principalNilpotent = (pinning K).rootVector (1, -1) := by
  have e : (pinning K).simpleRoots = {(1, -1)} := simpleRoots_glTwo K
  rw [principalNilpotent_eq_sum (pinning K) {(1, -1)} (by simp [e]), Finset.sum_singleton]

/-- For the pinned `GL₂` it is not zero. -/
theorem principalNilpotent_glTwo_ne_zero (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    (pinning K).principalNilpotent ≠ 0 :=
  principalNilpotent_ne_zero (pinning K) (simpleRoots_glTwo K)

end GL2

end HopfAlgebra.PrincipalNilpotentSanity

end
