/-
The Kostant slices of a semisimple group for all invariant forms.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.KostantSlice

/-!
# Kostant slices and invariant forms

The Kostant slices of a group with semisimple Lie algebra `𝔤` are the images in `𝔤*` of the Slodowy
slices of the principal `𝔰𝔩₂`-triples under the Killing form.  Every other nondegenerate invariant
form on `𝔤` gives the same subsets of `𝔤*`, so the identification of `𝔤` with `𝔤*` does not matter.

## Main results

* `ComplexAlgebraicGroup.exists_image_slodowySlice_eq`: the slice for another form.
* `ComplexAlgebraicGroup.isKostantSlice_iff_exists_image`: the slices are the same for all forms.
-/

noncomputable section

open HopfAlgebra Module

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup} {e h f : G.LieAlg}

section Twist

variable {φ : G.LieAlg ≃ₗ[ℂ] G.LieAlg} (hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, y⁆)
include hφ

theorem map_lie_right (x y : G.LieAlg) : φ ⁅x, y⁆ = ⁅x, φ y⁆ := by
  rw [← lie_skew, map_neg, hφ, lie_skew]

/-- A principal triple stays one when an automorphism of the adjoint representation is applied to
`e` and its inverse to `f`. -/
theorem IsPrincipalSl2Triple.twist (ht : IsPrincipalSl2Triple e h f) :
    IsPrincipalSl2Triple (φ e) h (φ.symm f) where
  left :=
    { h_ne_zero := ht.1.h_ne_zero
      lie_e_f := by rw [← hφ, map_lie_right hφ, φ.apply_symm_apply, ht.1.lie_e_f]
      lie_h_e_nsmul := by rw [← map_lie_right hφ, ht.1.lie_h_e_nsmul, map_nsmul]
      lie_h_f_nsmul := φ.injective (by
        rw [map_lie_right hφ, φ.apply_symm_apply, ht.1.lie_h_f_nsmul, map_neg, map_nsmul,
          φ.apply_symm_apply]) }
  right := by
    have e' : LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg (φ e)) =
        LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg e) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← hφ,
        φ.map_eq_zero_iff]
    rw [e']
    exact ht.2

/-- The automorphism carries the Slodowy slice of the triple to that of the new one. -/
theorem image_slodowySlice_twist (ht : IsPrincipalSl2Triple e h f) :
    φ '' slodowySlice ht.1 = slodowySlice (ht.twist hφ).1 := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [φ.injective.mem_set_image, SetLike.mem_coe, SetLike.mem_coe, mem_slodowySlice,
    mem_slodowySlice, ← map_sub, ← map_lie_right hφ, hφ, φ.apply_symm_apply]

end Twist

variable [LieAlgebra.IsSemisimple ℂ G.LieAlg] {β : G.LieAlg →ₗ[ℂ] Dual ℂ G.LieAlg}
  (hβ : Function.Injective β) (hinv : ∀ x y z, β ⁅x, y⁆ z = β x ⁅y, z⁆)
include hβ hinv

/-- A nondegenerate invariant form differs from the Killing form by an automorphism of the adjoint
representation. -/
theorem exists_linearEquiv_killingForm : ∃ φ : G.LieAlg ≃ₗ[ℂ] G.LieAlg,
    (∀ x y, φ ⁅x, y⁆ = ⁅φ x, y⁆) ∧ ∀ x, killingForm ℂ G.LieAlg (φ x) = β x := by
  have hκ : Function.Injective (killingForm ℂ G.LieAlg) :=
    LinearMap.ker_eq_bot.1 (LieAlgebra.IsKilling.ker_killingForm_eq_bot ℂ G.LieAlg)
  have hr : finrank ℂ G.LieAlg = finrank ℂ (Dual ℂ G.LieAlg) := Subspace.dual_finrank_eq.symm
  let K := LinearEquiv.ofBijective (killingForm ℂ G.LieAlg)
    ⟨hκ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hκ⟩
  let b := LinearEquiv.ofBijective β
    ⟨hβ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hβ⟩
  have hK : ∀ x, killingForm ℂ G.LieAlg (b.trans K.symm x) = β x := fun x =>
    K.apply_symm_apply (b x)
  refine ⟨b.trans K.symm, fun x y => hκ (LinearMap.ext fun z => ?_), hK⟩
  rw [hK, hinv, ← hK]
  exact (LieModule.traceForm_apply_lie_apply ℂ G.LieAlg G.LieAlg _ y z).symm

/-- **Another invariant form moves the slice of a principal triple to a Kostant slice**, that of a
triple with the same `h`. -/
theorem exists_image_slodowySlice_eq (ht : IsPrincipalSl2Triple e h f) :
    ∃ (e' f' : G.LieAlg) (ht' : IsPrincipalSl2Triple e' h f'),
      β '' slodowySlice ht.1 = kostantSlice ht' := by
  obtain ⟨φ, hφ, hK⟩ := exists_linearEquiv_killingForm hβ hinv
  refine ⟨_, _, ht.twist hφ, ?_⟩
  rw [kostantSlice, ← image_slodowySlice_twist hφ ht, Set.image_image]
  exact Set.image_congr fun x _ => (hK x).symm

/-- **The Kostant slices are the same for all invariant forms**: they are the images in `𝔤*` of the
Slodowy slices of the principal triples under any nondegenerate invariant form on `𝔤`. -/
theorem isKostantSlice_iff_exists_image (S : Set (Dual ℂ G.LieAlg)) :
    IsKostantSlice S ↔ ∃ (e h f : G.LieAlg) (ht : IsPrincipalSl2Triple e h f),
      S = β '' slodowySlice ht.1 := by
  constructor
  · rintro ⟨_, e, h, f, ht, rfl⟩
    obtain ⟨φ, hφ, hK⟩ := exists_linearEquiv_killingForm hβ hinv
    have hφ' : ∀ x y, φ.symm ⁅x, y⁆ = ⁅φ.symm x, y⁆ := fun x y => φ.injective (by
      rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply])
    refine ⟨_, _, _, ht.twist hφ', ?_⟩
    rw [kostantSlice, ← image_slodowySlice_twist hφ' ht, Set.image_image]
    exact Set.image_congr fun x _ => by rw [← hK, φ.apply_symm_apply]
  · rintro ⟨e, h, f, ht, rfl⟩
    obtain ⟨e', f', ht', he⟩ := exists_image_slodowySlice_eq hβ hinv ht
    exact ⟨inferInstance, e', h, f', ht', he⟩

end ComplexAlgebraicGroup
