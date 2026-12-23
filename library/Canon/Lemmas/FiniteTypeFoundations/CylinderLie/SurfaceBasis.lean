/-
The meridians and the parallels as a basis of the homology of the standard surface.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Coordinates
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceLoopsFix

/-!
# The windings detect the first homology of `F_g`

The fundamental group of `F_g` is free of rank `2g` and the windings map it onto `ℤ^{2g}`.  So they
are injective on `H₁(F_g; ℤ)`, and the meridians and the parallels span it.

## Main results

* `FiniteTypeFoundations.Windings.sum_windings_smul`.
* `FiniteTypeFoundations.CylinderLie.hom_ext_rationalClasses`.
-/

open scoped TensorProduct

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

namespace Windings

open HandleTwist

/-- A homomorphism to a commutative group kills what an isomorphism sends to a commutator. -/
theorem apply_eq_one_of_mem_commutator {G F A : Type*} [Group G] [Group F] [CommGroup A]
    (e : G ≃* F) (φ : G →* A) {p : G} (hp : e p ∈ commutator F) : φ p = 1 := by
  simpa using MonoidHom.mem_ker.1
    (Abelianization.commutator_subset_ker (φ.comp e.symm.toMonoidHom) hp)

/-- A class with all windings zero is zero. -/
theorem eq_zero_of_windings {x : firstHomology (standardSurface g)}
    (hc : ∀ i, winding (angleMap i) x = 0) (ha : ∀ i, winding (alongMap i) x = 0) : x = 0 := by
  have : PathConnectedSpace (standardSurface g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_standardSurface g)
  obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    (surfaceBasepoint g) x
  obtain ⟨e⟩ := SurfaceLoops.exists_mulEquiv_freeGroup g
  let p := Additive.toMul γ
  have h1 : SurfaceLoops.windingHom g p = 1 := Multiplicative.toAdd.injective (funext fun a => by
    rcases a with i | i
    · exact hc i
    · exact ha i)
  have hsurj : Function.Surjective
      ((SurfaceLoops.windingHom g).comp e.symm.toMonoidHom) := fun v => by
    have hv : v ∈ (Subgroup.closure (SurfaceLoops.loopClasses g)).map
        (SurfaceLoops.windingHom g) := by
      rw [MonoidHom.map_closure, SurfaceLoops.closure_windingHom_loopClasses]; trivial
    obtain ⟨w, -, rfl⟩ := hv
    exact ⟨e w, by simp⟩
  have hp : e p ∈ commutator (FreeGroup (Fin g ⊕ Fin g)) :=
    SurfaceLoops.ker_le_commutator hsurj (by
      show SurfaceLoops.windingHom g (e.symm (e p)) = 1
      rw [e.symm_apply_apply, h1])
  have := apply_eq_one_of_mem_commutator e
    (AddMonoidHom.toMultiplicativeRight (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (surfaceBasepoint g))) hp
  exact Multiplicative.ofAdd.injective this

/-- **Every class is the combination of the meridians and the parallels by its windings.** -/
theorem sum_windings_smul (x : firstHomology (standardSurface g)) :
    x = ∑ i, winding (angleMap i) x • meridianClass i -
      ∑ i, winding (alongMap i) x • parallelClass i := by
  rw [← sub_eq_zero]
  refine eq_zero_of_windings (fun j => ?_) fun j => ?_ <;>
  simp [map_sub, map_sum, core_meridianClass, core_parallelClass, along_meridianClass,
    along_parallelClass, Finset.sum_ite_eq]

end Windings

namespace CylinderLie

/-- A linear map on `H_ℚ` is fixed by its values on the meridians and the parallels. -/
theorem hom_ext_rationalClasses {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L L' : RationalHomology g →ₗ[ℚ] W}
    (hm : ∀ i, L (rationalMeridian i) = L' (rationalMeridian i))
    (hp : ∀ i, L (rationalParallel i) = L' (rationalParallel i)) : L = L' := by
  refine TensorProduct.AlgebraTensorModule.ext fun r x => ?_
  have hr : (r ⊗ₜ[ℤ] x : RationalHomology g) =
      r • (((1 : ℚ) ⊗ₜ[ℤ] x : ℚ ⊗[ℤ] firstHomology (standardSurface g)) : RationalHomology g) := by
    show r ⊗ₜ[ℤ] x = r • ((1 : ℚ) ⊗ₜ[ℤ] x)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h1 : L ((1 : ℚ) ⊗ₜ[ℤ] x : ℚ ⊗[ℤ] firstHomology (standardSurface g)) =
      L' ((1 : ℚ) ⊗ₜ[ℤ] x : ℚ ⊗[ℤ] firstHomology (standardSurface g)) := by
    let f : ℚ ⊗[ℤ] firstHomology (standardSurface g) →ₗ[ℚ] W := L - L'
    let F : firstHomology (standardSurface g) →+ W :=
      AddMonoidHom.mk' (fun y => f ((1 : ℚ) ⊗ₜ[ℤ] y))
        fun a b => by rw [TensorProduct.tmul_add, map_add]
    have hF : F x = 0 := by
      rw [Windings.sum_windings_smul x, map_sub, map_sum, map_sum]
      simp only [map_zsmul]
      have fm : ∀ i, F (meridianClass i) = 0 := fun i => sub_eq_zero.2 (hm i)
      have fp : ∀ i, F (parallelClass i) = 0 := fun i => sub_eq_zero.2 (hp i)
      simp [fm, fp]
    exact sub_eq_zero.1 hF
  rw [hr]
  exact (map_smul L r _).trans ((congrArg (r • ·) h1).trans (map_smul L' r _).symm)

end CylinderLie

end FiniteTypeFoundations

end
