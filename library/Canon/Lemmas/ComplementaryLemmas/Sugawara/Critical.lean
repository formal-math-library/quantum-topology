/-
The Segal-Sugawara elements of the centre at the critical level.
-/
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Currents
import Canon.Lemmas.ComplementaryLemmas.Sugawara.VectorField
import Mathlib.Algebra.Lie.Killing

/-!
# The Segal–Sugawara elements at the critical level

Let `𝔤` be semisimple with critical form `κ = -½ Tr(ad ad)`.  On a smooth module over the affine
algebra of critical level the Segal–Sugawara operator of every vector field on the formal disc
commutes with the whole enveloping algebra, it is natural in the module, and it kills the vacuum
module.  So it defines an element of the centre of the category of smooth modules, in the kernel of
the map to the endomorphisms of the vacuum module.

## Main definitions

* `ComplementaryLemmas.Sugawara.criticalOperator`: the operator of a vector field, as an endomorphism of
  the module.

## Main results

* `ComplementaryLemmas.Sugawara.criticalOperator_natural`
* `ComplementaryLemmas.Sugawara.criticalOperator_vacuum`
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology PowerSeries

noncomputable section

namespace ComplementaryLemmas.Sugawara

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g]

/-- The Killing form is `-2` times the critical form. -/
theorem killingForm_eq : killingForm k g = (2 * (-1 : k)) • kacMoodyForm k g := by
  rw [kacMoodyForm, smul_smul]
  norm_num

variable [IsKilling k g]

/-- The critical form of a semisimple Lie algebra is nondegenerate. -/
theorem kacMoodyForm_nondegenerate : (kacMoodyForm k g).Nondegenerate := by
  have h := IsKilling.killingForm_nondegenerate k g
  rw [killingForm_eq] at h
  refine ⟨fun x hx => h.1 x fun y => ?_, fun x hx => h.2 x fun y => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_zero]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_zero]

variable {hκ : (kacMoodyForm k g).lieInvariant g} {hκs : (kacMoodyForm k g).IsSymm} {M : Type w}
  [AddCommGroup M] [Module k M] [Module (Enveloping k g (kacMoodyForm k g) hκ hκs) M]
  [IsScalarTower k (Enveloping k g (kacMoodyForm k g) hκ hκs) M]
  (hM : IsSmooth k g (kacMoodyForm k g) hκ hκs M)

/-- At the critical level the operators `T n` commute with the currents. -/
theorem sugawaraSum_mode (n m : ℤ) (x : g) (v : M) :
    (currents hM).sugawaraSum kacMoodyForm_nondegenerate (Module.finBasis k g) hκs n
        ((currents hM).mode m x v) =
      (currents hM).mode m x
        ((currents hM).sugawaraSum kacMoodyForm_nondegenerate (Module.finBasis k g) hκs n v) := by
  have h := LinearMap.congr_fun ((currents hM).sugawaraSum_commutator kacMoodyForm_nondegenerate
    (Module.finBasis k g) hκs hκ (LinearMap.BilinForm.sum_lie_lie_dualBasis_eq
      kacMoodyForm_nondegenerate hκ (Module.finBasis k g) killingForm_eq) n m x) v
  rw [add_neg_cancel, mul_zero, neg_zero, zero_smul] at h
  exact sub_eq_zero.1 h

/-- At the critical level the operator of a vector field commutes with the currents. -/
theorem vectorFieldOperator_mode (f : k⟦X⟧) (m : ℤ) (x : g) (v : M) :
    vectorFieldOperator (currents hM) kacMoodyForm_nondegenerate (Module.finBasis k g) hκs f
        ((currents hM).mode m x v) =
      (currents hM).mode m x (vectorFieldOperator (currents hM) kacMoodyForm_nondegenerate
        (Module.finBasis k g) hκs f v) := by
  obtain ⟨N₁, hN₁, hv₁⟩ := (currents hM).exists_bound v
  obtain ⟨N₂, hN₂, hv₂⟩ := (currents hM).exists_bound ((currents hM).mode m x v)
  rw [vectorFieldOperator_apply_eq_sum (currents hM) _ _ _ f hN₁ hv₁ (A := (2 * (N₁ + N₂)).toNat)
    (by omega), vectorFieldOperator_apply_eq_sum (currents hM) _ _ _ f hN₂ hv₂
    (A := (2 * (N₁ + N₂)).toNat) (by omega), map_smul, map_sum]
  simp only [sugawaraSum_mode, map_smul]

/-- **The operator of a vector field at the critical level**, an endomorphism of the module over the
enveloping algebra. -/
def criticalOperator (f : k⟦X⟧) : Module.End (Enveloping k g (kacMoodyForm k g) hκ hκs) M where
  toFun := vectorFieldOperator (currents hM) kacMoodyForm_nondegenerate (Module.finBasis k g) hκs f
  map_add' := map_add _
  map_smul' := map_smul_of_mode_comm hM hM _ (vectorFieldOperator_mode hM f)

theorem criticalOperator_apply (f : k⟦X⟧) (v : M) : criticalOperator hM f v =
    vectorFieldOperator (currents hM) kacMoodyForm_nondegenerate (Module.finBasis k g) hκs f v :=
  rfl

/-- The operators of the vector fields at the critical level are natural in the module. -/
theorem criticalOperator_natural {N : Type w} [AddCommGroup N] [Module k N]
    [Module (Enveloping k g (kacMoodyForm k g) hκ hκs) N]
    [IsScalarTower k (Enveloping k g (kacMoodyForm k g) hκ hκs) N]
    (hN : IsSmooth k g (kacMoodyForm k g) hκ hκs N)
    (φ : M →ₗ[Enveloping k g (kacMoodyForm k g) hκ hκs] N) (f : k⟦X⟧) (v : M) :
    φ (criticalOperator hM f v) = criticalOperator hN f (φ v) :=
  map_vectorFieldOperator (currents hM) kacMoodyForm_nondegenerate (Module.finBasis k g) hκs
    (J' := currents hN) (φ.restrictScalars k) (fun _ _ v => φ.map_smul _ v) f v

/-- The operators of the vector fields on the disc kill every module that is generated by a vector
killed by `𝔤[[t]]`. -/
theorem criticalOperator_eq_zero (f : k⟦X⟧) {v : M}
    (hv : ∀ u ∈ FormalLoopAlgebra.congruence k g 0,
      loop k g (kacMoodyForm k g) hκ hκs u • v = 0)
    (hgen : Submodule.span (Enveloping k g (kacMoodyForm k g) hκ hκs) {v} = ⊤) :
    criticalOperator hM f = 0 := by
  refine LinearMap.ext_on_range (v := fun _ : Unit => v) (by rw [Set.range_const, hgen]) fun _ => ?_
  exact vectorFieldOperator_apply_eq_zero (currents hM) _ _ _ f fun m hm x =>
    hv _ (mode_mem_congruence x (by exact_mod_cast hm))

omit [FiniteDimensional k g] [IsKilling k g] in
/-- The vacuum vector is killed by `𝔤[[t]]`. -/
theorem loop_smul_vacuum {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}
    {u : formalLoopAlgebra k g} (hu : u ∈ FormalLoopAlgebra.congruence k g 0) :
    loop k g κ hκ hκs u • vacuum k g κ hκ hκs = 0 := by
  rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨u, hu, rfl⟩

omit [FiniteDimensional k g] [IsKilling k g] in
/-- The vacuum vector generates the vacuum module. -/
theorem span_vacuum (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) :
    Submodule.span (Enveloping k g κ hκ hκs) {vacuum k g κ hκ hκs} = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
  rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- **The Segal–Sugawara operators of the vector fields on the disc kill the vacuum module.** -/
theorem criticalOperator_vacuum
    (hV : IsSmooth k g (kacMoodyForm k g) hκ hκs (VacuumModule k g (kacMoodyForm k g) hκ hκs))
    (f : k⟦X⟧) : criticalOperator hV f = 0 :=
  criticalOperator_eq_zero hV f (fun _ => loop_smul_vacuum) (span_vacuum _ hκ hκs)

end ComplementaryLemmas.Sugawara
