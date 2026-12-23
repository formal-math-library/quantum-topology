import Canon.Topology.VectorBundle.Classical.Operations
import Mathlib.Analysis.Complex.Basic

open Bundle

noncomputable section

namespace HT.Witnesses.Topology.VectorBundle.Classical.Operations

/-- The endomorphism `(z, v) ↦ (z, z v)` of the trivial complex line bundle `ℂ × ℂ → ℂ`: over
`z` the fibre map is multiplication by `z`, zero over `0` and invertible elsewhere.
Catalogue: ht-def-vector-bundle-endomorphism. -/
def complexLineMulEnd : VectorBundleEnd ℂ ℂ (Trivial ℂ ℂ) where
  fiberMap z := z • LinearMap.id
  continuous_toFun := by
    have h : Continuous fun p : ℂ × ℂ => (p.1, p.1 * p.2) :=
      continuous_fst.prodMk (continuous_fst.mul continuous_snd)
    convert (Trivial.homeomorphProd ℂ ℂ).symm.continuous.comp
      (h.comp (Trivial.homeomorphProd ℂ ℂ).continuous) using 1
    funext p
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, Function.comp_apply]
    rfl

/-- The fibre map of `complexLineMulEnd` over `z` is multiplication by `z`. -/
theorem complexLineMulEnd_fiberMap_apply (z v : ℂ) :
    complexLineMulEnd.fiberMap z v = z * v :=
  rfl

/-- `complexLineMulEnd` is not an automorphism: its fibre map over `0` is not injective. -/
theorem complexLineMulEnd_not_injective_zero :
    ¬ Function.Injective (complexLineMulEnd.fiberMap 0) := fun h =>
  zero_ne_one (h (a₁ := (0 : ℂ)) (a₂ := 1) (by simp [complexLineMulEnd_fiberMap_apply]))

/-- `complexLineMulEnd` is bijective on every fibre over `z ≠ 0`. -/
theorem complexLineMulEnd_bijective {z : ℂ} (hz : z ≠ 0) :
    Function.Bijective (complexLineMulEnd.fiberMap z) := by
  refine ⟨fun v w h => ?_, fun w => ⟨z⁻¹ * w, ?_⟩⟩
  · simpa [complexLineMulEnd_fiberMap_apply, hz] using h
  · simp [complexLineMulEnd_fiberMap_apply, hz]

end HT.Witnesses.Topology.VectorBundle.Classical.Operations

