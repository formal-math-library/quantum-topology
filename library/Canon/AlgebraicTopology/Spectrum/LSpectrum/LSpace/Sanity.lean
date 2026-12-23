import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Canon.AlgebraicTopology.Spectrum.LEC
import Canon.Lemmas.LSpace.Reflections
import Canon.Lemmas.LSpace.StarModule
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible

namespace CoordinateFree

universe u v

open CategoryTheory WithLp unitInterval LSpace AdditionalLemmas

noncomputable section

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The isometry `U → U¹`, `u ↦ (u)`. -/
def diagOne : U →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 1 => U where
  toFun u := toLp 2 fun _ => u
  map_add' _ _ := PiLp.ext fun _ => by simp only [PiLp.add_apply]
  map_smul' _ _ := PiLp.ext fun _ => by simp only [RingHom.id_apply, PiLp.smul_apply]
  norm_map' u := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_eq_of_L2, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul,
      norm_nonneg, Real.sqrt_sq]

end

end CoordinateFree
