/-
Complex varieties are metrizable and have small cones.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Equalizer
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Levels
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexAlgebraic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The classical topology of a complex variety

The image of an affine chart is a complex algebraic set, so a real one, and a neighbourhood retract.

## Main results

* `FurtherNotions.IsRegularChart.isRetractChart`
* `FurtherNotions.ComplexVariety.metrizableSpace`
* `FurtherNotions.ComplexVariety.nonempty_smallCones`
-/

open MvPolynomial Set TopologicalSpace Topology
open SkeinStructure.Constructible

namespace FurtherNotions

open WeightFiltration

variable {M : Type} [TopologicalSpace M]

/-- An affine chart makes its domain a neighbourhood retract. -/
theorem IsRegularChart.isRetractChart {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ}
    {f : M → Fin n → ℂ} (hf : IsRegularChart R U f) (hU : U.Nonempty) : IsRetractChart U := by
  obtain ⟨S, hS⟩ := hf.2.2.1
  obtain ⟨m, ⟨κ⟩⟩ := Finite.exists_equiv_fin (Fin n × Bool)
  let e : (Fin n → ℂ) ≃ₜ (Fin m → ℝ) :=
    { toFun := fun z k => realCoord z (κ.symm k)
      invFun := fun x => complexCoord fun k => x (κ k)
      left_inv := fun z => by simp
      right_inv := fun x => by simp
      continuous_toFun := continuous_pi fun k =>
        (continuous_apply (κ.symm k)).comp continuous_realCoord
      continuous_invFun := continuous_complexCoord.comp (by fun_prop) }
  obtain ⟨P, hP⟩ := Module.Grassmannian.exists_finset_zeroSet
    ((fun Q => rename κ (realForm Q)) '' S)
  refine isRetractChart_of_isEmbedding hf.1 hU (φ := fun x => e (f x))
    (e.isEmbedding.comp hf.2.1) (RealAlgebraic.isNbhdRetract_zeroSet P) isOpen_univ ?_
  rw [univ_inter, hP, ← image_image, hS]
  ext x
  rw [e.image_eq_preimage_symm]
  simp only [mem_preimage, mem_ofPred_eq, forall_mem_image, eval_rename]
  refine forall₂_congr fun Q _ => ?_
  rw [show (fun k => (x k : ℂ)) ∘ κ = fun t => (x (κ t) : ℂ) from rfl,
    eval_realForm Q fun t => x (κ t)]
  exact Iff.rfl

namespace ComplexVariety

variable (X : ComplexVariety M)

include X

/-- A complex variety is metrizable. -/
theorem metrizableSpace : MetrizableSpace M := by
  obtain ⟨C, hC, hCU, h⟩ := X.exists_regularCover
  have := X.t2Space
  have := X.weaklyLocallyCompactSpace
  have := hC.to_subtype
  have (U : C) : SecondCountableTopology U.1 := by
    obtain ⟨n, f, hf⟩ := h U.1 U.2
    exact hf.2.1.secondCountableTopology
  have := secondCountableTopology_of_countable_cover (U := fun U : C => U.1)
    (fun U => (h U.1 U.2).choose_spec.choose_spec.1) (by rw [← sUnion_eq_iUnion, hCU])
  infer_instance

/-- A complex variety has small cones. -/
theorem nonempty_smallCones : Nonempty (SmallCones (univ : Set M)) := by
  obtain ⟨C, hC, hCU, h⟩ := X.exists_regularCover
  have := X.metrizableSpace
  have hC' : {U ∈ C | U.Nonempty}.Finite := hC.subset (sep_subset _ _)
  have := hC'.to_subtype
  refine WeightFiltration.nonempty_smallCones (U := fun U : {U ∈ C | U.Nonempty} => U.1)
    (fun U => ?_) (eq_univ_of_forall fun x => ?_)
  · obtain ⟨n, f, hf⟩ := h U.1 U.2.1
    exact hf.isRetractChart U.2.2
  · obtain ⟨U, hU, hx⟩ := hCU.ge (mem_univ x)
    exact mem_iUnion.2 ⟨⟨U, hU, x, hx⟩, hx⟩

end ComplexVariety

end FurtherNotions
