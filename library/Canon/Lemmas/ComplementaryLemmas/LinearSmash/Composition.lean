import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Isometries
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Continuity

/-!
# Continuity of composites of isometries

## Main results

* `ComplementaryLemmas.LinearSmash.continuous_isometry_comp`:
  over a compact space composites of continuous families of linear isometries are
  continuous families.
-/

universe u w

open CoordinateFree FoundationalLemmas Topology
open CoordinateFree.IndexingSet (piLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {P : Type w} [TopologicalSpace P] [CompactSpace P]

/-- Composites of continuous families of linear isometries over a compact space are continuous. -/
theorem continuous_isometry_comp {D E F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : P → LinearIsometrySpace E F} {g : P → LinearIsometrySpace D E} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun p =>
      (⟨(f p).toLinearIsometry.comp (g p).toLinearIsometry⟩ : LinearIsometrySpace D F) := by
  refine continuous_isometries_iff.2 fun V _ => ?_
  let W : Submodule ℝ E := ⨆ p, V.map (g p).toLinearIsometry.toLinearMap
  have hW : FiniteDimensional ℝ W := finiteDimensional_iSup_map ⟨g, hg⟩ V
  have hb : Continuous fun r : P × V => (⟨g r.1 (r.2 : D),
      le_iSup (fun p => V.map (g p).toLinearIsometry.toLinearMap) r.1
        (Submodule.mem_map_of_mem r.2.2)⟩ : W) :=
    ((continuous_linearIsometrySpace_apply_norm V).comp
      (hg.prodMap continuous_id)).subtype_mk _
  exact @Continuous.comp _ _ F _ _ (colimitTopology F) _ _ (continuous_isometries_iff.1 hf W)
    (continuous_fst.prodMk hb)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable {e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U}

end ComplementaryLemmas.LinearSmash
