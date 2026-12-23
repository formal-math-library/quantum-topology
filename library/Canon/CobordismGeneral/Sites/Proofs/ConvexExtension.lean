import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# Families smooth along fibres scaled along the parameters

Scaling a family smooth along fibres by a continuous function of the parameter keeps it smooth
along fibres.

## Main results

* `CobordismGeneral.Sites.isSmoothAlongFibres_smul_param`: the scaled family.
-/

open Set
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Sites

open Canon.Bordism

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]

/-- A map smooth along fibres scaled by a continuous function of the parameter is smooth along
fibres. -/
theorem isSmoothAlongFibres_smul_param {f : E × P → F} {U : Set (E × P)} {c : P → ℝ}
    (hf : IsSmoothAlongFibres f U) (hc : Continuous c) :
    IsSmoothAlongFibres (fun q ↦ c q.2 • f q) U := by
  refine ⟨fun q hq ↦ (hf.1 q hq).const_smul (c q.2), fun i ↦
    ((hc.comp continuous_snd).continuousOn.smul (hf.2 i)).congr fun q hq ↦ ?_⟩
  exact iteratedFDeriv_const_smul_apply' (a := c q.2) ((hf.1 q hq).of_le (mod_cast le_top))

end CobordismGeneral.Sites
