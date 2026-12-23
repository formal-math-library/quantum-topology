import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.AddCircle.Real

namespace Aliases.SpaceA

open Set

/-- The sub-basic set `{g | g([0, 1/4]) ⊆ π((-1/8, 3/8))}` of `C(ℝ, ℝ/ℤ)` (with `π : ℝ → ℝ/ℤ` the
quotient map) is open for `ContinuousMap.compactOpen`, it contains `π` itself, and `π` takes
different values at `1/4` and at `0`.
Catalogue: ht-def-mapping-space-2. -/
theorem isOpen_setOfPred_mapsTo_addCircle_value :
    (let f : C(ℝ, AddCircle (1:ℝ)) := ⟨((↑) : ℝ → AddCircle (1:ℝ)), continuous_quotient_mk'⟩
    IsOpen {g : C(ℝ, AddCircle (1:ℝ)) |
        Set.MapsTo g (Set.Icc (0:ℝ) (1/4)) ((↑) '' Set.Ioo (-1/8:ℝ) (3/8))} ∧
      f ∈ {g : C(ℝ, AddCircle (1:ℝ)) |
        Set.MapsTo g (Set.Icc (0:ℝ) (1/4)) ((↑) '' Set.Ioo (-1/8:ℝ) (3/8))} ∧
      f (1/4) ≠ f 0) := by
  intro f
  refine ⟨ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo), ?_, ?_⟩
  · intro x hx
    exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
  · change ((1/4 : ℝ) : AddCircle (1:ℝ)) ≠ ((0 : ℝ) : AddCircle (1:ℝ))
    rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      ⟨by norm_num, by norm_num⟩ ⟨le_refl 0, by norm_num⟩]
    norm_num

end Aliases.SpaceA
