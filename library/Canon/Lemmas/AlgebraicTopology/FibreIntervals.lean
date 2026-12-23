/-
Maps whose fibres are intervals.
-/
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UnitInterval

/-!
# Maps whose fibres are intervals

A map of a compact space to a Hausdorff space whose fibres are carried by a real function onto
intervals that end at `0` is a homotopy equivalence: the function and the map embed the space in
the product, where the fibres shrink linearly to their ends.

## Main results

* `AlgebraicTopology.nonempty_homotopyEquiv_of_fibre_intervals`
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

open Topology

/-- A map of a compact space whose fibres are intervals that end at the value `0` of a function is a
homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_fibre_intervals {C S : Type} [TopologicalSpace C]
    [CompactSpace C] [TopologicalSpace S] [T2Space S] (Φ : C(C, ℝ)) (g : C(C, S))
    (hinj : Injective fun z => (Φ z, g z)) (hle : ∀ z, Φ z ≤ 0)
    (hup : ∀ z φ, Φ z ≤ φ → φ ≤ 0 → ∃ z', g z' = g z ∧ Φ z' = φ)
    (hsurj : ∀ y, ∃ z, Φ z = 0 ∧ g z = y) : Nonempty (ContinuousMap.HomotopyEquiv C S) := by
  set j : C → ℝ × S := fun z => (Φ z, g z)
  have hj : IsClosedEmbedding j := (Φ.continuous.prodMk g.continuous).isClosedEmbedding hinj
  let e : C ≃ₜ range j := hj.isEmbedding.toHomeomorph
  have he : ∀ z, ((e z : range j) : ℝ × S) = j z := fun _ => rfl
  have h0 : ∀ y, ((0 : ℝ), y) ∈ range j := fun y => by
    obtain ⟨z, hz, hy⟩ := hsurj y
    exact ⟨z, Prod.ext hz hy⟩
  have hmem : ∀ q : I × C, ((1 - (q.1 : ℝ)) * Φ q.2, g q.2) ∈ range j := fun q => by
    obtain ⟨z', hg, hΦ⟩ := hup q.2 ((1 - (q.1 : ℝ)) * Φ q.2)
      (by nlinarith [q.1.2.1, hle q.2])
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 q.1.2.2) (hle q.2))
    exact ⟨z', Prod.ext hΦ hg⟩
  let inv : C(S, C) := ⟨fun y => e.symm ⟨(0, y), h0 y⟩,
    e.symm.continuous.comp ((continuous_const.prodMk continuous_id).subtype_mk _)⟩
  have hinv : g.comp inv = ContinuousMap.id S := ContinuousMap.ext fun y =>
    congrArg (fun q : range j => (q : ℝ × S).2) (e.apply_symm_apply ⟨(0, y), h0 y⟩)
  refine ⟨⟨g, inv, ⟨(?_ : (ContinuousMap.id C).Homotopy (inv.comp g)).symm⟩, by rw [hinv]⟩⟩
  exact {
    toFun := fun q => e.symm ⟨((1 - (q.1 : ℝ)) * Φ q.2, g q.2), hmem q⟩
    continuous_toFun := e.symm.continuous.comp ((((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul (Φ.continuous.comp continuous_snd)).prodMk
      (g.continuous.comp continuous_snd)).subtype_mk _)
    map_zero_left := fun z => e.injective (by simp [he, j, Subtype.ext_iff])
    map_one_left := fun z => congrArg e.symm (Subtype.ext (by simp)) }

end AlgebraicTopology

end
