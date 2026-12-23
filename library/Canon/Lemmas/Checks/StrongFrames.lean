/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.UnitaryLimit

/-!
# The frames carry the quotient of the strong topology

The topology of the frames of the algebra of compact operators, that of the convergence in norm at
each compact operator, is the quotient of the strong topology of the unitary group: the frames are
the projective unitary group as a topological group.

## Main results

* `Checks.StrongFrames.isQuotientMap_act`: the quotient map.
-/

open Filter KTheory
open scoped Topology

noncomputable section

namespace Checks.StrongFrames

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The strong topology of the unitary operators, that of the convergence at each vector. -/
abbrev strongTopology : TopologicalSpace (unitary (H →L[ℂ] H)) :=
  .induced (fun u (x : H) => (u : H →L[ℂ] H) x) Pi.topologicalSpace

variable {H}

/-- The unitary operators converge strongly when they converge at each vector. -/
theorem tendsto_strong_iff {ι : Type*} {l : Filter ι} {u : ι → unitary (H →L[ℂ] H)}
    {v : unitary (H →L[ℂ] H)} :
    Tendsto u l (@nhds _ (strongTopology H) v) ↔
      ∀ x, Tendsto (fun i => (u i : H →L[ℂ] H) x) l (𝓝 ((v : H →L[ℂ] H) x)) := by
  rw [strongTopology, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

/-- Conjugation by a unitary operator is strongly continuous in the operator. -/
theorem continuous_act : @Continuous _ _ (strongTopology H) _
    fun u : unitary (H →L[ℂ] H) => (Frame.one : Frame H).act u := by
  let _ := strongTopology H
  refine Frame.continuous_iff_apply.2 fun K hK => continuous_star_mul_mul
    (U := fun u : unitary (H →L[ℂ] H) => u) (fun v => continuous_iff_continuousAt.2 fun u => ?_) hK
  exact tendsto_star_apply (tendsto_strong_iff.1 tendsto_id) v

/-- **The frames carry the quotient topology of the strong topology of the unitary group.** -/
theorem isQuotientMap_act [Nontrivial H] :
    @Topology.IsQuotientMap _ _ (strongTopology H) _ fun u : unitary (H →L[ℂ] H) =>
      (Frame.one : Frame H).act u := by
  let _ := strongTopology H
  refine Topology.isQuotientMap_iff_isClosed.2 ⟨Frame.exists_act_eq _, fun C =>
    ⟨fun h => h.preimage continuous_act, fun h => isClosed_iff_ultrafilter.2 fun ψ l hl hC => ?_⟩⟩
  choose u hu using Frame.exists_act_eq (Frame.one : Frame H)
  obtain ⟨v, ⟨a, ha⟩, hv⟩ := exists_tendsto_apply l (u := u) (u₀ := u ψ) fun T hT => by
    have h1 := ((Frame.continuous_apply hT).tendsto ψ).mono_left hl
    refine (h1.congr fun φ => ?_).trans (le_of_eq ?_)
    · exact (congrArg (fun φ : Frame H => φ.1 T) (hu φ)).symm
    · exact congrArg (fun φ : Frame H => 𝓝 (φ.1 T)) (hu ψ).symm
  have hmem : v ∈ (fun u : unitary (H →L[ℂ] H) => (Frame.one : Frame H).act u) ⁻¹' C :=
    h.mem_of_tendsto (tendsto_strong_iff.2 hv) (mem_of_superset hC fun φ hφ =>
      show (Frame.one : Frame H).act (u φ) ∈ C from (hu φ).symm ▸ hφ)
  have he : (Frame.one : Frame H).act v = ψ := (Subtype.ext (funext fun T =>
    star_mul_mul_eq_of_eq_smul ha _)).trans (hu ψ)
  exact he ▸ hmem

end Checks.StrongFrames
