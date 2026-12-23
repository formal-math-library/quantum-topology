/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemExchange
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Flags

/-!
# Systems with numbered vertices and the same state sum

Patterns with identities can be exchanged in glued oriented systems without free faces keeping
the state sum, so each such system has the sum of one with numbered vertices.

## Main results

* `DefectTQFT.SurgeryHQFT.hasMove_systemSum`: the move.
* `DefectTQFT.SurgeryHQFT.exists_vertexNumbering_systemSum`: the system with numbered vertices.
-/

open Function Set StateSum
open scoped Manifold ContDiff

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
  [IsManifold (𝓡∂ 3) ∞ W] {B : Set W} (o : Manifold.Orientation (𝓡∂ 3) W) {G : Type w'} [Group G]
  (ρ : PathDegree W G) {k : Type*} [Field k] {J I₀ : Type*} [Nonempty J] [Nonempty I₀]
  {gp gn : TetWeights k J I₀} {col : G → Finset J} {st : J → J → J → Finset I₀} {d : J → k}
  {c₀ : k} (hB₀ : B = ∅) (hcol : ∀ g, (col g).Nonempty)

include hB₀ hcol in
/-- **A pattern with an identity is exchanged keeping the state sum.** -/
theorem hasMove_systemSum {P : Finset (Fin 5)} (hP : P.Nonempty) (hPc : Pᶜ.Nonempty)
    (hid : IsPatternIdentity gp gn col st d c₀ P) (v : k) :
    HasMove (fun T : TetraSystem W B =>
      T.IsGlued ∧ T.IsOriented o ∧ systemSum ρ T gp gn col st d c₀ = v) P := by
  rintro T old hpat ⟨hT, hor, hv⟩
  obtain ⟨Z, c, F, inner, T', new, outside, h⟩ := hpat.exists_patternExchange hB₀ hT hP hPc
  exact ⟨T', new, outside, h.toIsReplacement.exchange, h.isGlued, h.isOriented hpat hor,
    (systemSum_exchange h hT hP hPc hcol hid).symm.trans hv⟩

include hB₀ hcol in
/-- **A system with numbered vertices and the same state sum.** -/
theorem exists_vertexNumbering_systemSum
    (hid : ∀ P : Finset (Fin 5), Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) →
      IsPatternIdentity gp gn col st d c₀ P)
    {T : TetraSystem W B} (hT : T.IsGlued) (hor : T.IsOriented o) :
    ∃ (T' : TetraSystem W B) (N : ℕ) (num : Fin T'.card → Fin 4 → Fin N),
      T'.IsVertexNumbering num ∧ T'.IsGlued ∧ T'.IsOriented o ∧
        systemSum ρ T' gp gn col st d c₀ = systemSum ρ T gp gn col st d c₀ := by
  obtain ⟨T', N, num, ⟨h₁, h₂, h₃⟩, hnum⟩ := exists_vertexNumbering
    (Φ := fun T' : TetraSystem W B => T'.IsGlued ∧ T'.IsOriented o ∧
      systemSum ρ T' gp gn col st d c₀ = systemSum ρ T gp gn col st d c₀) hB₀
    (fun P h4 hsub => hasMove_systemSum o ρ hB₀ hcol ⟨_, h4⟩
      ⟨0, Finset.mem_compl.2 fun h0 => absurd (hsub h0) (by decide)⟩ (hid P h4 hsub) _)
    (show _ ∧ _ ∧ _ from ⟨hT, hor, rfl⟩)
  exact ⟨T', N, num, hnum, h₁, h₂, h₃⟩

end DefectTQFT.SurgeryHQFT

end
