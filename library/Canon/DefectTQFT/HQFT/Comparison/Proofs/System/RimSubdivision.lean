/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimMoves
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeSubdivision

/-!
# A system with a simplicial rim has the sums of a triangulation

The moves with identities keep the free faces and the state sums with all functionals of the
values on the boundary.  Two relative rounds of them turn a glued oriented system whose free
faces form a simplicial complex into the system of a triangulation.

## Main results

* `FieldTheoryResults.RimSystem.exists_triangulation_systemSumWith`: the triangulation.
-/

open Function Set StateSum
open scoped Manifold ContDiff

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W] {B : Set W}
  (o : Manifold.Orientation (𝓡∂ 3) W) {G : Type w'} [Group G] (ρ : PathDegree W G) {k : Type*}
  [Field k] {J I₀ : Type*} [Nonempty J] [Nonempty I₀] {gp gn : TetWeights k J I₀}
  {col : G → Finset J} {st : J → J → J → Finset I₀} {d : J → k} {c₀ : k}
  (hB : B = (𝓡∂ 3).boundary W) (hcol : ∀ g, (col g).Nonempty) {T : TetraSystem W B} {r : W → ℕ}

include hB hcol in
/-- **A system with a simplicial rim has the sums of a triangulation**, with every functional of
the values on the boundary; the free faces stay and their vertices keep their order. -/
theorem exists_triangulation_systemSumWith
    (hrim : Orbifold.IsSimplicialRim (Orbifold.freeFaces T) r)
    (hid : ∀ P : Finset (Fin 5), Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) →
      IsPatternIdentity gp gn col st d c₀ P) (hT : T.IsGlued) (hor : T.IsOriented o) :
    ∃ (T' : TetraSystem W B) (S : TriangulationB W) (σ : Fin T'.card ≃ S.Simplex 3),
      T'.IsGlued ∧ T'.IsOriented o ∧ Orbifold.freeFaces T' = Orbifold.freeFaces T ∧
      (∀ Φ, IsRimFunctional B Φ → systemSumWith ρ T' gp gn col st d c₀ Φ =
        systemSumWith ρ T gp gn col st d c₀ Φ) ∧
      (∀ t, (σ t).toSingular = T'.cell t) ∧ (∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) ∧
      (∀ t (P : Finset (Fin 4)), P.Nonempty →
        (∀ p ∈ P, ∃ a, T'.mate a = none ∧
          ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) →
        ∃ a, T'.mate a = none ∧
          ∀ p ∈ P, ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) ∧
      ∀ a b, T'.mate a = none → T'.mate b = none → ∀ i j,
        r (Orbifold.faceMapping T' a (stdSimplex.vertex i)) <
            r (Orbifold.faceMapping T' b (stdSimplex.vertex j)) →
          (σ a.1).vertex (a.2.succAbove i) < (σ b.1).vertex (b.2.succAbove j) := by
  obtain ⟨T', S, σ, ⟨h₁, h₂, h₃, h₄⟩, hσ, hcover, hfull, hord⟩ :=
    Orbifold.exists_triangulation_rel hrim
      (Φ := fun T₁ : TetraSystem W B => T₁.IsGlued ∧ T₁.IsOriented o ∧
        Orbifold.freeFaces T₁ = Orbifold.freeFaces T ∧ ∀ Φ, IsRimFunctional B Φ →
          systemSumWith ρ T₁ gp gn col st d c₀ Φ = systemSumWith ρ T gp gn col st d c₀ Φ)
      (fun _ h => h.2.2.1) (fun _ h => h.1)
      (fun P h4 hsub => hasMove_systemSumWith o ρ hB hcol ⟨_, h4⟩
        ⟨0, Finset.mem_compl.2 fun h0 => absurd (hsub h0) (by decide)⟩ (hid P h4 hsub) T)
      ⟨hT, hor, rfl, fun _ _ => rfl⟩
  exact ⟨T', S, σ, h₁, h₂, h₃, h₄, hσ, hcover, hfull, hord⟩

end FieldTheoryResults.RimSystem

end
