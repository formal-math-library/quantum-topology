/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union

/-!
# The degrees of a cut book inside a glued system

Edges of a part of a glued system with one middle have one degree, as they have in the glued
system.

## Main results

* `FieldTheoryResults.RimSystem.IsPart.deg_edge_eq`: the degrees at a middle of a part.
-/

open Function Set FieldTheoryResults.RimSystem
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem.IsPart

variable {W W₁ : Type} [TopologicalSpace W] [TopologicalSpace W₁] {B : Set W} {B₁ : Set W₁}
  {T : TetraSystem W₁ B₁} {U : TetraSystem W B} {i : C(W₁, W)} {ι : Fin T.card → Fin U.card}
  {G : Type w'} [Group G] {ρ : PathDegree W G} {ρ₁ : PathDegree W₁ G}

/-- **Edges of a part with one middle have one degree** when the larger system is glued. -/
theorem deg_edge_eq (h : IsPart T U i ι)
    (hρ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i.continuous)) (hU : U.IsGlued)
    {t t' : Fin T.card} {a b a' b' : Fin 4} (hab : a < b) (hab' : a' < b')
    (e : T.edgeCentre t a b = T.edgeCentre t' a' b') :
    ρ₁.deg (T.edge t a b) = ρ₁.deg (T.edge t' a' b') := by
  have key : ∀ t a b, ρ₁.deg (T.edge t a b) = ρ.deg (U.edge (ι t) a b) := fun t a b => by
    rw [hρ]
    refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
    show i (T.edge t a b s) = _
    rw [edge_apply, edge_apply, h.cell_eq]
  have h₁ := ρ.centreValue_eq id hU (T := U) (t := ι t) hab
  have h₂ := ρ.centreValue_eq id hU (T := U) (t := ι t') hab'
  rw [h.edgeCentre_eq, e] at h₁
  rw [h.edgeCentre_eq] at h₂
  rw [key, key]
  exact h₁.symm.trans h₂

end FieldTheoryResults.RimSystem.IsPart

end
