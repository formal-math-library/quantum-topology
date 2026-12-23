/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.CircleModels
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.Topology.SumComponent

/-!
# Maps out of disjoint unions and sums of pointed closed manifolds

A map out of a disjoint union preserves orientations when it does on both pieces.  Two pointed
closed manifolds have a disjoint union, and a pointed closed manifold has a reverse.

## Main definitions

* `FieldTheoryResults.HQFTUnique.sumPointed`, `FieldTheoryResults.HQFTUnique.reversePointed`: the disjoint union and
  the reverse of pointed closed manifolds.
-/

open Set Topology HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.HQFTUnique

section Sum

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A B N : Type} [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace N] [ChartedSpace H N]

variable [IsManifold I 1 A] [IsManifold I 1 B] [IsManifold I 1 N]

/-- A differentiable map out of a disjoint union preserves orientations when both its restrictions
do. -/
theorem isPreserving_sumElim {f : A → N} {g : B → N} {o : ManifoldOrientation I A}
    {o' : ManifoldOrientation I B} {p : ManifoldOrientation I N}
    (hd : ∀ y, MDifferentiableAt I I (Sum.elim f g) y) (hf : o.IsPreserving p f)
    (hg : o'.IsPreserving p g) : (o.sum o').IsPreserving p (Sum.elim f g) := by
  rintro (a | b)
  · rw [mfderiv_sumElim_inl (hd _)]
    exact hf a
  · rw [mfderiv_sumElim_inr (hd _)]
    exact hg b

end Sum

variable {n : ℕ}

/-- The disjoint union of two pointed closed manifolds. -/
abbrev sumPointed (M N : PointedClosedManifold.{0} n) : PointedClosedManifold.{0} n where
  M := M.M ⊕ N.M
  chartedSpace := (ChartedSpace.sum : ChartedSpace (EuclideanSpace ℝ (Fin n)) (M.M ⊕ N.M))
  isManifold := (IsManifold.disjointUnion : IsManifold (𝓡 n) ∞ (M.M ⊕ N.M))
  orientation := M.orientation.sum N.orientation
  basepoints := Sum.inl '' M.basepoints ∪ Sum.inr '' N.basepoints
  existsUnique_basepoint := by
    rintro (m | m)
    · obtain ⟨p, ⟨hp, hc⟩, hu⟩ := M.existsUnique_basepoint m
      rw [connectedComponent_sumInl]
      refine ⟨Sum.inl p, ⟨Or.inl ⟨p, hp, rfl⟩, ⟨p, hc, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, q', hq', e⟩
      · obtain rfl := Sum.inl_injective e
        rw [hu q' ⟨hq, hq'⟩]
      · exact (Sum.inl_ne_inr e).elim
    · obtain ⟨p, ⟨hp, hc⟩, hu⟩ := N.existsUnique_basepoint m
      rw [connectedComponent_sumInr]
      refine ⟨Sum.inr p, ⟨Or.inr ⟨p, hp, rfl⟩, ⟨p, hc, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, q', hq', e⟩
      · exact (Sum.inr_ne_inl e).elim
      · obtain rfl := Sum.inr_injective e
        rw [hu q' ⟨hq, hq'⟩]

/-- A pointed closed manifold with the opposite orientation. -/
abbrev reversePointed (M : PointedClosedManifold.{0} n) : PointedClosedManifold.{0} n :=
  { M with orientation := M.orientation.reverse }

end FieldTheoryResults.HQFTUnique

end
