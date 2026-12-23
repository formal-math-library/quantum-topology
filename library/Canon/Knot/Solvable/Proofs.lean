/-
The solvable filtration of the knot concordance group: the proof.
-/
import Canon.Bridge.Proofs.Knot.Solvable.SpliceSolution
import Canon.Knot.Solvable.Statements
import Canon.Lemmas.Knot.ConcordanceGroup
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.MirrorReverse
import Canon.Lemmas.Knot.Solvable.SumSplice
import Canon.Lemmas.Knot.Solvable.Unknot

/-!
# The solvable filtration of the knot concordance group: proof

A concordance gives a homology cobordism between the zero surgeries, and gluing it onto a solution
gives a solution.  The zero surgery on a connected sum is the splice of the two zero surgeries, and
two solutions glued along solid tori in their boundaries give a solution for the splice.  The
unknot is solvable at every level and the mirror image with reversed orientation has the solutions
of the knot, so the classes of the solvable knots of a level form a subgroup of the concordance
group.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

variable {m : ℕ} {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Two knots solvable at a level have a connected sum that is solvable at that level. -/
theorem IsSolvable.exists_connectedSum (hK : IsSolvable m K) (hJ : IsSolvable m J) :
    ∃ L, IsSphereConnectedSum K J L ∧ IsSolvable m L := by
  obtain ⟨L, L₁, L₂, i₁, i₂, hs, T, T₁, T₂, M, M₁, M₂, tM, _, _, hT, hT₁, hT₂, hM, hM₁, hM₂,
    z₁, z₂, c₁, c₂, a₁, a₂, hc₁, hc₂, hC₁, hC₂, hz₁, hz₂, hH₁, hH₂, ha₁, ha₂, hcov, hmeet⟩ :=
    exists_sum_splice K J
  obtain ⟨W₁, _, f₁, hf₁⟩ := (hK.of_concordant i₁.concordant).exists_isSolution hT₁ hM₁
  obtain ⟨W₂, _, f₂, hf₂⟩ := (hJ.of_concordant i₂.concordant).exists_isSolution hT₂ hM₂
  obtain ⟨W, tW, i, hi⟩ :=
    hf₁.exists_of_splice hf₂ hz₁ hz₂ hH₁ hH₂ ha₁ ha₂ hc₁ hc₂ hC₁ hC₂ hcov hmeet
  exact ⟨L, hs, T, M, tM, W, tW, i, hT, hM, hi⟩

/-- **The solvable filtration** (Cochran, Orr and Teichner).

Route: the invariance under concordance is Remark 1 after the definition of solvability in Cochran,
Orr and Teichner, proved as in their remark on homology cobordisms by gluing: the concordance gives
the homology cobordism (`Knot.Concordant.exists_homologyCobordism`), glued by
`TopManifold.IsSolution.exists_of_cobordism`; that the zero surgery does not depend on the tube is
`Knot.Tube.nonempty_homeomorph_of_isZeroFramed`. The nesting is their Remark 3, here
`Knot.IsSolvable.of_succ`, immediate as the surfaces are asked to lie at smaller depths. The
existence of the concordance group is `Knot.exists_isConcordanceGroup`. Departures: the sources call
the classes a subgroup without proof; we prove it: the unknot is solvable by the solution S¹ × D³
(`Knot.isSolvable_unknot_toSphere`), the mirror image with reversed orientation has the same
solutions (`Knot.IsSolvable.mirror_reverse`), and the zero surgery on a connected sum is the splice
of the two zero surgeries along meridians (`Knot.exists_sum_splice`), for which two solutions glued
along solid tori in their boundaries give a solution (`TopManifold.IsSolution.exists_of_splice`). -/
theorem exists_solvable_filtration_proved :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsSolvable m K → Concordant K J → IsSolvable m J) ∧
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c ∧ ∃ F : ℕ → AddSubgroup G,
      (∀ m, (F m : Set G) = c '' {K | IsSolvable m K}) ∧
        ∀ m, F (m + 1) ≤ F m := by
  refine ⟨fun m K J => IsSolvable.of_concordant, ?_⟩
  obtain ⟨G, inst, c, hc⟩ := exists_isConcordanceGroup
  refine ⟨G, inst, c, hc, fun m =>
    { carrier := c '' {K | IsSolvable m K}
      zero_mem' := ⟨_, isSolvable_unknot_toSphere m, hc.map_unknot⟩
      add_mem' := ?_
      neg_mem' := ?_ }, fun m => rfl, fun m x hx => ?_⟩
  · rintro _ _ ⟨K, hK, rfl⟩ ⟨J, hJ, rfl⟩
    obtain ⟨L, hs, hL⟩ := hK.exists_connectedSum hJ
    exact ⟨L, hL, hc.map_connectedSum _ _ _ hs⟩
  · rintro _ ⟨K, hK, rfl⟩
    obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
    exact ⟨_, (hK.of_concordant hk.concordant).mirror_reverse,
      (hc.map_mirror_reverse k).trans (congrArg _ (hc.map_eq_of_isotopic hk).symm)⟩
  · obtain ⟨K, hK, rfl⟩ := hx
    exact ⟨K, hK.of_succ, rfl⟩

end Knot

end
