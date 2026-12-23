/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Transport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The holonomies under homotopies

Homotopic maps have the same holonomies when the closing paths differ by the tracks of a
homotopy.

## Main results

* `FurtherProofs.HQFTComparison.holonomy_eq_of_homotopy`: holonomies under homotopic maps.
-/

open DefectTQFT.SurgeryHQFT HQFT.StateSum

universe w' v'

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {W : Type} [TopologicalSpace W]

/-- Homotopic maps have the same holonomies when the closing paths differ by the tracks. -/
theorem holonomy_eq_of_homotopy {g g' : C(W, X)} (H : g.Homotopy g') {a b : W}
    {γa : Path (g a) x} {γb : Path (g b) x} {γa' : Path (g' a) x} {γb' : Path (g' b) x}
    (ha : γa.Homotopic ((H.evalAt a).trans γa')) (hb : γb.Homotopic ((H.evalAt b).trans γb'))
    (p : Path a b) : holonomy φ g γa γb p = holonomy φ g' γa' γb' p := by
  rw [holonomy_congr φ g ha hb (Path.Homotopic.refl p), holonomy, holonomy]
  refine congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))
  have key := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at key ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (p.map _)), key]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (H.evalAt a))),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Homotopic maps give one degree of paths when the closing paths differ by the tracks. -/
theorem holonomyDegree_eq_of_homotopy {g g' : C(W, X)} (H : g.Homotopy g')
    (η : ∀ p, Path (g p) x) (η' : ∀ p, Path (g' p) x)
    (hη : ∀ p, (η p).Homotopic ((H.evalAt p).trans (η' p))) :
    holonomyDegree φ g η = holonomyDegree φ g' η' := by
  unfold holonomyDegree
  congr 1
  funext a b p
  exact holonomy_eq_of_homotopy H (hη a) (hη b) p

end FurtherProofs.HQFTComparison

end
