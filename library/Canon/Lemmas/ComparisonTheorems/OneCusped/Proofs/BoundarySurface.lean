/-
The boundary of a compact orientable 3-manifold is a closed orientable surface.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.BoundarySurface
import Canon.Lemmas.TopManifold.Closed

/-!
# The boundary of a compact orientable 3-manifold

The boundary of an orientable 3-manifold is an orientable surface without boundary: a collar,
attached from outside, keeps the manifold orientable and contains the product of the boundary and a
line.

## Main results

* `ComparisonTheorems.OneCusped.isClosedManifold_boundary`: the boundary of a compact orientable
  3-manifold is a closed orientable surface.
-/

open Set Topology

namespace ComparisonTheorems.OneCusped

open Canon Canon.OpenCollarExtension in
/-- **The boundary of a compact orientable 3-manifold** is a closed orientable surface. -/
theorem isClosedManifold_boundary {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) :
    TopManifold.IsClosedManifold 2 (TopManifold.boundary 3 M) ∧
      Nonempty (TopManifold.Orientation 2 (TopManifold.boundary 3 M)) := by
  have hMo := Export.isOrientableManifold_of_orientation (by norm_num) hM o
  have hX := Export.isOrientableManifold_openCollarExtension (by norm_num) hMo
  let ε : ↥(TopManifold.boundary 3 M) ≃ₜ ↥(manifoldBoundary 3 M) :=
    Homeomorph.setCongr hM.boundary_eq_other
  have := hM.t2Space
  have := hMo.1.secondCountable
  have hint : manifoldInterior 2 ↥(TopManifold.boundary 3 M) = univ := eq_univ_of_forall fun y => by
    obtain ⟨e, he⟩ := Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hMo.1 (ε y)
    exact ⟨(ε.transOpenPartialHomeomorph e).transHomeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph, he⟩
  have hB := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint
  have hB' := TopManifold.IsTopologicalManifold.ofOther hB
  have : CompactSpace (TopManifold.boundary 3 M) := isCompact_iff_compactSpace.1
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun x => hM.exists_halfSpace_chart x).isCompact
  refine ⟨TopManifold.isClosedManifold_iff_isTopologicalManifold.2 ⟨hB', inferInstance, by
      rw [hB'.boundary_eq_other, manifoldBoundary, hint, compl_univ]⟩,
    Export.nonempty_orientation_of_isOrientableManifold ?_⟩
  rcases isEmpty_or_nonempty ↥(TopManifold.boundary 3 M) with hE | hE
  · exact ⟨hB, ∅, fun x => hE.elim x, fun e he => he.elim⟩
  refine isOrientableManifold_two_of_prod_real hB ?_
  -- the open part of the collar
  let j : ↥(TopManifold.boundary 3 M) × ↥(Ioi (0 : ℝ)) → OpenCollarExtension 3 M :=
    fun p => ⟨((p.1 : M), (p.2 : ℝ)), .inr ⟨(ε p.1).2, (show (0 : ℝ) < p.2 from p.2.2).le⟩⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal), ?_⟩
    rw [show range j = {z | (0 : ℝ) < z.1.2} from ext fun z => ⟨?_, fun hz => ?_⟩]
    · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    · rintro ⟨p, rfl⟩
      exact p.2.2
    · exact ⟨(ε.symm ⟨z.1.1, (z.2.resolve_left (ne_of_gt (mem_ofPred.1 hz))).1⟩, ⟨z.1.2, hz⟩),
        rfl⟩
  exact hX.of_isOpenEmbedding (hj.comp (IsOpenEmbedding.id.prodMap
    Real.expOrderIso.toHomeomorph.isOpenEmbedding))

end ComparisonTheorems.OneCusped
