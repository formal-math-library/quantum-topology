/-
The map of an isotopy of the plane carries the dots along.
-/
import Canon.Bridge.Proofs.KhRTwo.Compare
import Canon.Lemmas.FloerLinks.Window.StepMaps

/-!
# Dots along isotopies of the plane

The map of an isotopy of the plane carries the dot on a plain segment to the dot on every segment to
which an inner point of it goes.

## Main results

* `KhRTwo.exists_edgeDot_of_planar`: the dots along an isotopy of the plane.
-/

noncomputable section

open Set FoamCat GlFoam
open FloerLinks.Window

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink}

/-- **The dots along an isotopy of the plane.** -/
theorem exists_edgeDot_of_planar {ψ : PlaneIsotopy}
    {σ : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings}
    {F : GradedChainMap 2 X.diagram Y.diagram 0} (hF : IsTracingMap ψ σ F)
    {e : Fin X.diagram.numEdges} (he : X.diagram.IsPlain e) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ e', Y.diagram.IsPlain e' ∧ ∃ t' ∈ Ioo (0 : ℝ) 1,
      ψ.toFun 1 (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t) =
        AffineMap.lineMap (Y.diagram.tail e') (Y.diagram.head e') t' ∧
      ∀ i x, F.toFun i (edgeDot X.diagram e i x) = edgeDot Y.diagram e' i (F.toFun i x) := by
  have hinj : Function.Injective fun t : ℝ =>
      ψ.toFun 1 (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t) :=
    (ψ.toFun 1).injective.comp (AffineMap.lineMap_injective ℝ (X.diagram.tail_ne_head e))
  obtain ⟨t, ht, hends⟩ := ((Ioo_infinite (one_pos : (0 : ℝ) < 1)).sdiff
    (((finite_range Y.diagram.tail).union (finite_range Y.diagram.head)).preimage
      hinj.injOn)).nonempty
  obtain ⟨e', he', hm⟩ := mem_iUnion₂.1 (hF.2.2.1.2.2.1.subset (mem_image_of_mem _
    (mem_iUnion₂.2 ⟨e, he, by
      rw [segment_eq_image_lineMap]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩)))
  rw [segment_eq_image_lineMap] at hm
  obtain ⟨t', ht', h⟩ := hm
  have ht'' : t' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht'.1.lt_of_ne fun h0 => hends (.inl ⟨e', ?_⟩),
      ht'.2.lt_of_ne fun h1 => hends (.inr ⟨e', ?_⟩)⟩
    · exact (AffineMap.lineMap_apply_zero _ _).symm.trans (h0 ▸ h)
    · exact (AffineMap.lineMap_apply_one _ _).symm.trans (h1 ▸ h)
  refine ⟨t, ht, e', he', t', ht'', h.symm, fun i x => funext fun r' => ?_⟩
  show F.toFun i (edgeDot X.diagram e i x) r' = pieceDot 2 Y.diagram r'.1 (.inl e') (F.toFun i x r')
  rw [toFun_apply, toFun_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ => (LinearMap.congr_fun
    ((isOutsideLinear_of_isTracingMap hF r.1 r'.1).2 _
      (mem_isotopyOutside hF.2.2.1 he he' ht ht'' h.symm)) (x r)).symm

end KhRTwo

end
