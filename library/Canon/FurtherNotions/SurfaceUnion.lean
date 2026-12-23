/-
Disjoint unions of extended surfaces with parametrised boundary.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.Lemmas.Surface.PreservesOrientation

/-!
# Disjoint unions of extended surfaces with parametrised boundary

Two extended surfaces with boundary circles are put side by side.  Their capped surfaces form the
disjoint union `BordismB.ExtendedSurface.sum` of closed extended surfaces, in which the caps of
both are kept.  A surface without boundary circles is its own capped surface, so that this one
disjoint union serves closed surfaces as well.

## Main definitions

* `FurtherNotions.surfaceSum S T`: the disjoint union of two extended surfaces with parametrised
  boundary.
-/

open BordismB Metric Set

noncomputable section

namespace FurtherNotions

/-- The **disjoint union** of two extended surfaces with parametrised boundary: the capped surfaces
side by side with the direct sum of the two Lagrangian subspaces, and the boundary circles of both
with their parametrisations, first those of `S`.

See more: standard textbooks
Convention: smooth surfaces stand for piecewise linear ones, and boundary circles are kept as the discs that cap them; the Lagrangian subspace, in the first cohomology of the capped surface, consists of the classes whose restrictions lie in the two given ones. -/
abbrev surfaceSum (S T : ParametrizedSurface) : ParametrizedSurface where
  toExtendedSurface := S.toExtendedSurface.sum T.toExtendedSurface
  index := S.index ⊕ T.index
  disc := Sum.elim (fun i => Sum.inl ∘ S.disc i) fun i => Sum.inr ∘ T.disc i
  continuousOn_disc := by
    rintro (i | i)
    · exact continuous_inl.comp_continuousOn (S.continuousOn_disc i)
    · exact continuous_inr.comp_continuousOn (T.continuousOn_disc i)
  injOn_disc := by
    rintro (i | i)
    · exact Sum.inl_injective.comp_injOn (S.injOn_disc i)
    · exact Sum.inr_injective.comp_injOn (T.injOn_disc i)
  disjoint_disc := by
    rintro (i | i) (j | j) hij <;> refine disjoint_left.2 ?_ <;>
      rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, h⟩
    · exact disjoint_left.1 (S.disjoint_disc fun e => hij (congrArg _ e)) ⟨w, hw, rfl⟩
        ⟨v, hv, Sum.inl_injective h⟩
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact disjoint_left.1 (T.disjoint_disc fun e => hij (congrArg _ e)) ⟨w, hw, rfl⟩
        ⟨v, hv, Sum.inr_injective h⟩
  preserves_disc := by
    rintro (i | i) z hz
    · exact (S.preserves_disc i z hz).inl
    · exact (T.preserves_disc i z hz).inr

end FurtherNotions
