import Canon.Export.Skein.MeridianAction.Statements
import Canon.Lemmas.Export.Skein.MeridianBandShift
import Canon.Lemmas.Skein.MeridianOperator.Existence

/-!
# Adding a meridian: proof

The action of the meridian of the boundary torus adds a meridian band at every position along
the knot.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Export

/- The imports of this file bring in equal instances which would be found before those of the
statements file; the local priorities restore its choice, so that the type agrees term for term. -/
attribute [local instance 0] instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat_1
  instIsManifoldOfNatWithTopENatOfMinSmoothness CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot CommCStarAlgebra.toNormedCommRing in
/-- Adjoining a meridian of a knot is a linear operation on the skein module of its complement.

Route: the standard argument, by the action of the skein algebra of the boundary torus in a
collar.  `X` is `Skein.meridianOperator`, the action of the class of the meridian; it adds a
meridian band at the position `0` by `Skein.isMeridianOperator_meridianOperator`, and at every
position `θ` by `Export.Skein.apply_mk_of_meridianBand`, which slides the band along the knot
inside the tube.  The orientation of the complement plays no
part. -/
theorem exists_meridianAction_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) K.complement)
    (ho : o.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ X : Skein.SkeinModule o R A →ₗ[R] Skein.SkeinModule o R A,
      ∀ (T : Knot.Tube K) (L U : Skein.FramedLink (𝓡 3) K.complement),
        IsMeridianAdjoined T 0 L U →
        X (Skein.SkeinModule.mk o R A L) = Skein.SkeinModule.mk o R A U := by
  refine ⟨_root_.Skein.meridianOperator K o R A, ?_⟩
  rintro T L U ⟨θ, δ, hδ, hδπ, hL, hU⟩
  exact Export.Skein.apply_mk_of_meridianBand
    (_root_.Skein.isMeridianOperator_meridianOperator o R A) T θ δ L U hδ hδπ
    (hL.mono_right (Set.iUnion_subset fun i => by rw [Subsingleton.elim i 0])) hU

end Export
