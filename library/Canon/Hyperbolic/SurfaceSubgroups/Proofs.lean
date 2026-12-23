/-
Proof of the theorem on surface subgroups and cubulation.
-/
import Canon.Hyperbolic.SurfaceSubgroups.Statements
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Existence
import Canon.Lemmas.SurfaceSubgroups.Separating

/-!
# Proof of the theorem on surface subgroups

The theorem of Kahn–Markovic on quasi-Fuchsian surface subgroups of closed hyperbolic
3-manifolds, and the cubulation of Bergeron–Wise.
-/

open scoped MatrixGroups

namespace Hyperbolic

-- With the imports of the proof the C⋆-algebra structure of `ℂ` would be found before the normed
-- field, and the type would differ from that of the statement.
attribute [local instance high] NormedField.toNormedCommRing

/-- Any two points at infinity are separated by quasi-Fuchsian surface subgroups, and the group
is cubulated.

Route: the group is lifted to a lattice in `SL(2, ℂ)` (`SurfaceSubgroups.exists_matrixGroup`). The
mixing of the frame flow (`Hyperbolic.FrameFlow.exists_exponential_mixing`) counts good pants, whose
feet are equidistributed on each axis and are matched by rational weights into glued pants with a
frame near any given one (`Hyperbolic.GoodPants.exists_gluedPants_near`). These carry a
quasi-Fuchsian surface subgroup whose limit curve separates the two points seen by that frame
(`SurfaceSubgroups.GluedPants.exists_separating_subgroup`). Separating curves cubulate by the walls
of Bergeron–Wise and Sageev's dual complex
(`SurfaceSubgroups.Walls.exists_cubulation_fundamentalGroup`).
Departures: good pants are pairs of matrices with their traces and feet, not immersed surfaces; the
matching comes from a real solution on grid cells, not from the marriage theorem; the surface
group is a stabiliser in an orbifold group of the plane, developed to a nearly isometric frame map,
in place of complex Fenchel–Nielsen coordinates and bending estimates. -/
theorem exists_separating_surfaceSubgroup_and_cubulation_proved (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (S : CompleteStructure M) :
    (∀ p q : OnePoint ℂ, p ≠ q →
      ∃ H : S.QuasiFuchsianSurfaceSubgroup,
        p ∉ limitSet H.toSubgroup ∧ q ∉ limitSet H.toSubgroup ∧
        connectedComponentIn (limitSet H.toSubgroup)ᶜ p ≠
          connectedComponentIn (limitSet H.toSubgroup)ᶜ q) ∧
    ∀ m : M, ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X)
      (_ : MulAction (FundamentalGroup M m) X),
      K.IsCATZero ∧ K.IsCubicalAction (FundamentalGroup M m) ∧
        IsCancelSMul (FundamentalGroup M m) X ∧
        CompactSpace (MulAction.orbitRel.Quotient (FundamentalGroup M m) X) :=
  SurfaceSubgroups.exists_separating_and_cubulation_of_gluedPants
    (fun _ _ _ hneg htf _ hε =>
      GoodPants.exists_gluedPants_near hneg htf hε (by norm_num : (0 : ℝ) < 1 / 100)) S

end Hyperbolic
