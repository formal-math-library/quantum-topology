/-
Proof of Thurston's classification of the hyperbolic Dehn surgeries on the figure-eight knot.
-/
import Canon.Hyperbolic.FigureEight.Statements
import Canon.Bridge.Proofs.Hyperbolic.FigureEightSurgery
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Mathlib.Topology.Instances.Shrink

/-!
# Dehn surgery on the figure-eight knot: proof
-/

noncomputable section

open scoped Manifold
open Set Topology

namespace Hyperbolic

universe u

/-- The surgeries on a figure-eight knot that have a complete hyperbolic structure are those whose
coefficients are not one of the six exceptional pairs.

Route: Thurston's, carried out on the figure-eight group. The complement of the knot is its orbit
space (`Hyperbolic.nonempty_compl_carrier_homeomorph_orbitSpace`, through the curve with the same
image and its triangulation certificate), and the surgery is a filling of the exterior of the solid
torus of the tube (`Manifold3.IsDehnSurgery.isDehnFilling_solidTorusMap`). The longitude is found on
the cusp (`Canon.UpperHalfSpace3.FigureEight.Surgery.exists_cuspFrame`), not by a symmetry that
Mostow's theorem makes an isometry. Each non-exceptional pair is the surgery invariant of some
shapes of the two tetrahedra (`Canon.UpperHalfSpace3.FigureEight.Surgery.exists_mem_strip`), which
give a developing pair (`Canon.UpperHalfSpace3.FigureEight.Surgery.exists_isDevelopedEnds`), and the
completion is the filling
(`Canon.UpperHalfSpace3.FigureEight.Surgery.isHyperbolicThreeManifold_of_isDevelopedEnds`).

Departure: where the source follows the curve of the surgery invariant round the region of shapes,
an open mapping argument finds the shapes. That the six exceptions are not hyperbolic the source
only claims, and it describes five of them by the hyperbolic foliations to which the structures
degenerate. These are not used: in a hyperbolic structure the two meridians would give matrices that
satisfy the relation of the knot group and kill the slope
(`Canon.UpperHalfSpace3.FigureEight.not_isHyperbolicThreeManifold_of_exceptional`). -/
theorem figureEight_dehnSurgery_hyperbolic_iff_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (μ l : ℤ) (hcop : IsCoprime μ l) (X : Type u) [TopologicalSpace X]
    (hX : Manifold3.IsDehnSurgery T (fun _ => μ) (fun _ => l) X) :
    Nonempty (CompleteStructure X) ↔
      (μ.natAbs, l.natAbs) ∉
        ({(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} : Set (ℕ × ℕ)) := by
  have hfill := hX.isDehnFilling_solidTorusMap hcop
  obtain ⟨j, h, hf⟩ := hfill
  have : Small.{0} X := by
    refine small_of_surjective (f := Sum.elim j (h ())) fun y => ?_
    rcases hf.union_eq_univ ▸ mem_univ y with hy | hy
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨Sum.inl x, rfl⟩
    · obtain ⟨-, x, rfl⟩ := mem_iUnion.1 hy
      exact ⟨Sum.inr x, rfl⟩
  obtain ⟨e₁⟩ := (T.isTube_solidTorusMap 0).nonempty_homeomorph_manifoldInterior
    Canon.manifoldInterior_sphereThree
  obtain ⟨e₂⟩ := nonempty_compl_carrier_homeomorph_orbitSpace hK
  have hcore : Canon.tubeCore (fun x : Canon.SolidTorus => T.solidTorusMap 0 x.swap) =
      K.carrier := by
    rw [T.tubeCore_solidTorusMap]
    exact Subset.antisymm (subset_iUnion (fun i => range (K i)) 0)
      (iUnion_subset fun i => Subsingleton.elim i 0 ▸ Subset.rfl)
  rw [nonempty_completeStructure_congr (Shrink.homeomorph.{0} X),
    ← isHyperbolicThreeManifold_iff,
    isHyperbolicThreeManifold_figureEightFilling_iff (T.isTube_solidTorusMap 0)
      hT.isSeifertFramed (e₁.symm.trans ((Homeomorph.setCongr (congrArg compl hcore)).trans e₂))
      hcop ⟨_, _, hf.map_homeomorph (Shrink.homeomorph.{0} X)⟩]
  have hne : l.natAbs = 0 → μ.natAbs = 1 := fun h0 => by
    obtain rfl := Int.natAbs_eq_zero.1 h0
    exact Int.isUnit_iff_natAbs_eq.1 (isCoprime_zero_right.1 hcop)
  have h01 : μ.natAbs = 0 → l.natAbs = 1 := fun h0 => by
    obtain rfl := Int.natAbs_eq_zero.1 h0
    exact Int.isUnit_iff_natAbs_eq.1 (isCoprime_zero_left.1 hcop)
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  omega

end Hyperbolic

end
