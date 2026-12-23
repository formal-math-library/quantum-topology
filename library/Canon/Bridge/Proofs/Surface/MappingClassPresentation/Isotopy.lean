/-
Isotopies of closed manifolds preserve orientation.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Surface.Homeotopy

/-!
# Isotopies in the group of orientation-preserving homeomorphisms

On a manifold without boundary every stage of an isotopy from the identity preserves
every orientation, so an isotopy through all homeomorphisms to the identity is one through the
orientation-preserving homeomorphisms.

## Main results

* `Manifold.Orientation.homeomorphPreserves_of_family`
* `Surface.isotopicThrough_homeoGroup_of_top`
-/

open Set Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {o : Manifold.Orientation (𝓡 n) M}

namespace Surface

/-- On a manifold without boundary a homeomorphism preserving the orientation is in the group of
orientation-preserving homeomorphisms. -/
theorem mem_homeoGroup_empty {f : M ≃ₜ M} (hf : o.HomeomorphPreserves o f) :
    f ∈ homeoGroup o (∅ : Set M) :=
  ⟨hf, fun _ hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim, image_empty _⟩

end Surface

namespace Manifold.Orientation

/-- The end of an isotopy from the identity of a manifold without boundary preserves every
orientation. -/
theorem homeomorphPreserves_of_family [T2Space M]
    {F : I → M ≃ₜ M} (hF : Continuous fun p : I × M => F p.1 p.2) (hF0 : F 0 = 1) :
    o.HomeomorphPreserves o (F 1) :=
  Surface.homeomorphPreserves_of_isotopy hF hF0
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1

end Manifold.Orientation

namespace Surface

/-- Homeomorphisms isotopic to the identity through all homeomorphisms are isotopic to it
through the orientation-preserving ones. -/
theorem isotopicThrough_homeoGroup_of_top [T2Space M]
    {f : M ≃ₜ M} (h : Homeomorph.IsotopicThrough ⊤ f 1) :
    Homeomorph.IsotopicThrough (homeoGroup o (∅ : Set M)) f 1 := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
  choose F _ hF using hK
  have hc : Continuous fun p : I × M => F p.1 p.2 := by simpa only [hF] using K.continuous
  have h0 : F 0 = 1 := Homeomorph.ext fun y => (hF 0 y).trans (hK0 y)
  refine (Homeomorph.isotopicThrough_iff.2 ⟨K, hK0, hK1, fun t => ⟨F t, ?_, hF t⟩⟩).symm
  have h1 := Manifold.Orientation.homeomorphPreserves_of_family (o := o)
    (F := fun s => F (s * t)) (hc.comp (((continuous_fst).mul continuous_const).prodMk
      continuous_snd)) (by simpa using h0)
  exact mem_homeoGroup_empty (by simpa using h1)

end Surface
