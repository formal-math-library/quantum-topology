/-
The curves of a link diagram on a marked surface are immersed circles and intervals.
-/
import Canon.Lemmas.Checks.ImmersedDiagram.Parametrisation
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.SurfaceDiagram.LocalModels

/-!
# Link diagrams on a marked surface as immersed curves

A link diagram on a marked surface is a finite collection of closed curves and arcs immersed in the
surface, the arcs ending on its boundary.  The structure `Skein.SurfaceDiagram` records the union
of these curves by smooth local models.

* `Checks.ImmersedDiagram.isCurveDiagram_carrier`: this union is a curve diagram whose marked points
  are the points on the boundary.
* `Checks.ImmersedDiagram.exists_isImmersed_carrier`: it is the image of an immersion of finitely
  many circles and intervals that sends the ends of the intervals, and nothing else, to the
  boundary.
-/

open Set MarkedSurface Skein
open Skein.SurfaceDiagram hiding image_inter_source_eq_iff
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ImmersedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {K B : Set F} {p : F}

/-- The plane with coordinates as the complex plane. -/
def toComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

/-- The real part is the first coordinate. -/
theorem re_toComplex (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).re = x 0 := by
  simp [toComplex]

/-- The imaginary part is the second coordinate. -/
theorem im_toComplex (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).im = x 1 := by
  simp [toComplex]

/-- Where a subset is a smooth arc, it is the real line in a chart to the plane. -/
theorem planarAt_of_isArcAt (h : IsArcAt K p) : PlanarAt K p {z | z.im = 0} := by
  obtain ⟨e, -, hp, h0, hK⟩ := h
  rw [image_inter_source_eq_iff] at hK
  refine ⟨e.transHomeomorph toComplex, hp, ?_, ?_⟩
  · show toComplex (e p) = 0
    rw [h0]
    exact map_zero Complex.orthonormalBasisOneI.repr.symm
  · rw [image_inter_source_eq_iff]
    intro x hx
    rw [hK x hx]
    show _ ↔ (toComplex (e x)).im = 0
    rw [im_toComplex]
    rfl

/-- Where a subset is a smooth crossing, it is the cross in a chart to the plane. -/
theorem planarAt_of_isCrossingAt {m : Filter.Germ (nhds p) Prop} (h : IsCrossingAt K p m) :
    PlanarAt K p cross := by
  obtain ⟨e, -, hp, h0, hK, -⟩ := h
  rw [image_inter_source_eq_iff] at hK
  refine ⟨e.transHomeomorph toComplex, hp, ?_, ?_⟩
  · show toComplex (e p) = 0
    rw [h0]
    exact map_zero Complex.orthonormalBasisOneI.repr.symm
  · rw [image_inter_source_eq_iff]
    intro x hx
    rw [hK x hx]
    show _ ↔ (toComplex (e x)).re = 0 ∨ (toComplex (e x)).im = 0
    rw [re_toComplex, im_toComplex]
    rfl

/-- The real part is the second coordinate of the half-space. -/
theorem re_halfSpaceToHalfPlane (x : EuclideanHalfSpace 2) :
    (halfSpaceToHalfPlane x : ℂ).re = x.1 1 := by
  simp [halfSpaceToHalfPlane]

/-- Where a subset is an arc that ends on the boundary, it is the ray through `i` in a chart to the
half-plane. -/
theorem halfPlanarAt_of_isEndAt (h : IsEndAt K p) :
    HalfPlanarAt K p (MarkedSurface.star {Complex.I}) := by
  obtain ⟨e, -, hp, h0, hK⟩ := h
  rw [image_inter_source_eq_iff] at hK
  refine ⟨e.transHomeomorph halfSpaceToHalfPlane, hp, ?_, ?_⟩
  · show (halfSpaceToHalfPlane (e p) : ℂ) = 0
    rw [h0]
    exact Complex.ext (re_halfSpaceToHalfPlane 0) (im_halfSpaceToHalfPlane 0)
  · rw [image_inter_source_eq_iff]
    intro x hx
    rw [hK x hx]
    show (e x).1 1 = 0 ↔ (halfSpaceToHalfPlane (e x) : ℂ) ∈ MarkedSurface.star {Complex.I}
    rw [← re_halfSpaceToHalfPlane]
    constructor
    · intro h
      exact ⟨_, Finset.mem_singleton_self _, _, (halfSpaceToHalfPlane (e x)).2,
        Complex.ext (by simpa using h) (by simp)⟩
    · rintro ⟨u, hu, t, -, h⟩
      rw [h, Finset.mem_singleton.1 hu]
      simp

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves of a link diagram form a curve diagram; its marked points are the points on the
boundary of the surface. -/
theorem isCurveDiagram_carrier (D : SurfaceDiagram B) :
    IsCurveDiagram (D.carrier ∩ (𝓡∂ 2).boundary F) D.carrier where
  isCompact := D.isCompact_carrier
  unmarked p hp hpb := by
    rcases D.local_model p hp with h | h | h
    · exact Or.inl (planarAt_of_isArcAt h)
    · exact Or.inr (planarAt_of_isCrossingAt h)
    · exact absurd ⟨hp, isBoundaryPoint_of_isEndAt h⟩ hpb
  marked p hp hpb := by
    refine ⟨{Complex.I}, Finset.singleton_nonempty _, by simp, Or.inr ⟨by simp, ?_⟩⟩
    have hb := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).not_left.2 hpb.2
    rcases D.local_model p hp with h | h | h
    · exact absurd (isInteriorPoint_of_isArcAt h) hb
    · exact absurd (isInteriorPoint_of_isCrossingAt h) hb
    · exact halfPlanarAt_of_isEndAt h
  finite_marked := by
    refine (finite_setOf_isEndAt D.isCompact_carrier
      (exists_isCrossingAt_of_local_model D)).subset fun p hp => ?_
    have hb := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).not_left.2 hp.2.2
    exact ((D.local_model p hp.1).resolve_left fun h => hb (isInteriorPoint_of_isArcAt h)).elim
      (fun h => absurd (isInteriorPoint_of_isCrossingAt h) hb) id

/-- **Link diagrams as immersed curves.** The curves of a link diagram on a Hausdorff surface are
the image of an immersion of circles and intervals that sends the ends of the intervals, and nothing
else, to the boundary. -/
theorem exists_isImmersed_carrier [T2Space F] (D : SurfaceDiagram B) :
    ∃ (n m : ℕ) (φ : Curves n m → F), IsImmersed (D.carrier ∩ (𝓡∂ 2).boundary F) φ ∧
      range φ = D.carrier :=
  exists_isImmersed (isCurveDiagram_carrier D)

end Checks.ImmersedDiagram
