/-
Tests for plane diagrams of links of the 3-sphere.
-/
import Canon.Diagram.SphereProjection
import Canon.Diagram.Projection.Sanity
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrefoilChiral

/-!
# Tests for `Diagram.PlaneDiagram.IsDiagramOfSphere`

* Examples: the round circle and the figure eight are diagrams of the unknot of the sphere; a
  diagram of a link of `ℝ³` is a diagram of its image in the sphere; the round circle is a diagram
  of a great circle through the pole, a knot that is not the image of a knot of `ℝ³`; every link
  of the sphere has a diagram and every diagram is a diagram of a link of the sphere; the curve
  with three crossings under the left trefoil is a diagram of the left trefoil of the sphere.
* Non-examples: the round circle is not a diagram of the left trefoil of the sphere; the diagram
  of the left trefoil is not a diagram of the right trefoil of the sphere, nor its mirror image a
  diagram of the left trefoil: the orientation of the sphere matters; two disjoint circles are
  not a diagram of the Hopf link of the sphere.
* Properties: the links of the sphere with a given diagram form exactly one class of unoriented
  links; the directions and the numbering of the components play no role, neither those of the
  diagram nor those of the link: the reversed diagram of a knot is a diagram of the same knot,
  and a diagram of the Hopf link with one component reversed is a diagram of the Hopf link; the
  point at infinity may be any point of the sphere; an oriented code that is a diagram of a link
  of the sphere (`Diagram.PD.IsDiagramOfSphere`) is the code of one of its plane diagrams.
* The source's form: `D` is a diagram of `K` exactly if an isotopy of the sphere moves `K` onto a
  link whose set of points is the image, under the inverse stereographic projection, of the set
  of points of a link of `ℝ³` with the diagram `D`.
-/

namespace Diagram

namespace SphereProjectionSanity

open scoped Manifold
open Metric PlaneDiagram

variable {n : ℕ}

/-- Isotopic links are equal as unoriented links. -/
lemma unorientedEquivalent_of_isotopic {M : Type*} [TopologicalSpace M]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [ChartedSpace H M] {L L' : Knot.Link J M n}
    (h : L.IsotopicB L') : L.UnorientedEquivalent L' :=
  h.equivalent.unorientedEquivalent

/-! ### Examples -/

/-- A diagram of a link of `ℝ³` is a diagram of its image in the sphere. -/
theorem isDiagramOfSphere_toSphere {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsDiagramOf L) :
    D.IsDiagramOfSphere L.toSphere :=
  ⟨L, h, Knot.Link.UnorientedEquivalent.refl _⟩

/-- The round circle is a diagram of the unknot of the sphere. -/
theorem roundPlane_isDiagramOfSphere_unknot :
    Example.roundPlane.IsDiagramOfSphere Knot.unknot.toSphere :=
  isDiagramOfSphere_toSphere roundPlane_isDiagramOf_unknot

/-- The figure eight is a diagram of the unknot of the sphere as well. -/
theorem kinkPlane_isDiagramOfSphere_unknot :
    Example.kinkPlane.IsDiagramOfSphere Knot.unknot.toSphere :=
  isDiagramOfSphere_toSphere kinkPlane_isDiagramOf_unknot

/-- The point at infinity may lie on the knot: the round circle is a diagram of the great circle
`t ↦ (0, 0, sin t, cos t)` through the pole `(0, 0, 0, 1)`, although this knot is not the image
of a knot of `ℝ³` under the inverse stereographic projection. -/
theorem roundPlane_isDiagramOfSphere_poleCircle :
    Example.roundPlane.IsDiagramOfSphere Knot.Link.poleCircle ∧
      ∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.toSphere ≠ Knot.Link.poleCircle :=
  ⟨⟨Knot.unknot, roundPlane_isDiagramOf_unknot,
      unorientedEquivalent_of_isotopic Knot.Link.poleCircle_isotopic_unknot_toSphere.symm⟩,
    Knot.Link.toSphere_ne_poleCircle⟩

/-- Every link of the sphere has a diagram. -/
theorem exists_isDiagramOfSphere
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ D : PlaneDiagram n, D.IsDiagramOfSphere K := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨D, hD⟩ := link_exists_isDiagramOf L
  exact ⟨D, L, hD, unorientedEquivalent_of_isotopic hL.symm⟩

/-- Every plane diagram is a diagram of a link of the sphere. -/
theorem isDiagramOfSphere_exists (D : PlaneDiagram n) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      D.IsDiagramOfSphere K := by
  obtain ⟨L, hL⟩ := isDiagramOf_exists D
  exact ⟨L.toSphere, isDiagramOfSphere_toSphere hL⟩

/-! ### Properties -/

/-- Two links of the sphere with a common diagram are the same unoriented link. -/
theorem isDiagramOfSphere_unorientedEquivalent {D : PlaneDiagram n}
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : D.IsDiagramOfSphere K) (h' : D.IsDiagramOfSphere K') : K.UnorientedEquivalent K' := by
  obtain ⟨L, hL, hK⟩ := h
  obtain ⟨L', hL', hK'⟩ := h'
  exact hK.symm.trans
    ((unorientedEquivalent_of_isotopic (isDiagramOf_isotopic hL hL').toSphere).trans hK')

/-- Links of the sphere that are the same unoriented link have the same diagrams. -/
theorem isDiagramOfSphere_congr {D : PlaneDiagram n}
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K.UnorientedEquivalent K') : D.IsDiagramOfSphere K ↔ D.IsDiagramOfSphere K' :=
  ⟨fun ⟨L, hL, h⟩ => ⟨L, hL, h.trans hK⟩, fun ⟨L, hL, h⟩ => ⟨L, hL, h.trans hK.symm⟩⟩

/-- The links of the sphere with the diagram `D` are the links that are, as unoriented links, the
image of a link of `ℝ³` with the diagram `D`: one class. -/
theorem isDiagramOfSphere_iff_unorientedEquivalent {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : D.IsDiagramOf L)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    D.IsDiagramOfSphere K ↔ L.toSphere.UnorientedEquivalent K :=
  ⟨fun h => isDiagramOfSphere_unorientedEquivalent (isDiagramOfSphere_toSphere hL) h,
    fun h => ⟨L, hL, h⟩⟩

/-- For a link `L` of `ℝ³` the diagrams of its image in the sphere are the diagrams of the links
of `ℝ³` that are the unoriented link `L`: passing to the sphere neither adds nor removes
diagrams. -/
theorem isDiagramOfSphere_toSphere_iff {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    D.IsDiagramOfSphere L.toSphere ↔
      ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        D.IsDiagramOf L' ∧ L'.UnorientedEquivalent L :=
  ⟨fun ⟨L', hL', h⟩ => ⟨L', hL', Knot.Link.unorientedEquivalent_toSphere_iff.1 h⟩,
    fun ⟨L', hL', h⟩ => ⟨L', hL', Knot.Link.unorientedEquivalent_toSphere_iff.2 h⟩⟩

/-- For a knot `L` of `ℝ³` isotopic to its reverse, the knots of the sphere that are the
unoriented knot `L.toSphere` are the knots isotopic to `L.toSphere`. -/
lemma unorientedEquivalent_toSphere_iff_of_isotopic_reverse
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : L.IsotopicB L.reverse)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    L.toSphere.UnorientedEquivalent K ↔ K.IsotopicB L.toSphere := by
  have hr : L.toSphere.IsotopicB L.toSphere.reverse := by
    have h := hL.toSphere
    rwa [Knot.Link.reverse, Knot.Link.toSphere_reorient] at h
  rw [Knot.Link.unorientedEquivalent_iff]
  exact ⟨fun h => h.elim (fun h => h.symm) fun h => (hr.trans h).symm, fun h => Or.inl h.symm⟩

/-- A knot of the sphere has the round circle as a diagram exactly if it is isotopic to the
unknot. -/
theorem roundPlane_isDiagramOfSphere_iff
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Example.roundPlane.IsDiagramOfSphere K ↔ K.IsotopicB Knot.unknot.toSphere :=
  (isDiagramOfSphere_iff_unorientedEquivalent roundPlane_isDiagramOf_unknot).trans
    (unorientedEquivalent_toSphere_iff_of_isotopic_reverse Knot.unknot_isotopic_reverse)

/-- The directions of the components play no role.  A diagram with some of its components run
through backwards is a diagram of the same links of the sphere, and a link of the sphere with
some of its components reversed has the same diagrams.  For a knot: the reversed diagram is a
diagram of the knot, whether the knot is isotopic to its reverse or not. -/
theorem isDiagramOfSphere_reorient_iff (D : PlaneDiagram n)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ε : Fin n → Bool) :
    ((D.reorient ε).IsDiagramOfSphere K ↔ D.IsDiagramOfSphere K) ∧
      (D.IsDiagramOfSphere (K.reorient ε) ↔ D.IsDiagramOfSphere K) := by
  have key : ∀ (D' : PlaneDiagram n), D'.IsDiagramOfSphere K →
      (D'.reorient ε).IsDiagramOfSphere K := by
    rintro D' ⟨L, hL, hK⟩
    exact ⟨L.reorient ε, hL.reorient ε, (Knot.Link.unorientedEquivalent_toSphere_iff.2
      (Knot.Link.unorientedEquivalent_reorient L ε).symm).trans hK⟩
  refine ⟨⟨fun h => ?_, key D⟩,
    isDiagramOfSphere_congr (Knot.Link.unorientedEquivalent_reorient K ε).symm⟩
  have h' := key _ h
  rwa [PlaneDiagram.reorient_reorient] at h'

/-- The numbering of the components plays no role either: a diagram with its components
relabelled is a diagram of the same links of the sphere, and a link with its components
relabelled has the same diagrams. -/
theorem isDiagramOfSphere_reindex_iff (D : PlaneDiagram n)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (σ : Equiv.Perm (Fin n)) :
    ((D.reindex σ).IsDiagramOfSphere K ↔ D.IsDiagramOfSphere K) ∧
      (D.IsDiagramOfSphere (K.reindex σ) ↔ D.IsDiagramOfSphere K) := by
  have hre : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      (L : Knot.Link (𝓡 3) M n) (τ : Equiv.Perm (Fin n)), L.UnorientedEquivalent (L.reindex τ) :=
    fun L τ => ⟨τ, fun _ => false, Knot.Link.IsotopicB.refl _⟩
  have key : ∀ (D' : PlaneDiagram n) (τ : Equiv.Perm (Fin n)), D'.IsDiagramOfSphere K →
      (D'.reindex τ).IsDiagramOfSphere K := by
    rintro D' τ ⟨L, hL, hK⟩
    exact ⟨L.reindex τ, hL.reindex τ, (Knot.Link.unorientedEquivalent_toSphere_iff.2
      (hre L τ).symm).trans hK⟩
  refine ⟨⟨fun h => ?_, key D σ⟩, isDiagramOfSphere_congr (hre K σ).symm⟩
  have h' := key _ σ⁻¹ h
  rwa [PlaneDiagram.reindex_reindex, mul_inv_cancel, PlaneDiagram.reindex_one] at h'

/-- The point at infinity may be any point `p` of the sphere.  Some linear isometry `B` of `ℝ⁴`
carries the pole `(0, 0, 0, 1)` to `p`, so that `B` after the inverse stereographic projection
maps `ℝ³` onto the complement of `p`, and `D` is a diagram of `K` exactly if `K` is, as an
unoriented link, the image under this map of a link of `ℝ³` with the diagram `D`. -/
theorem isDiagramOfSphere_iff_of_pole (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    ∃ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      B (EuclideanSpace.single 3 1) = p ∧
        ∀ (m : ℕ) (D : PlaneDiagram m)
          (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
          D.IsDiagramOfSphere K ↔
            ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
              (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
              D.IsDiagramOf L ∧
                (∀ i t, (K' i t : EuclideanSpace ℝ (Fin 4)) = B (Knot.stereoInv (L i t))) ∧
                K'.UnorientedEquivalent K := by
  obtain ⟨B, hB, h⟩ := Knot.Link.exists_isometry_pole_forall_isotopic p hp
  refine ⟨B, hB, fun m D K => ⟨?_, ?_⟩⟩
  · rintro ⟨L, hL, hK⟩
    obtain ⟨K', hK', hi⟩ := h m L.toSphere
    exact ⟨L, K', hL, hK', (unorientedEquivalent_of_isotopic hi).trans hK⟩
  · rintro ⟨L, K', hL, hK', hK⟩
    obtain ⟨K'', hK'', hi⟩ := h m L.toSphere
    have he : K' = K'' :=
      Knot.Link.ext fun i t => Subtype.ext ((hK' i t).trans (hK'' i t).symm)
    exact ⟨L, hL, (unorientedEquivalent_of_isotopic (he ▸ hi).symm).trans hK⟩

/-! ### Non-examples, and the orientation -/

/-- The round circle is not a diagram of the left trefoil of the sphere. -/
theorem not_roundPlane_isDiagramOfSphere_leftTrefoil :
    ¬ Example.roundPlane.IsDiagramOfSphere Knot.leftTrefoil.toSphere := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot
    (Knot.Link.isotopic_of_isotopic_toSphere ((roundPlane_isDiagramOfSphere_iff _).1 h))

/-- The curve with three crossings under the left trefoil is a diagram of the left trefoil of the
sphere, and not of the right trefoil, its mirror image: the orientation of the sphere is kept. -/
theorem trefoilPlane_isDiagramOfSphere :
    Example.trefoilPlane.IsDiagramOfSphere Knot.leftTrefoil.toSphere ∧
      ¬ Example.trefoilPlane.IsDiagramOfSphere Knot.rightTrefoil.toSphere := by
  have hd : Example.trefoilPlane.IsDiagramOf Knot.leftTrefoil :=
    (trefoilPlane_isDiagramOf_iff _).2 (Knot.Link.IsotopicB.refl _)
  refine ⟨isDiagramOfSphere_toSphere hd, fun h => ?_⟩
  exact Knot.not_isotopic_toSphere_leftTrefoil_rightTrefoil
    ((unorientedEquivalent_toSphere_iff_of_isotopic_reverse Knot.leftTrefoil_isotopic_reverse).1
      ((isDiagramOfSphere_iff_unorientedEquivalent hd).1 h)).symm

/-- The mirror image of the diagram of the left trefoil is a diagram of the right trefoil of the
sphere, and not of the left trefoil. -/
theorem mirror_trefoilPlane_isDiagramOfSphere :
    Example.trefoilPlane.mirror.IsDiagramOfSphere Knot.rightTrefoil.toSphere ∧
      ¬ Example.trefoilPlane.mirror.IsDiagramOfSphere Knot.leftTrefoil.toSphere := by
  have hr := mirror_trefoilPlane_isDiagramOf_rightTrefoil.1
  refine ⟨isDiagramOfSphere_toSphere hr, fun h => ?_⟩
  exact Knot.not_isotopic_toSphere_leftTrefoil_rightTrefoil
    ((unorientedEquivalent_toSphere_iff_of_isotopic_reverse Knot.rightTrefoil_isotopic_reverse).1
      ((isDiagramOfSphere_iff_unorientedEquivalent hr).1 h))

/-- Two disjoint circles are not a diagram of the Hopf link of the sphere: up to its sign, the
linking number of the two components is the same for links that are the same unoriented link. -/
theorem not_splitCircles_isDiagramOfSphere_hopfLink :
    ¬ (PlaneExample.splitCircles 2).IsDiagramOfSphere Knot.hopfLink.toSphere := fun h => by
  have h1 := Knot.Link.unorientedEquivalent_toSphere_iff.1
    ((isDiagramOfSphere_iff_unorientedEquivalent
      (PlaneExample.splitCircles_isDiagramOf_unlink 2)).1 h)
  have h2 := h1.abs_linkingIntegral_zero_one_eq
  rw [Knot.linkingIntegral_unlink, abs_zero] at h2
  exact (Knot.linkingIntegral_hopfLink_neg (i := 0) (j := 1) (by decide)).ne
    (abs_eq_zero.1 h2.symm)

/-- The directions of the components of a link play no role: a diagram of the Hopf link of the
sphere with its first component reversed is again a diagram of the Hopf link of the sphere,
although it is not a diagram of the Hopf link of `ℝ³` as a link with directed components
(the linking number changes its sign). -/
theorem reorient_isDiagramOfSphere_hopfLink {D : PlaneDiagram 2}
    (h : D.IsDiagramOfSphere Knot.hopfLink.toSphere) :
    (D.reorient ![true, false]).IsDiagramOfSphere Knot.hopfLink.toSphere :=
  (isDiagramOfSphere_reorient_iff D _ _).1.2 h

/-! ### Codes -/

/-- An oriented code that is a diagram of a link of the sphere, in the sense of
`Diagram.PD.IsDiagramOfSphere` (with the directions of the code), is the code of a plane diagram
of this link. -/
theorem exists_presents_of_pd_isDiagramOfSphere (P : PD) (o : P.Orientation)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : P.IsDiagramOfSphere o K) :
    ∃ D : PlaneDiagram n, P.Presents o D ∧ D.IsDiagramOfSphere K := by
  obtain ⟨L, hK, D, hP, hD⟩ := h
  exact ⟨D, hP, L, hD, unorientedEquivalent_of_isotopic hK.symm⟩

/-! ### The source's form -/

/-- The source's condition `h(K_D) = K`, an equality of subsets of the sphere: `D` is a diagram
of `K` exactly if an isotopy of the sphere moves `K` onto a link `K'` whose set of points is the
image, under the inverse stereographic projection, of the set of points of a link `L` of `ℝ³`
with the diagram `D`.  Nothing is asked of the numbering or the directions of the components of
`K'`. -/
theorem isDiagramOfSphere_iff_carrier {D : PlaneDiagram n}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    D.IsDiagramOfSphere K ↔
      ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        D.IsDiagramOf L ∧ K.IsotopicB K' ∧ K'.carrier = Knot.stereoInv '' L.carrier := by
  constructor
  · rintro ⟨L, hL, h⟩
    obtain ⟨σ, ε, h⟩ := h.symm
    refine ⟨L, (L.toSphere.reorient ε).reindex σ⁻¹, hL, ?_, ?_⟩
    · have h' := (h.reorient ε).reindex σ⁻¹
      rwa [Knot.Link.reorient_reorient_self, Knot.Link.reindex_reindex, mul_inv_cancel,
        Knot.Link.reindex_one] at h'
    · rw [Knot.Link.carrier_reindex, Knot.Link.carrier_reorient, Knot.Link.carrier_toSphere]
  · rintro ⟨L, K', hL, hK, hc⟩
    exact ⟨L, hL, (hK.equivalent.unorientedEquivalent.trans
      (Knot.Link.unorientedEquivalent_of_carrier_eq_sphere K' L.toSphere
        (hc.trans (Knot.Link.carrier_toSphere L).symm))).symm⟩

end SphereProjectionSanity

end Diagram
