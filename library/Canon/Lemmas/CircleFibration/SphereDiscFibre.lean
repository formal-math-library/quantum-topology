/-
Bundles over the circle whose fibre is a sphere or a disc.
-/
import Canon.Lemmas.CircleFibration.Boundary
import Canon.Lemmas.CircleFibration.MappingTorus
import Canon.Lemmas.CircleFibration.SolidKleinBottle
import Canon.Lemmas.CircleFibration.TwistedSphereBundle
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Topology.DiscHomeomorph
import Canon.Lemmas.Topology.MappingTorus.Isotopy
import Canon.Lemmas.Topology.SphereMappingClass

/-!
# Bundles over the circle with fibre the sphere or the disc

A bundle over the circle is the mapping torus of the first return to a component of its fibre,
and a mapping torus depends only on the isotopy class of its monodromy.  A homeomorphism of the
sphere is isotopic to the identity or to a reflection, and a homeomorphism of the closed disc is
isotopic to the identity or to the complex conjugation.  So a bundle over the circle whose fibre
has a sphere as a component is `Circle × S²` or the mapping torus of the reflection, and one
whose fibre has a disc as a component is the solid torus `Circle × D²` or the mapping torus of
the conjugation, the solid Klein bottle.  The twisted sphere bundle has vanishing third Betti
number, so it is not a closed oriented 3-manifold, and the boundary of the solid Klein bottle is
a Klein bottle, not a union of tori.

## Main statements

* `Topology.CircleBundle.nonempty_homeomorph_circle_prod_sphere`: a compact connected oriented
  3-manifold with a locally trivial map to the circle whose fibre has a sphere as a component is
  homeomorphic to `Circle × S²`.
* `Topology.CircleBundle.nonempty_homeomorph_circle_prod_closedBall`: a compact connected
  3-manifold whose boundary is a union of tori, with a locally trivial map to the circle whose
  fibre has a disc as a component, is homeomorphic to `Circle × D²`.
* `Surface.IsOfType.nonempty_homeomorph_complexClosedBall`: a space of type `(0, 1, 0)` is
  homeomorphic to the closed unit disc of `ℂ`.
* `Homeomorph.exists_sphere_reflection`, `Homeomorph.exists_closedBall_conj`: the reflection of
  the sphere in the plane `x₂ = 0` and the complex conjugation of the disc, as homeomorphisms.
* `MappingTorusB.IsPresentation.nonempty_homeomorph_circle_prod_closedBall`: a mapping torus of
  a disc that is not the mapping torus of the conjugation is homeomorphic to `Circle × D²`.
* `Manifold3.boundary_eq_empty_of_isOfType_connectedComponentIn`: the total space of a bundle
  over the circle has no boundary if the component of a point in its fibre is a closed surface.
-/

open Set Metric Topology Bundle

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- A surface of genus zero with one boundary circle is homeomorphic to the closed unit disc of
the complex plane. -/
theorem IsOfType.nonempty_homeomorph_complexClosedBall (h : IsOfType S 0 1 0) :
    Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_closedBall
  exact ⟨e.trans Manifold3.complexClosedBallHomeomorph.symm⟩

end Surface

namespace Homeomorph

/-- The reflection of the unit sphere of `ℝ³` in the plane `x₂ = 0` is a homeomorphism. -/
theorem exists_sphere_reflection :
    ∃ ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ x, (ρ x : EuclideanSpace ℝ (Fin 3)) 0 = x.1 0 ∧ (ρ x).1 1 = x.1 1 ∧
        (ρ x).1 2 = -x.1 2 := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
      if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  refine ⟨L.toHomeomorph.subtype fun x => by simp, fun x => ?_⟩
  change L x.1 0 = x.1 0 ∧ L x.1 1 = x.1 1 ∧ L x.1 2 = -x.1 2
  simp [L, LinearIsometryEquiv.piLpCongrRight_apply]

/-- The complex conjugation of the closed unit disc is a homeomorphism. -/
theorem exists_closedBall_conj :
    ∃ ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ∀ z, (ρ z : ℂ) = (starRingEnd ℂ) (z : ℂ) :=
  ⟨Complex.conjLIE.toHomeomorph.subtype fun z => by simp, fun _ => rfl⟩

end Homeomorph

namespace MappingTorusB.IsPresentation

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {φ : X ≃ₜ X} {q : X × ℝ → N}

/-- **Mapping tori of the disc.**  A space presented as the mapping torus of a homeomorphism of
a disc, that is, of a surface of type `(0, 1, 0)`, is homeomorphic to the solid torus
`Circle × D²`, unless it is presented as the mapping torus of the complex conjugation of the
closed unit disc. -/
theorem nonempty_homeomorph_circle_prod_closedBall (hq : IsPresentation φ q)
    (hX : Surface.IsOfType X 0 1 0)
    (hρ : ∀ ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z, (ρ z : ℂ) = (starRingEnd ℂ) (z : ℂ)) →
        ∀ q' : closedBall (0 : ℂ) 1 × ℝ → N, ¬ IsPresentation ρ q') :
    Nonempty (N ≃ₜ Circle × closedBall (0 : ℂ) 1) := by
  obtain ⟨e⟩ := hX.nonempty_homeomorph_complexClosedBall
  obtain ⟨ρ, hρ'⟩ := Homeomorph.exists_closedBall_conj
  exact hq.nonempty_homeomorph_circle_prod_of_forall_isotopicB e ρ
    (fun θ => Homeomorph.isotopicB_refl_or_conj_closedBall θ ρ hρ') (hρ ρ hρ')

end MappingTorusB.IsPresentation

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] [PreconnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The total space of a locally trivial map from a connected 3-manifold with boundary to the
circle has no boundary if the connected component of a point in its fibre is a closed surface. -/
theorem boundary_eq_empty_of_isOfType_connectedComponentIn (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) {g : ℕ}
    (h : Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) g 0 0) :
    (𝓡∂ 3).boundary N = ∅ :=
  (boundary_eq_empty_iff_of_isOfType_of_iff f hf x₀ h h.topManifold_boundary_eq_empty_iff).2 rfl

end Manifold3

namespace Topology.CircleBundle

/-- The connected component of a point of a subspace, as a subspace of the subspace, is
homeomorphic to the connected component of the point in the subspace, as a subspace of the
ambient space. -/
theorem nonempty_homeomorph_connectedComponentIn {X : Type*} [TopologicalSpace X] {F : Set X}
    {x : X} (hx : x ∈ F) :
    Nonempty (↥(connectedComponent (⟨x, hx⟩ : ↥F)) ≃ₜ ↥(connectedComponentIn F x)) :=
  ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)⟩

variable {N : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N]

/-- **Sphere bundles over the circle.**  Let `f : N → S¹` be a locally trivial map on a compact
connected oriented 3-manifold.  If the component of `x₀` in its fibre is a sphere, that is, a
surface of type `(0, 0, 0)`, then `N` is homeomorphic to `S¹ × S²`: it is the mapping torus of a
homeomorphism of the sphere, which is isotopic to the identity or to a reflection, and the
mapping torus of the reflection has vanishing third Betti number, while `N` is closed and
oriented. -/
theorem nonempty_homeomorph_circle_prod_sphere [T2Space N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N)
    (h : Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) 0 0 0) :
    Nonempty (N ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨e₀⟩ := nonempty_homeomorph_connectedComponentIn (F := f ⁻¹' {f x₀}) (x := x₀) rfl
  obtain ⟨φ, q, hq⟩ := exists_isPresentation f hf x₀
  obtain ⟨e⟩ := (h.of_homeomorph e₀.symm).nonempty_homeomorph_sphere
  obtain ⟨ρ, hρ⟩ := Homeomorph.exists_sphere_reflection
  refine hq.nonempty_homeomorph_circle_prod_of_forall_isotopicB e ρ
    (fun θ => Homeomorph.isotopicB_refl_or_reflection_sphere θ ρ hρ) fun q' hq' => ?_
  have h1 := Manifold3.toNat_bettiNumber_three_of_boundary_eq_empty o
    (Manifold3.boundary_eq_empty_of_isOfType_connectedComponentIn f hf x₀ h)
  rw [hq'.bettiNumber_three_reflection ρ hρ] at h1
  simp at h1

/-- **Disc bundles over the circle.**  Let `f : N → S¹` be a locally trivial map on a compact
connected 3-manifold whose boundary is a union of tori.  If the component of `x₀` in its fibre
is a disc, that is, a surface of type `(0, 1, 0)`, then `N` is homeomorphic to `S¹ × D²`: it is
the mapping torus of a homeomorphism of the disc, which is isotopic to the identity or to the
complex conjugation, and the boundary of the mapping torus of the conjugation is a Klein
bottle. -/
theorem nonempty_homeomorph_circle_prod_closedBall {k : ℕ}
    (hbd : Nonempty (Manifold3.BoundaryTori N k)) (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N)
    (h : Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) 0 1 0) :
    Nonempty (N ≃ₜ Circle × closedBall (0 : ℂ) 1) := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨e₀⟩ := nonempty_homeomorph_connectedComponentIn (F := f ⁻¹' {f x₀}) (x := x₀) rfl
  obtain ⟨φ, q, hq⟩ := exists_isPresentation f hf x₀
  exact hq.nonempty_homeomorph_circle_prod_closedBall (h.of_homeomorph e₀.symm)
    fun ρ hρ q' hq' => (hq'.isEmpty_boundaryTori_conj ρ hρ k).false hbd.some

end Topology.CircleBundle
