/-
Tests for boundary links.
-/
import Canon.Knot.BoundaryLink
import Canon.Manifold3.FiniteType.Sanity
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SpanType

/-!
# Tests for `Knot.Link.IsBoundary`

* Link with `Knot.Link.IsBoundaryLink`, through which the relation is defined.
* Examples: the round unknot of `ℝ³`, which bounds the flat unit disc; the trivial links of
  `ℝ³`, whose circles bound disjoint flat discs, and their images in the 3-sphere, an integral
  homology sphere; every knot of `ℝ³` and every knot of the 3-sphere, by Seifert's theorem, for
  instance the trefoil; the empty link.
* Non-examples: the Hopf link; more generally the great circle of the 3-sphere with the
  parallel of its tube with `k ≠ 0` twists.
* Properties: a knot is a boundary link exactly when it has a Seifert surface; every component
  of a boundary link has a Seifert surface that misses the other components; sublinks of
  boundary links are boundary links; a boundary link is algebraically split; a diffeomorphism
  of the ambient manifolds carries boundary links to boundary links, and so does the inverse
  stereographic projection from `ℝ³` to the 3-sphere.
-/

namespace Knot.BoundaryLinkSanity

open scoped Manifold ContDiff
open Metric Manifold3 Manifold3.FiniteTypeSanity

universe u

section General

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-! ### The link with the relation of the theorem library -/

/-- The relation is `Knot.Link.IsBoundaryLink`. -/
theorem isBoundary_iff_isBoundaryLink (L : Link (𝓡 3) M n) :
    L.IsBoundary ↔ L.IsBoundaryLink :=
  Iff.rfl

/-! ### Properties -/

/-- A knot is a boundary link exactly when it has a Seifert surface. -/
theorem isBoundary_knot_iff (K : Link (𝓡 3) M 1) :
    K.IsBoundary ↔ ∃ F : Set M, IsSeifertSurface K F := by
  constructor
  · rintro ⟨F, hF, -⟩
    have hK : K.component 0 = K := by
      apply Link.ext
      intro j t
      have : j = 0 := Subsingleton.elim j 0
      subst this
      rfl
    exact ⟨F 0, hK ▸ hF 0⟩
  · rintro ⟨F, hF⟩
    exact isBoundaryLink_of_isSeifertSurface K hF

/-- The link without components is a boundary link. -/
theorem isBoundary_of_eq_zero (L : Link (𝓡 3) M n) (hn : n = 0) : L.IsBoundary := by
  subst hn
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Every component of a boundary link has a Seifert surface that misses all the other
components. -/
theorem IsBoundary.exists_isSeifertSurface_disjoint {L : Link (𝓡 3) M n} (h : L.IsBoundary)
    (i : Fin n) :
    ∃ F : Set M, IsSeifertSurface (L.component i) F ∧
      ∀ j, j ≠ i → Disjoint F (Set.range (L j)) :=
  exists_isSeifertSurface_of_isBoundaryLink h i

/-- A sublink of a boundary link is a boundary link. -/
theorem IsBoundary.sublink {m : ℕ} {L : Link (𝓡 3) M n} (f : Fin m ↪ Fin n)
    (h : L.IsBoundary) : (L.sublink f).IsBoundary :=
  isBoundaryLink_sublink f h

/-- A boundary link in an integral homology sphere is algebraically split: each component is
null-homologous in the complement of each other component, since it bounds a surface there. -/
theorem IsBoundary.isAlgebraicallySplit (hM : IsIntegralHomologySphere (𝓡 3) M)
    {L : Link (𝓡 3) M n} (h : L.IsBoundary) : IsAlgebraicallySplit L :=
  isAlgebraicallySplit_of_isBoundaryLink hM h

/-- A diffeomorphism of 3-manifolds that carries each component of the link `L` onto the
component of `L'` with the same index carries boundary links to boundary links: the images of
disjoint Seifert surfaces are disjoint Seifert surfaces. -/
theorem IsBoundary.image [IsManifold (𝓡 3) ∞ M] {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {k : WithTop ℕ∞}
    (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) M' n}
    (hL : ∀ i, (L'.component i).carrier = ψ '' (L.component i).carrier) (h : L.IsBoundary) :
    L'.IsBoundary := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨fun i => ψ '' F i, fun i => (hF i).image ψ hk (hL i),
    fun i j hij => (Set.disjoint_image_iff ψ.injective).2 (hd hij)⟩

end General

/-- The image in the 3-sphere of a boundary link of `ℝ³` under the inverse stereographic
projection is a boundary link: the images of disjoint Seifert surfaces are disjoint Seifert
surfaces. -/
theorem IsBoundary.toSphere {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsBoundary) : L.toSphere.IsBoundary := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨fun i => stereoInv '' F i, fun i => (hF i).toSphere,
    fun i j hij => (Set.disjoint_image_iff stereoInv_injective).2 (hd hij)⟩

/-! ### Examples -/

/-- The round unknot of `ℝ³`, the unit circle of the plane `x₂ = 0`, is a boundary link: it
bounds the flat unit disc of that plane. -/
theorem isBoundary_unknot : Knot.unknot.IsBoundary :=
  (isBoundary_knot_iff _).2 ⟨_, Knot.SeifertSanity.isSeifertSurface_unknot_disc⟩

/-- The trivial link of `ℝ³` with `n` components, made of the unit circles with centres
`(3 i, 0, 0)` in the plane `x₂ = 0`, is a boundary link: the circles bound the flat unit discs
with these centres, which are disjoint. -/
theorem isBoundary_unlink (n : ℕ) : (Knot.unlink n).IsBoundary :=
  isBoundaryLink_unlink n

/-- The 3-sphere is an integral homology sphere, and it contains boundary links with any number
of components: the images of the trivial links of `ℝ³`. -/
theorem isIntegralHomologySphere_and_isBoundary_unlink_toSphere (n : ℕ) :
    IsIntegralHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (Knot.unlink n).toSphere.IsBoundary :=
  ⟨Manifold3.isIntegralHomologySphere_sphere, IsBoundary.toSphere (isBoundary_unlink n)⟩

/-- Seifert's theorem: every knot of the 3-sphere is a boundary link. -/
theorem isBoundary_knot_sphere (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.IsBoundary :=
  (isBoundary_knot_iff K).2 (exists_isSeifertSurface_sphere K)

/-- Every knot of `ℝ³` is a boundary link. -/
theorem isBoundary_knot_space (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : K.IsBoundary :=
  (isBoundary_knot_iff K).2 (exists_isSeifertSurface K)

/-- The trefoil `T(2, 3)` of the 3-sphere is a boundary link: it bounds a torus with one
boundary circle. -/
theorem isBoundary_trefoil : (Knot.torusKnot 2 3 (by decide)).IsBoundary :=
  isBoundaryLink_trefoil

/-! ### Non-examples -/

/-- The great circle of the 3-sphere and the parallel of its tube with `k` twists form a
boundary link only if `k = 0`: for `k ≠ 0` the two circles have linking number `k`, and no
Seifert surface of one of them misses the other. -/
theorem eq_zero_of_isBoundary_corePair_tube {k : ℤ}
    (h : ((Knot.SphereTube.tube k).corePair 0).IsBoundary) : k = 0 :=
  eq_zero_of_isBoundaryLink_twistedPair h

/-- The Hopf link, the great circle with the parallel of its tube with one twist, is not a
boundary link, although each of its two circles bounds a disc. -/
theorem not_isBoundary_hopf : ¬ ((Knot.SphereTube.tube 1).corePair 0).IsBoundary :=
  not_isBoundaryLink_hopf

/-- Each circle of the Hopf link is a boundary link by itself. -/
theorem isBoundary_component_hopf (i : Fin 2) :
    (((Knot.SphereTube.tube 1).corePair 0).component i).IsBoundary :=
  isBoundary_knot_sphere _

end Knot.BoundaryLinkSanity
