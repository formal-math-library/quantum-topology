/-
Tests of skein triples of oriented links of Euclidean 3-space.
-/
import Canon.Diagram.EuclideanLinkSkein
import Canon.Diagram.LinkSkein.Sanity
import Canon.Knot.SkeinTriple
import Canon.Lemmas.Knot.SkeinTriple.Diagram
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesSkein

/-!
# Tests of skein triples of oriented links in 3-space

* The relation to the other ways of saying it: three links of `ℝ³` form a skein triple exactly
  when their images in the 3-sphere form one, and three links that agree outside a ball, in which
  they show the positive crossing, the negative crossing and the smoothing, form a skein triple.
* It depends on the isotopy classes of the three links only.
* Examples: the triple of a curl in a circle of a trivial link; the two triples of the Hopf
  links, the trivial link and the unknot; the two triples of the trefoils, the unknot and the
  Hopf links.
* The skein relation of the Jones polynomial holds on every skein triple, and the linking number
  of the first link is that of the second or one more.
* What fails: the order of the first two links matters, the third link is tied to the first two,
  a knot taken three times is not a skein triple, and no skein triple starts with the empty link.
-/

namespace Diagram

namespace EuclideanLinkSkeinSanity

open scoped Manifold

open Knot LaurentPolynomial

variable {n m : ℕ}
  {Lp Lm Lp' Lm' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L0 L0' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-! ### The other ways of saying it -/

/-- Three links of `ℝ³` form a skein triple exactly when their images in the 3-sphere, under the
inverse stereographic projection, form a skein triple of links of the 3-sphere. -/
theorem isEuclideanLinkSkeinTriple_iff_toSphere :
    IsEuclideanLinkSkeinTriple Lp Lm L0 ↔
      IsLinkSkeinTriple Lp.toSphere Lm.toSphere L0.toSphere := by
  constructor
  · rintro ⟨P, M, Z, hT, h1, h2, h3⟩
    exact ⟨P, M, Z, hT, h1.toSphere, h2.toSphere, h3.toSphere⟩
  · rintro ⟨P, M, Z, hT, h1, h2, h3⟩
    exact ⟨P, M, Z, hT, PD.isDiagramOfSphere_toSphere_iff.1 h1,
      PD.isDiagramOfSphere_toSphere_iff.1 h2, PD.isDiagramOfSphere_toSphere_iff.1 h3⟩

/-- Three links of `ℝ³` that are the same outside a ball, in which the first shows the standard
positive crossing, the second its mirror image and the third the smoothing that respects the
directions, form a skein triple. -/
theorem isEuclideanLinkSkeinTriple_of_isSkeinTriple
    (h : Knot.IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0) :
    IsEuclideanLinkSkeinTriple Lp Lm L0 :=
  h.exists_isSkeinTriple_diagram

/-- Each of the three links of a skein triple may be replaced by an isotopic link. -/
theorem isEuclideanLinkSkeinTriple_of_isotopic (h : IsEuclideanLinkSkeinTriple Lp Lm L0)
    (hp : Lp.IsotopicB Lp') (hm : Lm.IsotopicB Lm') (h0 : L0.IsotopicB L0') :
    IsEuclideanLinkSkeinTriple Lp' Lm' L0' := by
  obtain ⟨P, M, Z, hT, h1, h2, h3⟩ := h
  exact ⟨P, M, Z, hT, h1.of_isotopic hp, h2.of_isotopic hm, h3.of_isotopic h0⟩

/-! ### Examples -/

/-- The trivial links with `k + 1`, `k + 1` and `k + 2` components form a skein triple: a curl in
one circle has a positive crossing, the changed crossing gives the same link, and the smoothing
splits off a circle. -/
theorem isEuclideanLinkSkeinTriple_trivialLink (k : ℕ) :
    IsEuclideanLinkSkeinTriple (trivialLink (k + 1)) (trivialLink (k + 1))
      (trivialLink (k + 2)) :=
  isEuclideanLinkSkeinTriple_of_isotopic
    (isEuclideanLinkSkeinTriple_iff_toSphere.2 (LinkSkeinSanity.isLinkSkeinTriple_unlink k))
    (unlink_isotopic_trivialLink _) (unlink_isotopic_trivialLink _)
    (unlink_isotopic_trivialLink _)

/-- The unknot, the unknot and the trivial link with two components form a skein triple. -/
theorem isEuclideanLinkSkeinTriple_unknot :
    IsEuclideanLinkSkeinTriple unknot unknot (trivialLink 2) :=
  isEuclideanLinkSkeinTriple_of_isotopic (isEuclideanLinkSkeinTriple_trivialLink 0)
    trivialLink_one_isotopic_unknot trivialLink_one_isotopic_unknot (Link.IsotopicB.refl _)

/-- The mirror image of the Hopf link `Knot.hopfLink`, whose linking number is `1`, the trivial
link with two components and the unknot form a skein triple. -/
theorem isEuclideanLinkSkeinTriple_mirror_hopfLink_trivialLink :
    IsEuclideanLinkSkeinTriple hopfLink.mirror (trivialLink 2) unknot :=
  isEuclideanLinkSkeinTriple_of_isotopic
    (isEuclideanLinkSkeinTriple_iff_toSphere.2
      LinkSkeinSanity.isLinkSkeinTriple_mirror_hopfLink_unlink)
    (Link.IsotopicB.refl _) (unlink_isotopic_trivialLink 2) (Link.IsotopicB.refl _)

/-- The trivial link with two components, the Hopf link `Knot.hopfLink`, whose linking number is
`-1`, and the unknot form a skein triple: here the linked circles are the second link. -/
theorem isEuclideanLinkSkeinTriple_trivialLink_hopfLink :
    IsEuclideanLinkSkeinTriple (trivialLink 2) hopfLink unknot :=
  isEuclideanLinkSkeinTriple_of_isotopic
    (isEuclideanLinkSkeinTriple_iff_toSphere.2 LinkSkeinSanity.isLinkSkeinTriple_unlink_hopfLink)
    (unlink_isotopic_trivialLink 2) (Link.IsotopicB.refl _) (Link.IsotopicB.refl _)

/-- The right-handed trefoil, the unknot and the mirror image of the Hopf link form a skein
triple. -/
theorem isEuclideanLinkSkeinTriple_rightTrefoil :
    IsEuclideanLinkSkeinTriple rightTrefoil unknot hopfLink.mirror :=
  isEuclideanLinkSkeinTriple_iff_toSphere.2 LinkSkeinSanity.isLinkSkeinTriple_rightTrefoil

/-- The unknot, the left-handed trefoil and the Hopf link form a skein triple: the crossings of
the left-handed trefoil are negative, so that it is the second link. -/
theorem isEuclideanLinkSkeinTriple_leftTrefoil :
    IsEuclideanLinkSkeinTriple unknot leftTrefoil hopfLink :=
  isEuclideanLinkSkeinTriple_iff_toSphere.2 LinkSkeinSanity.isLinkSkeinTriple_leftTrefoil

/-! ### Invariants on a skein triple -/

/-- The skein relation of the Jones polynomial: for any oriented diagrams of the three links of a
skein triple, `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`, the variable of the
Laurent polynomials being `t ^ (1 / 2)`. -/
theorem jones_of_isEuclideanLinkSkeinTriple (h : IsEuclideanLinkSkeinTriple Lp Lm L0)
    {Dp Dm D0 : PD} {op : Dp.Orientation} {om : Dm.Orientation} {oz : D0.Orientation}
    (hp : Dp.IsDiagramOf op Lp) (hm : Dm.IsDiagramOf om Lm) (h0 : D0.IsDiagramOf oz L0) :
    T (-2) * LinkPoly.jones Dp op - T 2 * LinkPoly.jones Dm om =
      (T 1 - T (-1)) * LinkPoly.jones D0 oz := by
  obtain ⟨P, M, Z, hT, hP, hM, hZ⟩ := h
  rw [LinkPoly.jones_eq_of_isDiagramOf hp hP, LinkPoly.jones_eq_of_isDiagramOf hm hM,
    LinkPoly.jones_eq_of_isDiagramOf h0 hZ]
  exact LinkPoly.jones_skein hT

/-- In a skein triple the first link has the total linking number of the second link or one
more. -/
theorem totalLinkingNumber_sub_of_isEuclideanLinkSkeinTriple
    (h : IsEuclideanLinkSkeinTriple Lp Lm L0) :
    Lp.totalLinkingNumber - Lm.totalLinkingNumber = 0 ∨
      Lp.totalLinkingNumber - Lm.totalLinkingNumber = 1 :=
  LinkSkeinSanity.totalLinkingNumber_sub_of_isLinkSkeinTriple
    (isEuclideanLinkSkeinTriple_iff_toSphere.1 h)

/-- In a skein triple whose first link is a knot the third link has two components. -/
theorem eq_two_of_isEuclideanLinkSkeinTriple_knot
    {Kp Km : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsEuclideanLinkSkeinTriple Kp Km L0) : m = 2 :=
  LinkSkeinSanity.eq_two_of_isLinkSkeinTriple_knot (isEuclideanLinkSkeinTriple_iff_toSphere.1 h)

/-! ### Triples that are not skein triples -/

/-- The unknot taken three times is not a skein triple. -/
theorem not_isEuclideanLinkSkeinTriple_unknot_unknot_unknot :
    ¬ IsEuclideanLinkSkeinTriple unknot unknot unknot := fun h => by
  have := eq_two_of_isEuclideanLinkSkeinTriple_knot h
  omega

/-- No skein triple has the Hopf link `Knot.hopfLink`, with linking number `-1`, as its first link
and the trivial link with two components as its second: the first two links of the skein triple
`isEuclideanLinkSkeinTriple_trivialLink_hopfLink` cannot be exchanged. -/
theorem not_isEuclideanLinkSkeinTriple_hopfLink_trivialLink
    (K0 : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ¬ IsEuclideanLinkSkeinTriple hopfLink (trivialLink 2) K0 := by
  intro h
  have h1 := totalLinkingNumber_sub_of_isEuclideanLinkSkeinTriple h
  rw [LinkSkeinSanity.totalLinkingNumber_hopfLink,
    (trivialLink_isotopic_unlink 2).totalLinkingNumber_eq,
    LinkSkeinSanity.totalLinkingNumber_unlink_two] at h1
  omega

/-- The right-handed trefoil, the unknot and the Hopf link with linking number `-1` do not form a
skein triple: the third link of the triple `isEuclideanLinkSkeinTriple_rightTrefoil` is the
mirror image of this Hopf link, and cannot be replaced by it. -/
theorem not_isEuclideanLinkSkeinTriple_rightTrefoil_hopfLink :
    ¬ IsEuclideanLinkSkeinTriple rightTrefoil unknot hopfLink := fun h =>
  LinkSkeinSanity.not_isLinkSkeinTriple_rightTrefoil_hopfLink
    (isEuclideanLinkSkeinTriple_iff_toSphere.1 h)

/-- The unknot, the right-handed trefoil and the mirror image of the Hopf link do not form a
skein triple: the first two links of the triple `isEuclideanLinkSkeinTriple_rightTrefoil` cannot
be exchanged. -/
theorem not_isEuclideanLinkSkeinTriple_unknot_rightTrefoil :
    ¬ IsEuclideanLinkSkeinTriple unknot rightTrefoil hopfLink.mirror := fun h =>
  LinkSkeinSanity.not_isLinkSkeinTriple_unknot_rightTrefoil
    (isEuclideanLinkSkeinTriple_iff_toSphere.1 h)

/-- No skein triple starts with the empty link: the first link has a diagram with a crossing. -/
theorem not_isEuclideanLinkSkeinTriple_empty
    (Kp Km : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0)
    (K0 : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ¬ IsEuclideanLinkSkeinTriple Kp Km K0 := fun h =>
  LinkSkeinSanity.not_isLinkSkeinTriple_empty _ _ _ (isEuclideanLinkSkeinTriple_iff_toSphere.1 h)

end EuclideanLinkSkeinSanity

end Diagram
