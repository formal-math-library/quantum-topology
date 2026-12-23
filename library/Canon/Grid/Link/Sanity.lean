/-
Tests for the link presented by a planar grid diagram.
-/
import Canon.Grid.Link
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Grid.Diagram.Presents` and `Grid.Diagram.PresentsAt`

* Examples: the grid diagram of grid number two presents the unknot, a grid diagram of grid
  number four presents the Hopf link, and a grid diagram of grid number five presents the
  left-handed trefoil; for every grid diagram and every column, the standard staircase curve is
  in grid position; these curves form a link, so that every grid diagram presents a link of the
  3-sphere.
* Values: the knots presented by the grid diagram of grid number two are the unknots, and those
  presented by the diagram of grid number five are the left-handed trefoils; the two
  circles of a link presented by the diagram of the Hopf link have linking number `-1`, which is
  the value forced by the rule that vertical segments pass over horizontal ones; a curve in grid
  position starts above or below the centre of the square that carries the `X` of its column,
  passes through the centres of the decorated squares of its component in the order `X`, `O`, `X`,
  `O`, … and is at height zero there; so a link presented with marked columns is isotopic to a
  link whose components run from the `X` of the marked column to its `O` and on to the `X` in
  the row of that `O`.
* Properties: curves in grid position through different components are embedded and disjoint; the
  oriented link presented by a grid diagram is unique up to isotopy and renumbering of its
  components, and up to isotopy once a column is marked on each component; the notions are
  invariant under isotopy; the number of components of the link is the number of components of
  the diagram.
* Non-examples: the diagram of the unknot does not present the trefoil, and the diagram of the
  trefoil does not present the unknot; the diagram of the Hopf
  link presents neither the mirror image of that Hopf link nor the trivial link, and nothing at
  all with two marked columns on the same component; the mirror image and the reverse of a curve
  in grid position are not in grid position; neither is a curve in grid position for the diagram
  with the two kinds of decorations exchanged; a diagram does not present a link with another
  number of components.
-/

namespace Grid

namespace LinkSanity

open scoped Manifold ContDiff

variable {n l : ℕ}

/-- Example: the grid diagram of grid number two with its `O`s on the diagonal and its `X`s on the
antidiagonal presents the unknot, the column `0` being marked. -/
theorem presentsAt_unknot :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).PresentsAt ![0] Knot.unknot.toSphere :=
  (Diagram.presentsAt_toSphere Diagram.unknotTwo_bijective
    (Diagram.isGridCurve_gridLink _ _ Diagram.unknotTwo_injective)).of_isotopic
    Diagram.isotopic_gridLink_unknotTwo.toSphere

/-- Example: the grid diagram of grid number two presents the unknot. -/
theorem presents_unknot :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).Presents Knot.unknot.toSphere :=
  presentsAt_unknot.presents

/-- Value: the knots presented by the grid diagram of grid number two are exactly the unknots. -/
theorem presents_unknot_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).Presents K ↔
      K.IsotopicB Knot.unknot.toSphere :=
  ⟨fun h => h.isotopic presents_unknot, fun h => presents_unknot.of_isotopic h.symm⟩

/-- Non-example: the grid diagram of grid number two does not present the trefoil. -/
theorem not_presents_leftTrefoil :
    ¬ (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).Presents Knot.leftTrefoil.toSphere :=
  fun h => Knot.not_isotopic_leftTrefoil_unknot
    (Knot.Link.isotopic_toSphere_iff.1 (presents_unknot_iff.1 h))

/-- Example: the grid diagram of grid number four with the `O` of column `i` in row `i` and its `X`
in row `i + 2` presents the Hopf link `Knot.hopfLink`, the circle `t ↦ (cos t, sin t, 0)` being the
component through the marked column `0` and the circle `t ↦ (1 + cos t, 0, sin t)` the one through
the marked column `1`. -/
theorem presentsAt_hopfLink :
    (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsAt ![0, 1] Knot.hopfLink.toSphere :=
  (Diagram.presentsAt_toSphere Diagram.hopfFour_bijective
    (Diagram.isGridCurve_gridLink _ _ Diagram.hopfFour_injective)).of_isotopic
    Diagram.isotopic_gridLink_hopfFour.toSphere

/-- Example: the grid diagram of grid number four presents the Hopf link. -/
theorem presents_hopfLink :
    (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).Presents Knot.hopfLink.toSphere :=
  presentsAt_hopfLink.presents

/-- Value: the two components of a link presented by the grid diagram of the Hopf link have
linking number `-1`, however they are numbered.  The two squares of the picture cross twice, and
at both crossings the vertical segment passes over the horizontal one; with the vertical segments
as underpasses the value would be `1`. -/
theorem sphereLinkingNumber_of_presents_hopf
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).Presents K) {i j : Fin 2} (hij : i ≠ j) :
    K.sphereLinkingNumber i j = -1 := by
  obtain ⟨σ, hσ⟩ := h.equivalent presents_hopfLink
  have h1 := hσ.sphereLinkingNumber_eq (σ.symm i) (σ.symm j)
  rw [Knot.Link.sphereLinkingNumber_reindex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.linkingNumber_hopfLink fun e => hij (σ.symm.injective e)] at h1
  exact h1

/-- Value: with the columns `0` and `1` marked, the first and the second component of a link
presented by the grid diagram of the Hopf link have linking number `-1`. -/
theorem sphereLinkingNumber_of_presentsAt_hopf
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsAt ![0, 1] K) :
    K.sphereLinkingNumber 0 1 = -1 :=
  sphereLinkingNumber_of_presents_hopf h.presents (by decide)

/-- Non-example: the grid diagram of the Hopf link does not present the mirror image of that Hopf
link, whose two circles have linking number `1`. -/
theorem not_presents_mirror_hopfLink :
    ¬ (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).Presents Knot.hopfLink.mirror.toSphere := by
  intro h
  have h1 := sphereLinkingNumber_of_presents_hopf h (i := 0) (j := 1) (by decide)
  rw [Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.linkingNumber_mirror_hopfLink (by decide)] at h1
  norm_num at h1

/-- Non-example: the grid diagram of the Hopf link does not present the trivial link with two
components. -/
theorem not_presents_unlink :
    ¬ (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).Presents (Knot.unlink 2).toSphere := by
  intro h
  have h1 := sphereLinkingNumber_of_presents_hopf h (i := 0) (j := 1) (by decide)
  rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_unlink] at h1
  norm_num at h1

/-- Non-example: the columns `0` and `2` of the grid diagram of the Hopf link lie on the same
component, so that no link is presented with these two columns marked. -/
theorem not_presentsAt_hopf_same_component
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬ (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsAt ![0, 2] K := by
  intro h
  have h1 := h.bijective.1
  revert h1
  decide

/-- Example: the grid diagram of grid number five with the `O` of column `i` in row `i` and its
`X` in row `i + 2` modulo `5` presents the left-handed trefoil, the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, the column `0` being marked. -/
theorem presentsAt_leftTrefoil :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).PresentsAt ![0] Knot.leftTrefoil.toSphere :=
  Diagram.presentsAt_leftTrefoil

/-- Example: this grid diagram of grid number five presents the left-handed trefoil. -/
theorem presents_leftTrefoil :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).Presents Knot.leftTrefoil.toSphere :=
  presentsAt_leftTrefoil.presents

/-- Value: the knots presented by this grid diagram of grid number five are exactly the
left-handed trefoils. -/
theorem presents_leftTrefoil_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).Presents K ↔ K.IsotopicB Knot.leftTrefoil.toSphere :=
  ⟨fun h => h.isotopic presents_leftTrefoil, fun h => presents_leftTrefoil.of_isotopic h.symm⟩

/-- Non-example: this grid diagram of grid number five does not present the unknot. -/
theorem not_presents_unknot_five :
    ¬ (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).Presents Knot.unknot.toSphere :=
  fun h => Knot.not_isotopic_leftTrefoil_unknot
    (Knot.Link.isotopic_toSphere_iff.1 (presents_leftTrefoil_iff.1 h).symm)

/-- Example: the standard staircase curve through the component of a column is in grid
position, for every grid diagram and every column. -/
theorem isGridCurve_gridCurve (G : Diagram n) (i : Fin n) : G.IsGridCurve i (G.gridCurve i) :=
  Diagram.isGridCurve_gridCurve G i

/-- Example: for columns on different components of a grid diagram there is a link of `ℝ³` whose
components are in grid position through these columns. -/
theorem exists_link_isGridCurve (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start)) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, ∀ k, G.IsGridCurve (start k) (L k) :=
  ⟨G.gridLink start hstart, Diagram.isGridCurve_gridLink G start hstart⟩

/-- Example: every grid diagram presents a link of the 3-sphere, for every choice of one column
on each of its components. -/
theorem exists_presentsAt (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Bijective (G.comp ∘ start)) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      G.PresentsAt start K :=
  G.exists_presentsAt hstart

/-- Example: every grid diagram presents a link with as many components as the diagram. -/
theorem exists_presents (G : Diagram n) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Fintype.card G.Component), G.Presents K :=
  G.exists_link_presents

/-- Value: a curve in grid position through the column `i` starts above or below the centre
`(i + 1/2, X i + 1/2)` of the square that carries the `X` of column `i`. -/
theorem isGridCurve_apply_zero {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : G.IsGridCurve i c) : c 0 0 = (i : ℕ) + 1 / 2 ∧ c 0 1 = (G.X i : ℕ) + 1 / 2 := by
  have h1 := h.apply_even 0
  simpa using h1

/-- Value: after one part, of length `π / p` where `p` is the number of columns of the component,
a curve in grid position through the column `i` is above or below the centre
`(i + 1/2, O i + 1/2)` of the square that carries the `O` of column `i`. -/
theorem isGridCurve_apply_partLength {G : Diagram n} {i : Fin n}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : G.IsGridCurve i c) :
    c (Real.pi / Function.minimalPeriod G.next i) 0 = (i : ℕ) + 1 / 2 ∧
      c (Real.pi / Function.minimalPeriod G.next i) 1 = (G.O i : ℕ) + 1 / 2 := by
  have h1 := h.apply_odd 0
  simpa using h1

/-- Value: after two parts a curve in grid position through the column `i` is above or below the
centre of the square that carries the `X` of the next column `G.next i`, which lies in the row
of the `O` of column `i`. -/
theorem isGridCurve_apply_two_partLength {G : Diagram n} {i : Fin n}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : G.IsGridCurve i c) :
    c (2 * (Real.pi / Function.minimalPeriod G.next i)) 0 = (G.next i : ℕ) + 1 / 2 ∧
      c (2 * (Real.pi / Function.minimalPeriod G.next i)) 1 = (G.O i : ℕ) + 1 / 2 := by
  have h1 := h.apply_even 1
  rw [Diagram.X_zpow] at h1
  simpa using h1

/-- Value: at the even multiples of the length of a part a curve in grid position is above or
below the centre of a square decorated with an `X`, at the odd multiples above or below the
centre of a square decorated with an `O`, in the same column. -/
theorem isGridCurve_apply_corner {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : G.IsGridCurve i c) (q : ℤ) :
    (c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 0 = ((G.next ^ q) i : ℕ) + 1 / 2 ∧
      c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 1 =
        (G.X ((G.next ^ q) i) : ℕ) + 1 / 2) ∧
    (c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 0 =
        ((G.next ^ q) i : ℕ) + 1 / 2 ∧
      c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 1 =
        (G.O ((G.next ^ q) i) : ℕ) + 1 / 2) :=
  ⟨h.apply_even q, h.apply_odd q⟩

/-- Value: a continuous curve in grid position is at height zero at all the corners, the
multiples of the length of a part: it passes through the centres of the decorated squares. -/
theorem isGridCurve_apply_two_corner {G : Diagram n} {i : Fin n}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : G.IsGridCurve i c) (hc : Continuous c) (q : ℤ) :
    c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0 ∧
      c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0 :=
  ⟨h.apply_two_even hc q, h.apply_two_odd hc q⟩

/-- The overpass convention: a point of a curve in grid position in the interior of a vertical
segment is higher than every point of a curve in grid position in the interior of a horizontal
segment. -/
theorem isGridCurve_vertical_over_horizontal {G : Diagram n} {i j : Fin n}
    {c d : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : G.IsGridCurve i c) (hd : G.IsGridCurve j d)
    (q r : ℤ) {s t : ℝ}
    (hs : s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)))
    (ht : t ∈ Set.Ioo ((2 * r + 1) * (Real.pi / Function.minimalPeriod G.next j))
      ((2 * r + 2) * (Real.pi / Function.minimalPeriod G.next j))) :
    d t 2 < c s 2 :=
  lt_trans ((hd r).2.2.2 t ht).2 ((hc q).2.1 s hs).2

/-- Curves in grid position are embedded and pairwise disjoint: continuous closed curves in grid
position through columns on different components take the same value only at parameters of the
same curve that differ by a multiple of `2π`. -/
theorem isGridCurve_injective {G : Diagram n} {start : Fin l → Fin n}
    {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)} (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsGridCurve (start k) (γ k)) (hc : ∀ k, Continuous (γ k))
    (hper : ∀ k, Function.Periodic (γ k) (2 * Real.pi)) {k k' : Fin l} {s s' : ℝ}
    (hss : γ k s = γ k' s') : k = k' ∧ ∃ j : ℤ, s - s' = j * (2 * Real.pi) :=
  Diagram.injective_of_isGridCurve hstart h hc hper hss

/-- A presented link may be read off from any link in grid position, and curves in grid position
draw each segment of the picture once: closed curves in grid position through columns on
different components repeat no point, and a link in grid position is presented by its
diagram. -/
theorem presentsAt_and_isGridCurve_injective {G : Diagram n} {start : Fin l → Fin n} :
    (∀ {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)}, Function.Injective (G.comp ∘ start) →
      (∀ k, G.IsGridCurve (start k) (γ k)) → (∀ k, Continuous (γ k)) →
      (∀ k, Function.Periodic (γ k) (2 * Real.pi)) → ∀ {k k' : Fin l} {s s' : ℝ},
      γ k s = γ k' s' → k = k' ∧ ∃ j : ℤ, s - s' = j * (2 * Real.pi)) ∧
      ∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, G.IsGridLink L start →
        G.PresentsAt start L.toSphere :=
  ⟨fun hstart h hc hper _ _ _ _ hss => Diagram.injective_of_isGridCurve hstart h hc hper hss,
    fun L h => ⟨L, h, Knot.Link.IsotopicB.refl _⟩⟩

/-- Two links of `ℝ³` in grid position for the same grid diagram, through the same columns, are
isotopic. -/
theorem isGridCurve_isotopic {G : Diagram n} {start : Fin l → Fin n}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hstart : Function.Injective (G.comp ∘ start)) (h : ∀ k, G.IsGridCurve (start k) (L k))
    (h' : ∀ k, G.IsGridCurve (start k) (L' k)) : L.IsotopicB L' :=
  Diagram.isotopic_of_isGridCurve hstart h h'

/-- A link of `ℝ³` in grid position, seen in the 3-sphere, has the grid presentation. -/
theorem presentsAt_toSphere {G : Diagram n} {start : Fin l → Fin n}
    (hstart : Function.Bijective (G.comp ∘ start))
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (h : ∀ k, G.IsGridCurve (start k) (L k)) : G.PresentsAt start L.toSphere :=
  Diagram.presentsAt_toSphere hstart h

/-- The link presented by a grid diagram is unique up to isotopy: two links with the same grid
presentation, their components running through the same marked columns, are isotopic. -/
theorem presentsAt_isotopic {G : Diagram n} {start : Fin l → Fin n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (h' : G.PresentsAt start K') : K.IsotopicB K' :=
  h.isotopic h'

/-- Only the components of the marked columns matter: two links presented by the same grid
diagram, with marked columns on the same components of the diagram, are isotopic. -/
theorem presentsAt_isotopic_of_comp_eq {G : Diagram n} {start start' : Fin l → Fin n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (h' : G.PresentsAt start' K')
    (hc : ∀ k, G.comp (start k) = G.comp (start' k)) : K.IsotopicB K' :=
  h.isotopic_of_comp_eq h' hc

/-- Renumbering the components of the link renumbers the marked columns. -/
theorem presentsAt_reindex {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (σ : Equiv.Perm (Fin l)) :
    G.PresentsAt (start ∘ σ) (K.reindex σ) :=
  h.reindex σ

/-- The oriented link presented by a grid diagram is unique: two links with a grid presentation
given by the same diagram are equivalent as oriented links, that is, isotopic after a renumbering
of the components. -/
theorem presents_equivalent {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) (h' : G.Presents K') : K.Equivalent K' :=
  h.equivalent h'

/-- The knot presented by a grid diagram is unique up to isotopy. -/
theorem presents_isotopic {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) (h' : G.Presents K') : K.IsotopicB K' :=
  h.isotopic h'

/-- A link equivalent, as an oriented link, to a link with a grid presentation has the same grid
presentation: the notion does not depend on the numbering of the components. -/
theorem presents_of_equivalent {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) (hK : K.Equivalent K') : G.Presents K' :=
  h.of_equivalent hK

/-- A link isotopic to a link with a grid presentation with marked columns has the same grid
presentation, with the same marked columns. -/
theorem presentsAt_of_isotopic {G : Diagram n} {start : Fin l → Fin n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) (hK : K.IsotopicB K') : G.PresentsAt start K' :=
  h.of_isotopic hK

/-- A link isotopic to a link with a grid presentation has the same grid presentation. -/
theorem presents_of_isotopic {G : Diagram n}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) (hK : K.IsotopicB K') : G.Presents K' :=
  h.of_isotopic hK

/-- The two notions agree: a link has a grid presentation if and only if it has one in which
some columns, one on each component, are marked in the order of its components. -/
theorem presents_iff_exists_presentsAt {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.Presents K ↔ ∃ start : Fin l → Fin n, G.PresentsAt start K :=
  Diagram.presents_iff_exists_presentsAt

/-- A grid presentation with marked columns is a grid presentation. -/
theorem presentsAt_presents {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) : G.Presents K :=
  h.presents

/-- The marked columns of a grid presentation lie on different components of the diagram, one
on each: they match the components of the link with the components of the diagram. -/
theorem presentsAt_bijective {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) : Function.Bijective (G.comp ∘ start) :=
  h.bijective

/-- The marked columns number the components of the diagram: there is exactly one bijection from
the components of the diagram to `Fin l` that sends the component of the `i`-th marked column to
`i`. -/
theorem presentsAt_existsUnique_equiv {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) :
    ∃! e : G.Component ≃ Fin l, ∀ i, e (G.comp (start i)) = i := by
  have hb := h.bijective
  refine ⟨(Equiv.ofBijective _ hb).symm, fun i => ?_, fun e' he' => ?_⟩
  · exact (Equiv.ofBijective _ hb).symm_apply_apply i
  · ext c
    obtain ⟨i, rfl⟩ := hb.surjective c
    have h1 : (Equiv.ofBijective _ hb).symm ((G.comp ∘ start) i) = i :=
      (Equiv.ofBijective _ hb).symm_apply_apply i
    rw [h1]
    exact congrArg Fin.val (he' i)

/-- A link with a grid presentation has as many components as the diagram. -/
theorem presents_card_eq {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : Fintype.card G.Component = l :=
  h.card_eq

/-- Non-example: a grid diagram does not present a link with another number of components. -/
theorem not_presents_of_card_ne {G : Diagram n}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (h : Fintype.card G.Component ≠ l) : ¬ G.Presents K :=
  fun hK => h hK.card_eq

/-- Non-example: the mirror image of a curve in grid position is not in grid position: its
vertical segments are the underpasses. -/
theorem not_isGridCurve_mirror {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : G.IsGridCurve i c) : ¬ G.IsGridCurve i fun s => Knot.mirrorMap (c s) := by
  intro h'
  have he := Diagram.partLength_pos G i
  have hs : Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2 ∈
      Set.Ioo (2 * ((0 : ℤ) : ℝ) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * ((0 : ℤ) : ℝ) + 1) * (Real.pi / Function.minimalPeriod G.next i)) := by
    constructor <;> push_cast <;> linarith
  have h1 := ((h 0).2.1 _ hs).2
  have h2 : 0 < Knot.mirrorMap (c (Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2)) 2 :=
    ((h' 0).2.1 _ hs).2
  have h3 : Knot.mirrorMap (c (Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2)) 2 =
      -c (Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2) 2 := by
    rw [Knot.mirrorMap_apply]
    rfl
  linarith

/-- Non-example: a curve in grid position run backwards is not in grid position. -/
theorem not_isGridCurve_reverse {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : G.IsGridCurve i c) : ¬ G.IsGridCurve i fun s => c (-s) := by
  intro h'
  have he := Diagram.partLength_pos G i
  have hs : Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2 ∈
      Set.Ioo (2 * ((0 : ℤ) : ℝ) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * ((0 : ℤ) : ℝ) + 1) * (Real.pi / Function.minimalPeriod G.next i)) := by
    constructor <;> push_cast <;> linarith
  have hs' : -(Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2) ∈
      Set.Ioo ((2 * ((-1 : ℤ) : ℝ) + 1) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * ((-1 : ℤ) : ℝ) + 2) * (Real.pi / Function.minimalPeriod G.next i)) := by
    constructor <;> push_cast <;> linarith
  have h1 := ((h (-1)).2.2.2 _ hs').2
  have h2 : 0 < c (-(Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2)) 2 :=
    ((h' 0).2.1 _ hs).2
  linarith

/-- Non-example: the orientation matters.  A curve in grid position for a grid diagram is not in
grid position for the diagram `G'` with the two kinds of decorations exchanged, in which the
vertical segments run the other way. -/
theorem not_isGridCurve_exchange {G G' : Diagram n} (hO : G'.O = G.X) (hX : G'.X = G.O)
    {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : G.IsGridCurve i c) :
    ¬ G'.IsGridCurve i c := by
  intro h'
  have he := Diagram.partLength_pos G i
  have he' := Diagram.partLength_pos G' i
  have hm : 0 < min (Real.pi / (Function.minimalPeriod G.next i : ℝ))
      (Real.pi / (Function.minimalPeriod G'.next i : ℝ)) := lt_min he he'
  have hs : min (Real.pi / (Function.minimalPeriod G.next i : ℝ))
      (Real.pi / (Function.minimalPeriod G'.next i : ℝ)) / 2 ∈
      Set.Ioo (2 * ((0 : ℤ) : ℝ) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * ((0 : ℤ) : ℝ) + 1) * (Real.pi / Function.minimalPeriod G.next i)) := by
    have := min_le_left (Real.pi / (Function.minimalPeriod G.next i : ℝ))
      (Real.pi / (Function.minimalPeriod G'.next i : ℝ))
    constructor <;> push_cast <;> linarith
  have hs' : min (Real.pi / (Function.minimalPeriod G.next i : ℝ))
      (Real.pi / (Function.minimalPeriod G'.next i : ℝ)) / 2 ∈
      Set.Ioo (2 * ((0 : ℤ) : ℝ) * (Real.pi / Function.minimalPeriod G'.next i))
        ((2 * ((0 : ℤ) : ℝ) + 1) * (Real.pi / Function.minimalPeriod G'.next i)) := by
    have := min_le_right (Real.pi / (Function.minimalPeriod G.next i : ℝ))
      (Real.pi / (Function.minimalPeriod G'.next i : ℝ))
    constructor <;> push_cast <;> linarith
  have h1 := ((h 0).2.1 _ hs).1
  have h2 := ((h' 0).2.1 _ hs').1
  rw [zpow_zero, Equiv.Perm.one_apply] at h1 h2
  rw [hO, hX] at h2
  linarith

/-- Value: the orientation rule.  A link with the grid presentation `G` at the marked columns is
isotopic to a link of `ℝ³` whose `k`-th component is at the centre of the square of the `X` of
the column `marked k` at time `0`, at the centre of the square of the `O` of that column after
one part, of length `p`, and at the centre of the square of the `X` of the next column, in the
row of that `O`, after two parts: it runs from the `X` to the `O` in its columns and from the
`O` to the `X` in its rows. -/
theorem presentsAt_exists_corners {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt start K) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, L.toSphere.IsotopicB K ∧
      ∀ (k : Fin l) (p : ℝ), p = Real.pi / Function.minimalPeriod G.next (start k) →
        L k 0 = !₂[((start k : ℕ) : ℝ) + 1 / 2, (G.X (start k) : ℕ) + 1 / 2, 0] ∧
        L k p = !₂[((start k : ℕ) : ℝ) + 1 / 2, (G.O (start k) : ℕ) + 1 / 2, 0] ∧
        L k (2 * p) =
          !₂[((G.next (start k) : ℕ) : ℝ) + 1 / 2, (G.O (start k) : ℕ) + 1 / 2, 0] := by
  obtain ⟨L, hL, hiso⟩ := h
  refine ⟨L, hiso, fun k p hp => ?_⟩
  subst hp
  have hk := hL.2 k
  have hc : Continuous (L k) := (L.contMDiff' k).continuous
  have h0 := isGridCurve_apply_two_corner hk hc 0
  have h1 := isGridCurve_apply_two_corner hk hc 1
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, one_mul, Int.cast_one, mul_one] at h0 h1
  have key : ∀ (v : EuclideanSpace ℝ (Fin 3)) (a b : ℝ), v 0 = a → v 1 = b → v 2 = 0 →
      v = !₂[a, b, 0] := by
    intro v a b h0 h1 h2
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  exact ⟨key _ _ _ (isGridCurve_apply_zero hk).1 (isGridCurve_apply_zero hk).2 h0.1,
    key _ _ _ (isGridCurve_apply_partLength hk).1 (isGridCurve_apply_partLength hk).2 h0.2,
    key _ _ _ (isGridCurve_apply_two_partLength hk).1 (isGridCurve_apply_two_partLength hk).2
      h1.1⟩

end LinkSanity

end Grid
