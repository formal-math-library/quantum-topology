/-
Tests for the Khovanov cohomology groups of a link.
-/
import Canon.Khovanov.LinkCohomology
import Canon.Khovanov.Homology.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.DegreeVanishing
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Tests for the Khovanov cohomology of a link

`Knot.Link.khovanovCohomology` is read off one diagram of the link.  The tests prove that every
oriented diagram of the link gives the same group up to isomorphism, so that the diagram used
does not matter, and that isotopic links have isomorphic groups.  They compute the groups of the
empty link, the unknot, two unlinked circles and the Hopf link, and use them to tell the Hopf
link from two unlinked circles.
-/

namespace Knot

namespace Link

namespace KhovanovCohomologySanity

open scoped Manifold

open Diagram Diagram.Example KhovanovB

/-- The diagram from which `Knot.Link.khovanovCohomology` is read is a diagram of the link. -/
theorem isDiagramOf_choose {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (PD.exists_isDiagramOf_link K).choose.IsDiagramOf
      (PD.exists_isDiagramOf_link K).choose_spec.choose K :=
  (PD.exists_isDiagramOf_link K).choose_spec.choose_spec

/-- Link to the notion on diagrams, and the choice is harmless: for every oriented diagram
`(D, o)` of the link `K`, the group `Kh^{i,j}(K)` is isomorphic to the Khovanov homology
`H^{i,j}` of `(D, o)` over the integers. -/
theorem khovanovCohomology_addEquiv_homology {n : ℕ}
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation)
    (h : D.IsDiagramOf o K) (i j : ℤ) :
    Nonempty (K.khovanovCohomology i j ≃+ homology ℤ D o i j) := by
  obtain ⟨e⟩ := nonempty_homologyEquiv_of_planarChain ℤ ((isDiagramOf_choose K).planarChain h) i j
  exact ⟨e.toAddEquiv⟩

/-- Property. Isotopic links have isomorphic Khovanov cohomology groups in every bidegree: the
groups are invariants of the oriented link. -/
theorem khovanovCohomology_addEquiv_of_isotopic {n : ℕ}
    (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : K.IsotopicB K') (i j : ℤ) :
    Nonempty (K.khovanovCohomology i j ≃+ K'.khovanovCohomology i j) := by
  obtain ⟨e⟩ := khovanovCohomology_addEquiv_homology K' _ _
    ((isDiagramOf_choose K).of_isotopic h) i j
  exact ⟨e.symm⟩

/-- Property. The groups of a link with a diagram with `N` crossings vanish in the cohomological
degrees outside the range from `-N` to `N`. -/
theorem subsingleton_khovanovCohomology_of_numCrossings_lt {n : ℕ}
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation)
    (h : D.IsDiagramOf o K) (i j : ℤ) (hi : (D.numCrossings : ℤ) < |i|) :
    Subsingleton (K.khovanovCohomology i j) := by
  obtain ⟨a⟩ := khovanovCohomology_addEquiv_homology K D o h i j
  have : Subsingleton (homology ℤ D o i j) := by
    rcases lt_abs.1 hi with h1 | h1
    · exact subsingleton_homology_of_gt ℤ D o j h1
    · exact subsingleton_homology_of_lt ℤ D o j (by omega)
  exact a.toEquiv.subsingleton

/-- Value. The empty link has `Kh = ℤ` in the bidegree `(0, 0)` and zero in every other
bidegree. -/
theorem khovanovCohomology_unlink_zero :
    Nonempty ((Knot.unlink 0).khovanovCohomology 0 0 ≃+ ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) → Subsingleton ((Knot.unlink 0).khovanovCohomology i j) := by
  obtain ⟨o⟩ : Nonempty (Example.unlink 0).Orientation := ⟨unlinkOrientation 0 fun _ => true⟩
  have hD : (Example.unlink 0).IsDiagramOf o (Knot.unlink 0) :=
    (PD.PresentsSanity.isDiagramOf_unlink_iff 0 _ _).2 (IsotopicB.refl _)
  have key (i j : ℤ) := khovanovCohomology_addEquiv_homology _ _ _ hD i j
  obtain ⟨⟨e⟩, h0⟩ := HomologySanity.homology_empty ℤ o
  refine ⟨?_, fun i j hij => ?_⟩
  · obtain ⟨a⟩ := key 0 0
    exact ⟨a.trans e.toAddEquiv⟩
  · obtain ⟨a⟩ := key i j
    have := h0 i j hij
    exact a.toEquiv.subsingleton

/-- Value. The unknot has `Kh = ℤ` in the bidegrees `(0, 1)` and `(0, -1)`, and zero in every
other bidegree. -/
theorem khovanovCohomology_unknot :
    Nonempty (Knot.unknot.khovanovCohomology 0 1 ≃+ ℤ) ∧
      Nonempty (Knot.unknot.khovanovCohomology 0 (-1) ≃+ ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 1) ∧ (i, j) ≠ (0, -1) →
        Subsingleton (Knot.unknot.khovanovCohomology i j) := by
  obtain ⟨o⟩ : Nonempty Example.unknot.Orientation := ⟨unlinkOrientation 1 fun _ => true⟩
  have hD : Example.unknot.IsDiagramOf o Knot.unknot := PD.PresentsSanity.isDiagramOf_unknot o
  have key (i j : ℤ) := khovanovCohomology_addEquiv_homology _ _ _ hD i j
  obtain ⟨⟨e1⟩, ⟨e2⟩⟩ := HomologySanity.homology_unknot ℤ o
  refine ⟨?_, ?_, fun i j hij => ?_⟩
  · obtain ⟨a⟩ := key 0 1
    exact ⟨a.trans e1.toAddEquiv⟩
  · obtain ⟨a⟩ := key 0 (-1)
    exact ⟨a.trans e2.toAddEquiv⟩
  · obtain ⟨a⟩ := key i j
    have := HomologySanity.homology_unknot_eq_zero ℤ o i j hij
    exact a.toEquiv.subsingleton

/-- Failure. The group of the unknot in the bidegree `(0, 0)` is not infinite cyclic: the two
classes of the unknot sit in the quantum degrees `1` and `-1`. -/
theorem not_khovanovCohomology_unknot_zero_zero :
    ¬ Nonempty (Knot.unknot.khovanovCohomology 0 0 ≃+ ℤ) := by
  have := khovanovCohomology_unknot.2.2 0 0 (by decide)
  exact not_nonempty_addEquiv_int_of_subsingleton

/-- Value. Every trivial knot has the groups of the unknot. -/
theorem khovanovCohomology_of_isotopic_unknot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB Knot.unknot) :
    Nonempty (K.khovanovCohomology 0 1 ≃+ ℤ) ∧ Nonempty (K.khovanovCohomology 0 (-1) ≃+ ℤ) := by
  obtain ⟨e1⟩ := khovanovCohomology_addEquiv_of_isotopic K _ h 0 1
  obtain ⟨e2⟩ := khovanovCohomology_addEquiv_of_isotopic K _ h 0 (-1)
  obtain ⟨⟨a1⟩, ⟨a2⟩, -⟩ := khovanovCohomology_unknot
  exact ⟨⟨e1.trans a1⟩, ⟨e2.trans a2⟩⟩

/-- Value. Two unlinked circles have `Kh = ℤ` in the bidegrees `(0, -2)` and `(0, 2)`, `ℤ²` in
the bidegree `(0, 0)`, and zero in every other bidegree. -/
theorem khovanovCohomology_unlink_two :
    Nonempty ((Knot.unlink 2).khovanovCohomology 0 (-2) ≃+ ℤ) ∧
      Nonempty ((Knot.unlink 2).khovanovCohomology 0 0 ≃+ ℤ × ℤ) ∧
      Nonempty ((Knot.unlink 2).khovanovCohomology 0 2 ≃+ ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, -2) ∧ (i, j) ≠ (0, 0) ∧ (i, j) ≠ (0, 2) →
        Subsingleton ((Knot.unlink 2).khovanovCohomology i j) := by
  obtain ⟨o⟩ : Nonempty (Example.unlink 2).Orientation := ⟨unlinkOrientation 2 fun _ => true⟩
  have hD : (Example.unlink 2).IsDiagramOf o (Knot.unlink 2) :=
    (PD.PresentsSanity.isDiagramOf_unlink_iff 2 _ _).2 (IsotopicB.refl _)
  have key (i j : ℤ) := khovanovCohomology_addEquiv_homology _ _ _ hD i j
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := HomologySanity.homology_unlink_two ℤ o
  refine ⟨?_, ?_, ?_, fun i j hij => ?_⟩
  · obtain ⟨a⟩ := key 0 (-2)
    exact ⟨a.trans e1.toAddEquiv⟩
  · obtain ⟨a⟩ := key 0 0
    exact ⟨a.trans e2.toAddEquiv⟩
  · obtain ⟨a⟩ := key 0 2
    exact ⟨a.trans e3.toAddEquiv⟩
  · obtain ⟨a⟩ := key i j
    have := HomologySanity.homology_unlink_two_eq_zero ℤ o i j hij
    exact a.toEquiv.subsingleton

/-- Value. The Hopf link `Knot.hopfLink`, whose components have linking number `-1`, has
`Kh = ℤ` in the bidegrees `(0, 0)`, `(0, -2)`, `(-2, -4)` and `(-2, -6)`; the group in the
bidegree `(2, 4)`, where the Hopf link with linking number `1` has a class, is zero. -/
theorem khovanovCohomology_hopfLink :
    Nonempty (Knot.hopfLink.khovanovCohomology 0 0 ≃+ ℤ) ∧
      Nonempty (Knot.hopfLink.khovanovCohomology 0 (-2) ≃+ ℤ) ∧
      Nonempty (Knot.hopfLink.khovanovCohomology (-2) (-4) ≃+ ℤ) ∧
      Nonempty (Knot.hopfLink.khovanovCohomology (-2) (-6) ≃+ ℤ) ∧
      Subsingleton (Knot.hopfLink.khovanovCohomology 2 4) := by
  have hD := PD.PresentsSanity.isDiagramOf_hopfLink.1
  have key (i j : ℤ) := khovanovCohomology_addEquiv_homology _ _ _ hD i j
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, h5⟩ := HomologySanity.homology_hopf_neg ℤ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a⟩ := key 0 0
    exact ⟨a.trans e1.toAddEquiv⟩
  · obtain ⟨a⟩ := key 0 (-2)
    exact ⟨a.trans e2.toAddEquiv⟩
  · obtain ⟨a⟩ := key (-2) (-4)
    exact ⟨a.trans e3.toAddEquiv⟩
  · obtain ⟨a⟩ := key (-2) (-6)
    exact ⟨a.trans e4.toAddEquiv⟩
  · obtain ⟨a⟩ := key 2 4
    exact a.toEquiv.subsingleton

/-- Use. Khovanov cohomology tells the Hopf link from two unlinked circles: in the bidegree
`(-2, -4)` the first has the group `ℤ` and the second the zero group, so the two links are not
isotopic. -/
theorem not_isotopic_hopfLink_unlink_two : ¬ Knot.hopfLink.IsotopicB (Knot.unlink 2) := by
  intro h
  obtain ⟨e⟩ := khovanovCohomology_addEquiv_of_isotopic _ _ h (-2) (-4)
  obtain ⟨a⟩ := khovanovCohomology_hopfLink.2.2.1
  have := khovanovCohomology_unlink_two.2.2.2 (-2) (-4) (by decide)
  exact not_nonempty_addEquiv_int_of_subsingleton ⟨e.symm.trans a⟩

/-! ### The trefoil -/

set_option maxRecDepth 100000 in
/-- The standard code of the right-handed trefoil is a relabelling of Bar-Natan's code
`X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]`. -/
theorem iso_trefoilRight_trefoil : Example.trefoilRight.Iso BasicSanity.trefoil := by
  decide +kernel

/-- The three crossings of the standard diagram of the right-handed trefoil are positive. -/
theorem card_sign_trefoilRight :
    (Finset.univ.filter fun c : Fin trefoilRight.numCrossings =>
        trefoilRight.sign trefoilRightOrientation c = 1).card = 3 ∧
      (Finset.univ.filter fun c : Fin trefoilRight.numCrossings =>
        trefoilRight.sign trefoilRightOrientation c = -1).card = 0 := by
  decide

/-- The group of the right-handed trefoil knot in the bidegree `(i, j)` is the homology of the
bracket of Bar-Natan's code in height `i` and degree `j - 3`. -/
theorem khovanovCohomology_rightTrefoil_addEquiv (i j : ℤ) :
    Nonempty (Knot.rightTrefoil.khovanovCohomology i j ≃+
      bracketHomology ℤ BasicSanity.trefoil i (j - 3)) := by
  obtain ⟨a⟩ := khovanovCohomology_addEquiv_homology _ _ _
    PD.PresentsSanity.isDiagramOf_rightTrefoil.1 i j
  obtain ⟨hp, hn⟩ := card_sign_trefoilRight
  have b := HomologySanity.homologyEquiv ℤ trefoilRight trefoilRightOrientation i j i (j - 3)
    (by rw [hn]; simp) (by rw [hn, hp]; simp)
  obtain ⟨c⟩ := HomologySanity.bracketHomology_iso ℤ _ _ iso_trefoilRight_trefoil (by decide)
    i (j - 3)
  exact ⟨a.trans (b.toAddEquiv.trans c.symm.toAddEquiv)⟩

/-- Value. The right-handed trefoil knot has `Kh = ℤ` in the bidegrees `(0, 1)`, `(0, 3)`,
`(2, 5)` and `(3, 9)`, and the torsion group `ℤ/2` in the bidegree `(3, 7)`. -/
theorem khovanovCohomology_rightTrefoil :
    Nonempty (Knot.rightTrefoil.khovanovCohomology 0 1 ≃+ ℤ) ∧
      Nonempty (Knot.rightTrefoil.khovanovCohomology 0 3 ≃+ ℤ) ∧
      Nonempty (Knot.rightTrefoil.khovanovCohomology 2 5 ≃+ ℤ) ∧
      Nonempty (Knot.rightTrefoil.khovanovCohomology 3 9 ≃+ ℤ) ∧
      Nonempty (Knot.rightTrefoil.khovanovCohomology 3 7 ≃+ ZMod 2) := by
  obtain ⟨a1⟩ := khovanovCohomology_rightTrefoil_addEquiv 0 1
  obtain ⟨a2⟩ := khovanovCohomology_rightTrefoil_addEquiv 0 3
  obtain ⟨a3⟩ := khovanovCohomology_rightTrefoil_addEquiv 2 5
  obtain ⟨a4⟩ := khovanovCohomology_rightTrefoil_addEquiv 3 9
  obtain ⟨a5⟩ := khovanovCohomology_rightTrefoil_addEquiv 3 7
  obtain ⟨e1⟩ := HomologySanity.bracketHomology_trefoil_0_neg2 ℤ
  obtain ⟨e2⟩ := HomologySanity.bracketHomology_trefoil_0_0 ℤ
  obtain ⟨e3⟩ := HomologySanity.bracketHomology_trefoil_2_2 ℤ
  obtain ⟨e4⟩ := HomologySanity.bracketHomology_trefoil_3_6 ℤ
  obtain ⟨e5⟩ := HomologySanity.bracketHomology_trefoil_3_4 ℤ
  exact ⟨⟨a1.trans e1.toAddEquiv⟩, ⟨a2.trans e2.toAddEquiv⟩, ⟨a3.trans e3.toAddEquiv⟩,
    ⟨a4.trans e4.toAddEquiv⟩,
    ⟨a5.trans (e5.toAddEquiv.trans (Int.quotientSpanNatEquivZMod 2).toAddEquiv)⟩⟩

/-- Use. Khovanov cohomology tells the right-handed trefoil from the unknot: in the bidegree
`(3, 9)` the trefoil has the group `ℤ` and the unknot the zero group. -/
theorem not_isotopic_rightTrefoil_unknot : ¬ Knot.rightTrefoil.IsotopicB Knot.unknot := by
  intro h
  obtain ⟨e⟩ := khovanovCohomology_addEquiv_of_isotopic _ _ h 3 9
  obtain ⟨a⟩ := khovanovCohomology_rightTrefoil.2.2.2.1
  have := khovanovCohomology_unknot.2.2 3 9 (by decide)
  exact not_nonempty_addEquiv_int_of_subsingleton ⟨e.symm.trans a⟩

end KhovanovCohomologySanity

end Link

end Knot
