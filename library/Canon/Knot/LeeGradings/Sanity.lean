/-
Tests for the numbers `s_min` and `s_max` of a knot.
-/
import Canon.Knot.LeeGradings
import Canon.Khovanov.Rasmussen.Sanity
import Canon.Knot.Concordance
import Canon.Knot.SphereConnectedSum
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.DiagramIndependence
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Lee.ConcordanceInvariance
import Canon.Lemmas.Lee.ConnectSumKnot
import Canon.Lemmas.Lee.Positive

/-!
# Tests for `Knot.sMinMax`

Throughout, `unknot.toSphere` is the unknot of the three-sphere and `torusKnot p q h` is the
torus knot `T(p, q)` of the three-sphere.

* The pair of a knot is the pair `(s_min, s_max)` of every oriented diagram of the knot, so the
  diagram taken in the definition does not matter.
* For every diagram of the knot the two numbers are gradings of nonzero classes of Lee
  homology, every grading of a nonzero class lies between them, and the zero class has no
  grading.
* `s_max = s_min + 2`, and both numbers are odd.
* Values: `(-1, 1)` for the unknot; `((p - 1)(q - 1) - 1, (p - 1)(q - 1) + 1)` for the torus
  knot `T(p, q)`, so `(1, 3)` for the right-handed trefoil; `(-3, -1)` for the left-handed
  trefoil.
* Concordant knots, in particular isotopic knots, have the same pair.
-/

namespace Knot

open scoped Manifold

open FilteredComplex

variable {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : Diagram.PD} {o : D.Orientation}

/-! ### The pair does not depend on the diagram -/

/-- **The pair of a knot is the pair `(s_min, s_max)` of each of its oriented diagrams.** -/
theorem sMinMax_eq (hD : D.IsDiagramOfSphere o K) :
    sMinMax K = (KhovanovB.sMin D o, KhovanovB.sMax D o) := by
  have hC := (Diagram.PD.exists_isDiagramOfSphere_link K).choose_spec.choose_spec
  have hs := KhovanovB.rasmussenS_eq_of_isDiagramOfSphere hC hD
  have h1 := (KhovanovB.leeHomology_of_isPlanar
    (Diagram.PD.exists_isDiagramOfSphere_link K).choose_spec.choose
    hC.isPlanar hC.numComponents_eq).2.2.2.2.2.1
  have h2 := (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.2.2.2.1
  unfold KhovanovB.rasmussenS at hs h1 h2
  refine Prod.ext ?_ ?_
  · show KhovanovB.sMin _ _ = KhovanovB.sMin D o
    linarith
  · show KhovanovB.sMax _ _ = KhovanovB.sMax D o
    linarith

/-! ### The least and the greatest grading -/

/-- **The two numbers are the least and the greatest grading of a nonzero class.**  For every
oriented diagram of the knot, `s_min(K)` and `s_max(K)` are gradings of nonzero classes of the
Lee homology of the diagram, and the grading of every class lies between them. -/
theorem sMinMax_isLeast_isGreatest (hD : D.IsDiagramOfSphere o K) :
    IsLeast {i | ∃ x : KhovanovB.LeeHomology D,
        x ≠ 0 ∧ HasGrading (KhovanovB.leeFiltration D o) x i} (sMinMax K).1 ∧
      IsGreatest {i | ∃ x : KhovanovB.LeeHomology D,
        x ≠ 0 ∧ HasGrading (KhovanovB.leeFiltration D o) x i} (sMinMax K).2 := by
  rw [sMinMax_eq hD]
  obtain ⟨-, ⟨b, hb0, hb1⟩, -⟩ :=
    KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq
  exact ⟨⟨⟨b 0, b.ne_zero 0, hb0⟩,
      fun _ ⟨_, _, hx⟩ => KhovanovB.RasmussenSanity.sMin_le_of_hasGrading D o hx⟩,
    ⟨⟨b 1, b.ne_zero 1, hb1⟩,
      fun _ ⟨_, _, hx⟩ => KhovanovB.RasmussenSanity.le_sMax_of_hasGrading D o hx⟩⟩

/-- The zero class of Lee homology has no grading, so it does not count for the two numbers. -/
theorem not_hasGrading_zero_leeHomology (D : Diagram.PD) (o : D.Orientation) (i : ℤ) :
    ¬ HasGrading (KhovanovB.leeFiltration D o) (0 : KhovanovB.LeeHomology D) i :=
  KhovanovB.RasmussenSanity.not_hasGrading_zero_class D o i

/-- **`s_max(K) = s_min(K) + 2`.** -/
theorem sMinMax_snd_eq_fst_add_two
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (sMinMax K).2 = (sMinMax K).1 + 2 := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  rw [sMinMax_eq hD]
  exact (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.1

/-- Both numbers are odd. -/
theorem odd_sMinMax (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Odd (sMinMax K).1 ∧ Odd (sMinMax K).2 := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  rw [sMinMax_eq hD]
  have h := KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-! ### Values -/

/-- **The unknot: `s_min = -1` and `s_max = 1`.** -/
theorem sMinMax_unknot : sMinMax unknot.toSphere = (-1, 1) := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link unknot.toSphere
  have hU : IsSphereConnectedSum unknot.toSphere unknot.toSphere unknot.toSphere :=
    ⟨unknot, unknot, unknot, Link.IsotopicB.refl _, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      isConnectedSum_unknot_right unknot⟩
  have h0 := KhovanovB.rasmussenS_of_isSphereConnectedSum hU hD hD hD
  have h1 := (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.2.2.2.1
  unfold KhovanovB.rasmussenS at h0 h1
  rw [sMinMax_eq hD]
  refine Prod.ext ?_ ?_
  · show KhovanovB.sMin D o = -1
    linarith
  · show KhovanovB.sMax D o = 1
    linarith

/-- **The torus knots.**  For coprime `p ≥ 1` and `q ≥ 2` the numbers of the torus knot
`T(p, q)` are `(p - 1)(q - 1) - 1` and `(p - 1)(q - 1) + 1`. -/
theorem sMinMax_torusKnot {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    sMinMax (torusKnot (p : ℤ) (q : ℤ) h) =
      (((p : ℤ) - 1) * ((q : ℤ) - 1) - 1, ((p : ℤ) - 1) * ((q : ℤ) - 1) + 1) := by
  obtain ⟨P, o, hd, hpl, hc, hpos, hn, hO⟩ :=
    exists_isDiagramOfSphere_torusKnot_isPositive hp hq h
  have hs := KhovanovB.rasmussenS_of_isPositive o hpl hc hpos
  have h1 := (KhovanovB.leeHomology_of_isPlanar o hpl hc).2.2.2.2.2.1
  rw [hn, hO] at hs
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hs
  unfold KhovanovB.rasmussenS at hs h1
  rw [sMinMax_eq hd]
  refine Prod.ext ?_ ?_
  · show KhovanovB.sMin P o = _
    linarith
  · show KhovanovB.sMax P o = _
    linarith

/-- Concordant knots have the same pair. -/
theorem sMinMax_eq_of_concordant (h : Concordant K K') : sMinMax K = sMinMax K' := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨D', o', hD'⟩ := Diagram.PD.exists_isDiagramOfSphere_link K'
  have hs := KhovanovB.rasmussenS_eq_of_concordant h hD hD'
  have h1 := (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.2.2.2.1
  have h2 := (KhovanovB.leeHomology_of_isPlanar o' hD'.isPlanar hD'.numComponents_eq).2.2.2.2.2.1
  unfold KhovanovB.rasmussenS at hs h1 h2
  rw [sMinMax_eq hD, sMinMax_eq hD']
  refine Prod.ext ?_ ?_
  · show KhovanovB.sMin D o = KhovanovB.sMin D' o'
    linarith
  · show KhovanovB.sMax D o = KhovanovB.sMax D' o'
    linarith

/-- Isotopic knots have the same pair. -/
theorem sMinMax_eq_of_isotopic (h : K.IsotopicB K') : sMinMax K = sMinMax K' :=
  sMinMax_eq_of_concordant h.concordant

/-- The right-handed trefoil: `s_min = 1` and `s_max = 3`. -/
theorem sMinMax_rightTrefoil : sMinMax rightTrefoil.toSphere = (1, 3) := by
  rw [sMinMax_eq_of_isotopic (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))]
  have h := sMinMax_torusKnot (p := 3) (q := 2) (by norm_num) (by norm_num) (by decide)
  norm_num at h
  exact h

/-- The left-handed trefoil: `s_min = -3` and `s_max = -1`.  A connected sum of the two trefoils
is concordant to the unknot, and the invariant `s` is additive. -/
theorem sMinMax_leftTrefoil : sMinMax leftTrefoil.toSphere = (-3, -1) := by
  obtain ⟨J, hJ⟩ := exists_isConnectedSum leftTrefoil rightTrefoil
  have hc : Concordant J.toSphere unknot.toSphere :=
    (hJ.congr (Link.IsotopicB.refl _) rightTrefoil_isotopic_reverse
      (Link.IsotopicB.refl _)).concordant_unknot_of_mirror_reverse.toSphere
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link leftTrefoil.toSphere
  obtain ⟨D', o', hD'⟩ := Diagram.PD.exists_isDiagramOfSphere_link rightTrefoil.toSphere
  obtain ⟨E, e, hE⟩ := Diagram.PD.exists_isDiagramOfSphere_link J.toSphere
  obtain ⟨U, u, hU⟩ := Diagram.PD.exists_isDiagramOfSphere_link unknot.toSphere
  have hadd := KhovanovB.rasmussenS_of_isSphereConnectedSum
    ⟨leftTrefoil, rightTrefoil, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, hJ⟩ hD hD' hE
  have hconc := KhovanovB.rasmussenS_eq_of_concordant hc hE hU
  have hR := sMinMax_rightTrefoil
  have hUn := sMinMax_unknot
  rw [sMinMax_eq hD'] at hR
  rw [sMinMax_eq hU] at hUn
  have hR2 : KhovanovB.sMax D' o' = 3 := congrArg Prod.snd hR
  have hU2 : KhovanovB.sMax U u = 1 := congrArg Prod.snd hUn
  have h1 := (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.2.2.2.1
  unfold KhovanovB.rasmussenS at hadd hconc h1
  rw [sMinMax_eq hD]
  refine Prod.ext ?_ ?_
  · show KhovanovB.sMin D o = -3
    linarith
  · show KhovanovB.sMax D o = -1
    linarith

end Knot
