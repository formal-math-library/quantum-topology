/-
Tests for Rasmussen's invariant of a knot.
-/
import Canon.Knot.RasmussenInvariant
import Canon.Knot.Concordance
import Canon.Knot.FigureEight
import Canon.Knot.Positive
import Canon.Knot.Seifert
import Canon.Knot.Slice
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
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Lee.CanonicalGrading
import Canon.Lemmas.Lee.ConcordanceInvariance
import Canon.Lemmas.Lee.ConnectSumKnot
import Canon.Lemmas.Lee.KnotValues
import Canon.Lemmas.Lee.Positive

/-!
# Tests for `Knot.rasmussenInvariant`

Throughout, `unknot.toSphere` is the unknot of the three-sphere and `torusKnot p q h` is the
torus knot `T(p, q)` of the three-sphere.

* The invariant of a knot is the number `s` of every oriented diagram of the knot, so the
  diagram taken in the definition does not matter; it is `s_max - 1` and `s_min + 1` for every
  diagram, `s + 1` is the greatest grading of a nonzero class of every diagram, and it is even.
* Values: `0` for the unknot; `(p - 1)(q - 1)` for the torus knot `T(p, q)`, so `2` for the
  right-handed trefoil and `-2` for the left-handed trefoil; `0` for the figure-eight knot and
  for the square knots.
* For a positive knot the invariant is twice the genus, and twice the slice genus.
* The invariant is at most twice the slice genus in absolute value; it is the same for
  concordant knots, in particular for isotopic knots; it is additive under connected sum, and
  the reversed mirror image of a knot has the opposite invariant.
-/

namespace Knot

open scoped Manifold

variable {K K' K₁ K₂ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : Diagram.PD} {o : D.Orientation}

/-! ### The invariant does not depend on the diagram -/

/-- **The invariant of a knot is the number `s` of each of its oriented diagrams.** -/
theorem rasmussenInvariant_eq_rasmussenS (hD : D.IsDiagramOfSphere o K) :
    rasmussenInvariant K = KhovanovB.rasmussenS D o :=
  KhovanovB.rasmussenS_eq_of_isDiagramOfSphere
    (Diagram.PD.exists_isDiagramOfSphere_link K).choose_spec.choose_spec hD

/-- The invariant of a knot is `s_max - 1`, for the number `s_max` of any oriented diagram of
the knot. -/
theorem rasmussenInvariant_eq_sMax_sub_one (hD : D.IsDiagramOfSphere o K) :
    rasmussenInvariant K = KhovanovB.sMax D o - 1 :=
  rasmussenInvariant_eq_rasmussenS hD

/-- The invariant of a knot is `s_min + 1`, for the number `s_min` of any oriented diagram of
the knot. -/
theorem rasmussenInvariant_eq_sMin_add_one (hD : D.IsDiagramOfSphere o K) :
    rasmussenInvariant K = KhovanovB.sMin D o + 1 := by
  rw [rasmussenInvariant_eq_rasmussenS hD]
  exact (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.2.2.2.1

/-- **The supremum is attained on every diagram.**  For every oriented diagram of the knot, the
number `s(K) + 1` is the greatest grading of a nonzero class of the Lee homology of the diagram:
some nonzero class lies in the term of index `s(K) + 1` of the filtration and not in the next
one, and no nonzero class does so for a larger index.  So the set of gradings is non-empty and
bounded above. -/
theorem isGreatest_rasmussenInvariant_add_one (hD : D.IsDiagramOfSphere o K) :
    IsGreatest {i | ∃ x : KhovanovB.LeeHomology D, x ≠ 0 ∧
      x ∈ KhovanovB.leeFiltration D o i ∧ x ∉ KhovanovB.leeFiltration D o (i + 1)}
      (rasmussenInvariant K + 1) := by
  rw [rasmussenInvariant_eq_sMax_sub_one hD, sub_add_cancel]
  obtain ⟨-, ⟨b, -, hb⟩, -⟩ :=
    KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq
  exact ⟨⟨b 1, b.ne_zero 1, hb⟩, fun _ ⟨_, _, hx⟩ => KhovanovB.le_sMax_of_hasGrading o hx⟩

/-- **The invariant of a knot is even.** -/
theorem even_rasmussenInvariant
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Even (rasmussenInvariant K) := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  rw [rasmussenInvariant_eq_rasmussenS hD]
  exact (KhovanovB.leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq).2.2.2.2.2.2

/-! ### Concordance, isotopy and connected sum -/

/-- Concordant knots have the same invariant. -/
theorem rasmussenInvariant_eq_of_concordant (h : Concordant K K') :
    rasmussenInvariant K = rasmussenInvariant K' := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨D', o', hD'⟩ := Diagram.PD.exists_isDiagramOfSphere_link K'
  rw [rasmussenInvariant_eq_rasmussenS hD, rasmussenInvariant_eq_rasmussenS hD']
  exact KhovanovB.rasmussenS_eq_of_concordant h hD hD'

/-- Isotopic knots have the same invariant. -/
theorem rasmussenInvariant_eq_of_isotopic (h : K.IsotopicB K') :
    rasmussenInvariant K = rasmussenInvariant K' :=
  rasmussenInvariant_eq_of_concordant h.concordant

/-- **The invariant is additive under connected sum.** -/
theorem rasmussenInvariant_of_isSphereConnectedSum (h : IsSphereConnectedSum K₁ K₂ K) :
    rasmussenInvariant K = rasmussenInvariant K₁ + rasmussenInvariant K₂ := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨D₁, o₁, hD₁⟩ := Diagram.PD.exists_isDiagramOfSphere_link K₁
  obtain ⟨D₂, o₂, hD₂⟩ := Diagram.PD.exists_isDiagramOfSphere_link K₂
  rw [rasmussenInvariant_eq_rasmussenS hD, rasmussenInvariant_eq_rasmussenS hD₁,
    rasmussenInvariant_eq_rasmussenS hD₂]
  exact KhovanovB.rasmussenS_of_isSphereConnectedSum h hD₁ hD₂ hD

/-- The invariant of a connected sum of two knots of `ℝ³`, seen in the three-sphere, is the sum
of the invariants. -/
theorem rasmussenInvariant_of_isConnectedSum
    {k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum k₁ k₂ k) :
    rasmussenInvariant k.toSphere = rasmussenInvariant k₁.toSphere +
      rasmussenInvariant k₂.toSphere :=
  rasmussenInvariant_of_isSphereConnectedSum
    ⟨k₁, k₂, k, Link.IsotopicB.refl _, Link.IsotopicB.refl _, Link.IsotopicB.refl _, h⟩

/-! ### Values -/

/-- **The invariant of the unknot is zero.**  The unknot is a connected sum of itself with
itself, and the invariant is additive. -/
theorem rasmussenInvariant_unknot : rasmussenInvariant unknot.toSphere = 0 := by
  have h := rasmussenInvariant_of_isConnectedSum (isConnectedSum_unknot_right unknot)
  linarith

/-- **The invariant of a torus knot.**  For coprime `p ≥ 1` and `q ≥ 2` the invariant of the
torus knot `T(p, q)` is `(p - 1)(q - 1)`. -/
theorem rasmussenInvariant_torusKnot {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    rasmussenInvariant (torusKnot (p : ℤ) (q : ℤ) h) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
  obtain ⟨P, o, hd, hpl, hc, hpos, hn, hO⟩ :=
    exists_isDiagramOfSphere_torusKnot_isPositive hp hq h
  rw [rasmussenInvariant_eq_rasmussenS hd, KhovanovB.rasmussenS_of_isPositive o hpl hc hpos, hn,
    hO]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
  ring

/-- The invariant of the right-handed trefoil is `2`. -/
theorem rasmussenInvariant_rightTrefoil : rasmussenInvariant rightTrefoil.toSphere = 2 := by
  rw [rasmussenInvariant_eq_of_isotopic
    (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))]
  have h := rasmussenInvariant_torusKnot (p := 3) (q := 2) (by norm_num) (by norm_num)
    (by decide)
  norm_num at h
  exact h

/-- **The reversed mirror image has the opposite invariant.**  A connected sum of a knot of
`ℝ³` with its reversed mirror image is concordant to the unknot. -/
theorem rasmussenInvariant_mirror_reverse
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    rasmussenInvariant k.mirror.reverse.toSphere = -rasmussenInvariant k.toSphere := by
  obtain ⟨J, hJ⟩ := exists_isConnectedSum k k.mirror.reverse
  have h1 := rasmussenInvariant_of_isConnectedSum hJ
  have h2 := rasmussenInvariant_eq_of_concordant hJ.concordant_unknot_of_mirror_reverse.toSphere
  rw [rasmussenInvariant_unknot] at h2
  linarith

/-- The invariant of the left-handed trefoil is `-2`: the sign of the invariant tells the two
trefoils apart. -/
theorem rasmussenInvariant_leftTrefoil : rasmussenInvariant leftTrefoil.toSphere = -2 := by
  have h1 := rasmussenInvariant_mirror_reverse leftTrefoil
  have h2 : rasmussenInvariant leftTrefoil.mirror.reverse.toSphere = 2 :=
    (rasmussenInvariant_eq_of_isotopic
      (Link.isotopic_toSphere_iff.2 rightTrefoil_isotopic_reverse)).symm.trans
      rasmussenInvariant_rightTrefoil
  linarith

/-- The invariant of the figure-eight knot is zero: the knot is isotopic to its reversed mirror
image. -/
theorem rasmussenInvariant_figureEight : rasmussenInvariant figureEight.toSphere = 0 := by
  have h1 := rasmussenInvariant_mirror_reverse figureEight
  rw [← rasmussenInvariant_eq_of_isotopic
    (Link.isotopic_toSphere_iff.2 figureEight_isotopic_mirror_reverse)] at h1
  linarith

/-- The invariant of every square knot, a connected sum of the left and the right trefoil, is
zero. -/
theorem rasmussenInvariant_squareKnot
    (J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsConnectedSum leftTrefoil rightTrefoil J) : rasmussenInvariant J.toSphere = 0 := by
  rw [rasmussenInvariant_of_isConnectedSum h, rasmussenInvariant_leftTrefoil,
    rasmussenInvariant_rightTrefoil]
  norm_num

/-! ### The slice genus and positive knots -/

/-- **Rasmussen's bound.**  The invariant of a knot is at most twice its slice genus in
absolute value. -/
theorem abs_rasmussenInvariant_le_two_mul_sliceGenus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    |rasmussenInvariant K| ≤ 2 * (sliceGenus K : ℤ) := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  rw [rasmussenInvariant_eq_rasmussenS hD]
  exact KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere hD

/-- **For a positive knot the invariant is twice the genus**, and the genus is the slice
genus. -/
theorem rasmussenInvariant_of_isPositive (hK : IsPositive K) :
    rasmussenInvariant K = 2 * (genus K : ℤ) ∧
      rasmussenInvariant K = 2 * (sliceGenus K : ℤ) := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  have h := KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere hK hD
  rw [rasmussenInvariant_eq_rasmussenS hD]
  exact ⟨h.2 ▸ h.1, h.1⟩

end Knot
