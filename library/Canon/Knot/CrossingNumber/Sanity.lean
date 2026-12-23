/-
Tests for the crossing number of a link.
-/
import Canon.Knot.CrossingNumber
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Knot.crossingNumber`

* Every link has a plane diagram, so the crossing number is the least element of the set of the
  numbers of crossings of the diagrams of the link: it is a lower bound for the number of
  crossings of every diagram, and it is the number of crossings of some diagram.
* It is an isotopy invariant.
* Values: the unknot and the trivial links have crossing number zero.
* The minimum is not attained by every diagram: the figure eight is a diagram of the unknot with
  one crossing.
* A knot with crossing number at most two is trivial (the exercise following the definition in
  the source), so the crossing number of a knot vanishes exactly for the trivial knots and the
  crossing number of a nontrivial knot is at least three.
* Values: the two trefoils have crossing number three, and the standard diagram of the left
  trefoil is minimal.
* The crossing number does not change when the link is replaced by its mirror image, when all its
  components are reversed, or when its components are renumbered.
-/

namespace Knot

open scoped Manifold ContDiff

variable {n : ℕ}

/-- The crossing number of a link is at most the number of crossings of any of its diagrams. -/
theorem crossingNumber_le_of_isDiagramOf
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : Diagram.PlaneDiagram n} (h : D.IsDiagramOf L) : crossingNumber L ≤ D.crossingNumber :=
  Nat.sInf_le ⟨D, h, rfl⟩

/-- The crossing number of a link is the number of crossings of one of its diagrams: every link
has a plane diagram, so the minimum is attained. -/
theorem exists_isDiagramOf_crossingNumber_eq
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf L ∧ D.crossingNumber = crossingNumber L :=
  Nat.sInf_mem L.nonempty_setOf_crossingNumber

/-- A natural number is a lower bound for the crossing number of a link as soon as it is a lower
bound for the number of crossings of every diagram of the link. -/
theorem le_crossingNumber_of_forall_le
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {k : ℕ}
    (hk : ∀ D : Diagram.PlaneDiagram n, D.IsDiagramOf L → k ≤ D.crossingNumber) :
    k ≤ crossingNumber L := by
  obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq L
  rw [← hc]
  exact hk D hD

/-- The crossing number of a link is the least element of the set of the numbers of crossings of
its plane diagrams. -/
theorem isLeast_crossingNumber
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsLeast (Set.range fun D : {D : Diagram.PlaneDiagram n // D.IsDiagramOf L} =>
      D.1.crossingNumber) (crossingNumber L) := by
  constructor
  · obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq L
    exact ⟨⟨D, hD⟩, hc⟩
  · rintro _ ⟨⟨D, hD⟩, rfl⟩
    exact crossingNumber_le_of_isDiagramOf hD

/-- Isotopic links have the same plane diagrams. -/
theorem isDiagramOf_iff_of_isotopic
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (D : Diagram.PlaneDiagram n) : D.IsDiagramOf L ↔ D.IsDiagramOf L' := by
  constructor
  · rintro ⟨L'', h1, h2⟩
    exact ⟨L'', h.symm.trans h1, h2⟩
  · rintro ⟨L'', h1, h2⟩
    exact ⟨L'', h.trans h1, h2⟩

/-- The crossing number is an isotopy invariant. -/
theorem crossingNumber_eq_of_isotopic
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : crossingNumber L = crossingNumber L' := by
  unfold crossingNumber
  congr 1
  ext c
  exact exists_congr fun D => and_congr_left fun _ => isDiagramOf_iff_of_isotopic h D

/-- The crossing number of a link contained in the plane `z = 0` is zero. -/
theorem crossingNumber_eq_zero_of_flat
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hflat : ∀ i t, L i t 2 = 0) : crossingNumber L = 0 := by
  obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq_zero_of_flat L hflat
  exact Nat.le_zero.1 (hc ▸ crossingNumber_le_of_isDiagramOf hD)

/-- The crossing number of the unknot is zero. -/
theorem crossingNumber_unknot : crossingNumber unknot = 0 :=
  crossingNumber_eq_zero_of_flat unknot unknot_apply_two

/-- The crossing number of a trivial link is zero. -/
theorem crossingNumber_unlink (n : ℕ) : crossingNumber (unlink n) = 0 :=
  crossingNumber_eq_zero_of_flat (unlink n) (unlink_apply_two n)

/-- The crossing number of the curl `t ↦ (cos t, sin 2t, sin t)` is zero, although its own
projection has a crossing: the curl is isotopic to the unknot. -/
theorem crossingNumber_curl : crossingNumber curl = 0 :=
  (crossingNumber_eq_of_isotopic curl_isotopic_unknot).trans crossingNumber_unknot

/-- The minimum is not attained by every diagram: the figure eight is a diagram of the unknot
with more crossings than the crossing number of the unknot. -/
theorem crossingNumber_unknot_lt_curlDiagram :
    curlDiagram.IsDiagramOf unknot ∧ crossingNumber unknot < curlDiagram.crossingNumber := by
  rw [crossingNumber_unknot, crossingNumber_curlDiagram]
  exact ⟨curlDiagram_isDiagramOf_unknot, Nat.zero_lt_one⟩

/-- The crossing number of a link is zero exactly when the link has a diagram without
crossings. -/
theorem crossingNumber_eq_zero_iff
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    crossingNumber L = 0 ↔ ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf L ∧ D.crossingNumber = 0 := by
  constructor
  · intro h0
    obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq L
    exact ⟨D, hD, hc.trans h0⟩
  · rintro ⟨D, hD, hc⟩
    exact Nat.le_zero.1 (hc ▸ crossingNumber_le_of_isDiagramOf hD)

/-- A knot with crossing number at most two is trivial. -/
theorem isotopic_unknot_of_crossingNumber_le_two
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : crossingNumber K ≤ 2) : K.IsotopicB unknot := by
  obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq K
  exact hD.isotopic_unknot_of_crossingNumber_le_two (hc.trans_le h)

/-- The crossing number of a knot is zero exactly when the knot is trivial. -/
theorem crossingNumber_eq_zero_iff_isotopic_unknot
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    crossingNumber K = 0 ↔ K.IsotopicB unknot :=
  ⟨fun h => isotopic_unknot_of_crossingNumber_le_two K (h.trans_le (Nat.zero_le 2)),
    fun h => (crossingNumber_eq_of_isotopic h).trans crossingNumber_unknot⟩

/-- The crossing number of a nontrivial knot is at least three: no knot has crossing number one
or two. -/
theorem three_le_crossingNumber_of_not_isotopic_unknot
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ¬ K.IsotopicB unknot) : 3 ≤ crossingNumber K := by
  by_contra hlt
  exact h (isotopic_unknot_of_crossingNumber_le_two K (Nat.lt_succ_iff.1 (not_le.1 hlt)))

/-- The crossing number of the left trefoil is at least three. -/
theorem three_le_crossingNumber_leftTrefoil : 3 ≤ crossingNumber leftTrefoil :=
  three_le_crossingNumber_of_not_isotopic_unknot leftTrefoil not_isotopic_leftTrefoil_unknot

/-- The crossing number of the right trefoil is at least three. -/
theorem three_le_crossingNumber_rightTrefoil : 3 ≤ crossingNumber rightTrefoil :=
  three_le_crossingNumber_of_not_isotopic_unknot rightTrefoil not_isotopic_rightTrefoil_unknot

/-- The crossing number of the left trefoil is three: its standard diagram has three crossings,
and a knot with fewer crossings is trivial. -/
theorem crossingNumber_leftTrefoil : crossingNumber leftTrefoil = 3 :=
  le_antisymm
    ((crossingNumber_le_of_isDiagramOf Diagram.Example.trefoilPlane_isProjectionOf.isDiagramOf).trans
      Diagram.Example.trefoilPlane_crossingNumber.le)
    three_le_crossingNumber_leftTrefoil

/-- The standard diagram of the left trefoil is minimal: its number of crossings is the crossing
number of the left trefoil. -/
theorem crossingNumber_trefoilPlane_eq :
    Diagram.Example.trefoilPlane.crossingNumber = crossingNumber leftTrefoil :=
  Diagram.Example.trefoilPlane_crossingNumber.trans crossingNumber_leftTrefoil.symm

/-- The crossing number of the mirror image of a link is at most the crossing number of the
link: the mirror image of a minimal diagram is a diagram of the mirror image. -/
theorem crossingNumber_mirror_le
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    crossingNumber L.mirror ≤ crossingNumber L := by
  obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq L
  have h := crossingNumber_le_of_isDiagramOf hD.mirror
  rwa [Diagram.PlaneDiagram.crossingNumber_mirror, hc] at h

/-- A link and its mirror image have the same crossing number. -/
theorem crossingNumber_mirror
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    crossingNumber L.mirror = crossingNumber L := by
  have hmm : L.mirror.mirror = L := by
    ext i t j
    fin_cases j
    · rfl
    · rfl
    · show -(-(L i t 2)) = L i t 2
      exact neg_neg _
  refine le_antisymm (crossingNumber_mirror_le L) ?_
  have h := crossingNumber_mirror_le L.mirror
  rwa [hmm] at h

/-- The crossing number of the right trefoil is three. -/
theorem crossingNumber_rightTrefoil : crossingNumber rightTrefoil = 3 :=
  (crossingNumber_mirror leftTrefoil).trans crossingNumber_leftTrefoil

/-- A link and the link with all components reversed have the same crossing number. -/
theorem crossingNumber_reverse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    crossingNumber L.reverse = crossingNumber L := by
  have key : ∀ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      crossingNumber L'.reverse ≤ crossingNumber L' := by
    intro L'
    obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq L'
    have h := crossingNumber_le_of_isDiagramOf hD.reverse
    rwa [Diagram.PlaneDiagram.reverse, Diagram.PlaneDiagram.crossingNumber_reorient, hc] at h
  refine le_antisymm (key L) ?_
  have h := key L.reverse
  rwa [Link.reverse_reverse] at h

/-- Renumbering the components of a link does not change its crossing number. -/
theorem crossingNumber_reindex
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : crossingNumber (L.reindex σ) = crossingNumber L := by
  have key : ∀ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (τ : Equiv.Perm (Fin n)), crossingNumber (L'.reindex τ) ≤ crossingNumber L' := by
    intro L' τ
    obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_crossingNumber_eq L'
    have h := crossingNumber_le_of_isDiagramOf (hD.reindex τ)
    rwa [Diagram.PlaneDiagram.crossingNumber_reindex, hc] at h
  refine le_antisymm (key L σ) ?_
  have h := key (L.reindex σ) σ⁻¹
  rwa [Link.reindex_reindex, mul_inv_cancel, Link.reindex_one] at h

end Knot
