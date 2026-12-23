/-
Tests for positive knots and links.
-/
import Canon.Knot.Positive
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TorusKnotDiagram

namespace Knot

namespace PositiveSanity

open scoped Manifold

/-! ### Examples -/

/-- The unknot is positive: its diagram without crossings has no negative crossing. -/
theorem isPositive_unknot : IsPositive Knot.unknot.toSphere :=
  Diagram.PD.exists_isDiagramOfSphere_unknot_isPositive

/-- The right-handed trefoil is a positive knot: its standard diagram has three positive
crossings. -/
theorem isPositive_rightTrefoil : IsPositive Knot.rightTrefoil.toSphere :=
  Diagram.PD.exists_isDiagramOfSphere_rightTrefoil_isPositive

/-- Torus knots are positive: for `p ≥ 1` and `q ≥ 2` coprime, the torus knot `T(p, q)` is the
closure of the braid `(σ₁ σ₂ ⋯ σ_{q-1}) ^ p` on `q` strands, and the diagram of this closed braid,
directed along the braid, has `(q - 1) p` crossings, all of them positive. -/
theorem isPositive_torusKnot {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) : IsPositive (Knot.torusKnot (p : ℤ) (q : ℤ) h) := by
  obtain ⟨P, o, hd, -, -, hpos, -⟩ := exists_isDiagramOfSphere_torusKnot_isPositive hp hq h
  exact ⟨P, o, hd, hpos⟩

/-- The trivial link with any number of components is positive. -/
theorem isPositive_unlink (n : ℕ) : IsPositive (Knot.unlink n).toSphere :=
  Diagram.PD.exists_isDiagramOfSphere_unlink_isPositive n

/-- The Hopf link `Knot.hopfLink`, whose two components have linking number `-1`, is not
positive: in every diagram of it the signs of the crossings between the two components add up to
`-2`. -/
theorem not_isPositive_hopfLink : ¬ IsPositive Knot.hopfLink.toSphere := by
  rintro ⟨P, o, h, hp⟩
  exact h.not_isPositive_hopfLink hp

/-- The left-handed trefoil is not a positive knot: the Jones polynomial of a positive knot has
no negative power of `t`, while that of the left-handed trefoil is
`-t ^ (-4) + t ^ (-3) + t ^ (-1)`.  Its mirror image, the right-handed trefoil, is positive, so
positivity tells a knot from its mirror image. -/
theorem not_isPositive_leftTrefoil : ¬ IsPositive Knot.leftTrefoil.toSphere := by
  rintro ⟨P, o, h, hp⟩
  exact h.not_isPositive_leftTrefoil hp

/-- A positive knot also has diagrams which are not positive: the unknot has a diagram with one
negative crossing.  So being positive asks for one positive diagram, not for all diagrams to be
positive. -/
theorem exists_not_isPositive_diagram_unlink_one :
    IsPositive (Knot.unlink 1).toSphere ∧
      ∃ (P : Diagram.PD) (o : P.Orientation),
        P.IsDiagramOfSphere o (Knot.unlink 1).toSphere ∧ ¬ P.IsPositive o :=
  ⟨isPositive_unlink 1, Diagram.PD.exists_isDiagramOfSphere_unlink_not_isPositive 0⟩

/-! ### Properties -/

/-- A link with a positive diagram is positive. -/
theorem isPositive_of_isDiagramOfSphere {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (P : Diagram.PD)
    (o : P.Orientation) (h : P.IsDiagramOfSphere o L) (hp : ∀ c, P.sign o c = 1) :
    IsPositive L :=
  ⟨P, o, h, hp⟩

/-- A link is positive exactly when it has a diagram whose writhe is its number of crossings. -/
theorem isPositive_iff_exists_writhe_eq {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsPositive L ↔ ∃ (P : Diagram.PD) (o : P.Orientation),
      P.IsDiagramOfSphere o L ∧ P.writhe o = P.numCrossings := by
  have key : ∀ (P : Diagram.PD) (o : P.Orientation),
      P.IsPositive o ↔ P.writhe o = P.numCrossings := by
    intro P o
    have hle : ∀ c : P.Crossing, P.sign o c ≤ 1 := by
      intro c
      unfold Diagram.PD.sign
      split_ifs <;> decide
    constructor
    · intro h
      unfold Diagram.PD.writhe
      rw [Finset.sum_congr rfl fun c _ => h c]
      simp [Diagram.PD.Crossing]
    · intro h c
      by_contra hc
      have hlt : P.sign o c < 1 := lt_of_le_of_ne (hle c) hc
      have h1 : ∑ c : P.Crossing, P.sign o c < ∑ _c : P.Crossing, (1 : ℤ) :=
        Finset.sum_lt_sum (fun c _ => hle c) ⟨c, Finset.mem_univ c, hlt⟩
      have h2 : ∑ _c : P.Crossing, (1 : ℤ) = P.numCrossings := by simp [Diagram.PD.Crossing]
      unfold Diagram.PD.writhe at h
      omega
  constructor
  · rintro ⟨P, o, h, hp⟩
    exact ⟨P, o, h, (key P o).1 hp⟩
  · rintro ⟨P, o, h, hw⟩
    exact ⟨P, o, h, (key P o).2 hw⟩

/-- Being positive is a property of the isotopy class of a link. -/
theorem isPositive_of_isotopic {n : ℕ}
    (L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.IsotopicB L') : IsPositive L ↔ IsPositive L' := by
  constructor
  · rintro ⟨P, o, hd, hp⟩
    exact ⟨P, o, hd.of_isotopic h, hp⟩
  · rintro ⟨P, o, hd, hp⟩
    exact ⟨P, o, hd.of_isotopic h.symm, hp⟩

/-- Reversing all the components of a link does not change whether it is positive.  For a knot
this says that being positive does not depend on the direction of the knot. -/
theorem isPositive_reverse {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsPositive L.reverse ↔ IsPositive L := by
  have key : ∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      IsPositive K → IsPositive K.reverse := by
    rintro K ⟨P, o, hd, hp⟩
    obtain ⟨o', ho'⟩ := o.exists_reverse
    exact ⟨P, o', hd.reverse ho', hp.of_out_eq_not ho'⟩
  constructor
  · intro h
    have h' := key _ h
    rwa [Link.reverse_reverse] at h'
  · exact key L

/-- For a knot, the source's case, the direction of the diagram does not matter either: a knot
is positive exactly when one of its diagrams has all crossings positive for each of its
directions. -/
theorem isPositive_knot_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsPositive K ↔ ∃ P : Diagram.PD, (∃ o : P.Orientation, P.IsDiagramOfSphere o K) ∧
      ∀ (o : P.Orientation) (c : P.Crossing), P.sign o c = 1 := by
  constructor
  · rintro ⟨P, o, hd, hp⟩
    exact ⟨P, ⟨o, hd⟩, fun o' => (hd.isPositive_iff_of_knot o').2 hp⟩
  · rintro ⟨P, ⟨o, hd⟩, hp⟩
    exact ⟨P, o, hd, hp o⟩

/-- The Jones polynomial of a positive knot, computed from any diagram of the knot, is a
polynomial in `t ^ (1 / 2)`: it has no negative powers of `t`.  The diagram need not be positive,
the Jones polynomial being the same for all diagrams of the knot. -/
theorem exists_jones_eq_toLaurent_of_isPositive
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : IsPositive K)
    (P : Diagram.PD) (o : P.Orientation) (h : P.IsDiagramOfSphere o K) :
    ∃ q : Polynomial ℤ, LinkPoly.jones P o = Polynomial.toLaurent q := by
  obtain ⟨P', o', h', hp⟩ := hK
  obtain ⟨q, hq⟩ := h'.exists_jones_eq_toLaurent hp
  exact ⟨q, (h.jones_eq h' (Link.IsotopicB.refl K)).trans hq⟩

/-- A positive link of `ℝ³` has total linking number at least zero. -/
theorem totalLinkingNumber_nonneg_of_isPositive {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : IsPositive L.toSphere) :
    0 ≤ L.totalLinkingNumber := by
  obtain ⟨P, o, hd, hp⟩ := h
  exact (Diagram.PD.isDiagramOfSphere_toSphere_iff.1 hd).totalLinkingNumber_nonneg hp

end PositiveSanity

end Knot
