/-
Tests for Montesinos links.
-/
import Canon.Knot.MontesinosLink
import Canon.Knot.Montesinos.Sanity
import Canon.Braid.ClosureDiagram.Sanity
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.MontesinosShift

/-!
# Tests for `Knot.IsMontesinosLink`

* For one component it is `Knot.IsMontesinos`.
* Examples: the trefoils, the pretzel knot `P(-2, 3, 3) = M(0; -1/2, 1/3, 1/3)` with three
  tangles, and the two-component link `M(0; 1/2, 1/2)`, a closed braid on two strands.
* Non-examples: the empty list, an integer among the fractions, the wrong direction of the half
  twists, the wrong number of components.
* The band of half twists may stand at either end of the row.
* Every datum has a link; the directions of the components do not matter.
* Moves on the data: an integer moves between the band and the tangle next to it, with continued
  fractions of up to four entries; the row may be permuted cyclically and reversed.
* Values: the closures of named braids as links with fractions `2/3`, `3/5` and with three
  components; the number of components of two links with three tangles.
* The mirror image is kept apart.
-/

namespace Knot

namespace MontesinosLinkSanity

open scoped Manifold

open Diagram

/-- For a knot, to be a Montesinos link is to be a Montesinos knot. -/
theorem isMontesinosLink_iff_isMontesinos
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (e : ℤ) (r : List ℚ) :
    IsMontesinosLink e r K ↔ IsMontesinos K e r :=
  and_congr_right fun _ => and_congr_left fun _ =>
    forall₂_congr fun x _ => ⟨fun h => by omega, fun h => by have := x.den_pos; omega⟩

/-- The left-handed trefoil is `M(-1; -1/2)` and the right-handed one `M(1; 1/2)`. -/
theorem isMontesinosLink_trefoils :
    IsMontesinosLink (-1) [-1 / 2] Knot.leftTrefoil.toSphere ∧
      IsMontesinosLink 1 [1 / 2] Knot.rightTrefoil.toSphere :=
  ⟨(isMontesinosLink_iff_isMontesinos _ _ _).2 MontesinosSanity.isMontesinos_leftTrefoil.2.2,
    (isMontesinosLink_iff_isMontesinos _ _ _).2 MontesinosSanity.isMontesinos_rightTrefoil.2.2⟩

/-- A Montesinos link with three rational tangles: the pretzel knot `M(0; -1/2, 1/3, 1/3)`. -/
theorem exists_isMontesinosLink_three :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsMontesinosLink 0 [-1 / 2, 1 / 3, 1 / 3] L.toSphere :=
  ⟨Knot.pretzelBraid,
    (isMontesinosLink_iff_isMontesinos _ _ _).2 MontesinosSanity.isMontesinos_pretzelBraid⟩

set_option maxRecDepth 100000 in
/-- A Montesinos link with two components: the closed braid with four equal letters on two strands is
`M(0; 1/2, 1/2)`, the pretzel link `P(2, 2)`. -/
theorem exists_isMontesinosLink_two_components :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      IsMontesinosLink 0 [1 / 2, 1 / 2] L.toSphere := by
  obtain ⟨m, L, -, hL⟩ :=
    Braid.ClosureDiagramSanity.exists_isClosedBraid_isDiagramOf (n := 2)
      (List.replicate 4 ((0 : Fin 1), true))
  have hi : (Braid.closureDiagram (n := 2) (List.replicate 4 ((0 : Fin 1), true))).Iso
      (montesinosOfRat 0 [1 / 2, 1 / 2]) := by decide +kernel
  obtain ⟨o, ho⟩ := MontesinosSanity.isDiagramOfSphere_of_iso
    (Diagram.PD.isDiagramOfSphere_toSphere_iff.2 hL) hi
  obtain rfl : m = 2 := by
    have h2 : (montesinosOfRat 0 [1 / 2, 1 / 2]).numComponentsB = 2 := by decide +kernel
    have h := ho.numComponents_eq
    omega
  refine ⟨L, by simp, ?_, o, ho⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

/-- The closed band of three half twists is a diagram of the left-handed trefoil, but the trefoil
is not a Montesinos link without rational tangles. -/
theorem not_isMontesinosLink_leftTrefoil_nil :
    (∃ o : (montesinosOfRat 3 []).Orientation,
      (montesinosOfRat 3 []).IsDiagramOfSphere o Knot.leftTrefoil.toSphere) ∧
      ¬ IsMontesinosLink 3 [] Knot.leftTrefoil.toSphere :=
  ⟨MontesinosSanity.not_isMontesinos_leftTrefoil_nil.1, fun h => h.1 rfl⟩

/-- There is at least one rational tangle. -/
theorem not_isMontesinosLink_nil {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (e : ℤ) :
    ¬ IsMontesinosLink e [] L :=
  fun h => h.1 rfl

/-- No fraction is an integer: the left-handed trefoil has the closure of the band of three half
twists as a diagram and is not `M(0; 3)`. -/
theorem not_isMontesinosLink_leftTrefoil_three :
    (∃ o : (montesinosOfRat 0 [3]).Orientation,
      (montesinosOfRat 0 [3]).IsDiagramOfSphere o Knot.leftTrefoil.toSphere) ∧
      ¬ IsMontesinosLink 0 [3] Knot.leftTrefoil.toSphere :=
  ⟨MontesinosSanity.not_isMontesinos_leftTrefoil_three.1, fun h =>
    MontesinosSanity.not_isMontesinos_leftTrefoil_three.2
      ((isMontesinosLink_iff_isMontesinos _ _ _).1 h)⟩

/-- The direction of the half twists matters: the diagram of `M(-1; -1/2)` is a diagram of the
left-handed trefoil, and this knot is not `M(1; -1/2)`. -/
theorem not_isMontesinosLink_leftTrefoil_one :
    (∃ o : (montesinosOfRat (-1) [-1 / 2]).Orientation,
      (montesinosOfRat (-1) [-1 / 2]).IsDiagramOfSphere o Knot.leftTrefoil.toSphere) ∧
      ¬ IsMontesinosLink 1 [-1 / 2] Knot.leftTrefoil.toSphere :=
  ⟨MontesinosSanity.isMontesinos_leftTrefoil.2.2.2.2, fun h =>
    MontesinosSanity.not_isMontesinos_leftTrefoil_one
      ((isMontesinosLink_iff_isMontesinos _ _ _).1 h)⟩

/-- The number of components is that of the closed row. -/
theorem numComponents_of_isMontesinosLink {n : ℕ} {e : ℤ} {r : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMontesinosLink e r L) : (montesinosOfRat e r).numComponentsB = n := by
  obtain ⟨-, -, o, ho⟩ := h
  exact ho.numComponents_eq

/-- A link isotopic to `M(e; r₁, …, rₖ)` is `M(e; r₁, …, rₖ)`. -/
theorem isMontesinosLink_of_isotopic {n : ℕ} {e : ℤ} {r : List ℚ}
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMontesinosLink e r L) (hL : L.IsotopicB L') : IsMontesinosLink e r L' := by
  obtain ⟨h0, hr, o, ho⟩ := h
  exact ⟨h0, hr, o, ho.of_isotopic hL⟩

set_option maxRecDepth 100000 in
/-- The band of half twists may be written first: moving the first tangle of the closed row to its
end relabels the crossings cyclically, here for `e = 2` and the fractions `1/2, -1/3, 2/5`, with
eleven crossings in all. -/
theorem band_first_iso :
    (closedRow ([2] :: ([1 / 2, -1 / 3, 2 / 5] : List ℚ).map continuedFraction)).Iso
      (montesinosOfRat 2 [1 / 2, -1 / 3, 2 / 5]) :=
  ⟨by decide +kernel,
    (finCongr (show (closedRow
        ([2] :: ([1 / 2, -1 / 3, 2 / 5] : List ℚ).map continuedFraction)).numCrossings = 11 by
      decide +kernel)).trans
      (((finRotate 11).symm.trans (finRotate 11).symm).trans
        (finCongr (show 11 = (montesinosOfRat 2 [1 / 2, -1 / 3, 2 / 5]).numCrossings by
          decide +kernel))),
    fun _ => 0, by decide +kernel, by decide +kernel⟩

/-! ### Existence and directions -/

/-- Every integer and every list, not empty, of fractions with denominators at least two are the
data of a Montesinos link. -/
theorem exists_isMontesinosLink (e : ℤ) (r : List ℚ) (h0 : r ≠ []) (hr : ∀ x ∈ r, 2 ≤ x.den) :
    ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      IsMontesinosLink e r L.toSphere := by
  obtain ⟨o⟩ := Diagram.PD.nonempty_orientation (montesinosOfRat e r)
  obtain ⟨n, L, hL⟩ := (montesinosOfRat e r).exists_isDiagramOf o
  exact ⟨n, L, h0, hr, o, Diagram.PD.isDiagramOfSphere_toSphere_iff.2 hL⟩

/-- A Montesinos link is unoriented: reversing some of its components changes nothing. -/
theorem isMontesinosLink_reorient {n : ℕ} {e : ℤ} {r : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMontesinosLink e r L) (ε : Fin n → Bool) : IsMontesinosLink e r (L.reorient ε) := by
  obtain ⟨h0, hr, o, L', hL, D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨o', ho'⟩ : ∃ o' : (montesinosOfRat e r).Orientation,
      ∀ d, o'.out d = (o.out d != ε (comp d)) :=
    hm.exists_orientation_reorient ε
  exact ⟨h0, hr, o', L'.reorient ε, hL.reorient ε, D.reorient ε, ⟨comp, _, hm.reorient ε ho'⟩,
    hD.reorient ε⟩

/-! ### Moves on the data -/

/-- Two diagrams that differ by a relabelling define the same Montesinos links. -/
theorem isMontesinosLink_of_iso {n : ℕ} {e e' : ℤ} {r r' : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMontesinosLink e r L) (hi : (montesinosOfRat e r).Iso (montesinosOfRat e' r'))
    (h0 : r' ≠ []) (hr : ∀ x ∈ r', 2 ≤ x.den) : IsMontesinosLink e' r' L := by
  obtain ⟨-, -, o, ho⟩ := h
  exact ⟨h0, hr, MontesinosSanity.isDiagramOfSphere_of_iso ho hi⟩

/-- A diagram and a row diagram that it is turned over to define the same links. -/
theorem isMontesinosLink_of_turnOver_iso {n : ℕ} {e e' : ℤ} {r r' : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMontesinosLink e r L)
    (hi : (montesinosOfRat e r).turnOver.Iso (montesinosOfRat e' r'))
    (h0 : r' ≠ []) (hr : ∀ x ∈ r', 2 ≤ x.den) : IsMontesinosLink e' r' L := by
  obtain ⟨-, -, o, L', hL, ho⟩ := h
  exact ⟨h0, hr, MontesinosSanity.isDiagramOfSphere_of_iso ⟨L', hL, ho.turnOver⟩ hi⟩

set_option maxRecDepth 100000 in
/-- An integer moves between the band and the tangle next to it, continued fractions with three
and four entries: `M(0; 8/3) = M(1; 5/3) = M(2; 2/3)` and `M(0; 13/5) = M(2; 3/5)`, and with three
tangles `M(0; 1/3, 1/3, 4/3) = M(1; 1/3, 1/3, 1/3)`. -/
theorem band_absorb_iso :
    (montesinosOfRat 2 [2 / 3]).Iso (montesinosOfRat 1 [5 / 3]) ∧
    (montesinosOfRat 2 [2 / 3]).Iso (montesinosOfRat 0 [8 / 3]) ∧
    (montesinosOfRat 2 [3 / 5]).Iso (montesinosOfRat 0 [13 / 5]) ∧
    (montesinosOfRat 1 [1 / 3, 1 / 3, 1 / 3]).Iso (montesinosOfRat 0 [1 / 3, 1 / 3, 4 / 3]) :=
  ⟨⟨by decide +kernel,
    (finCongr (show (montesinosOfRat 2 [2 / 3]).numCrossings = 5 by decide +kernel)).trans
      (finCongr (show 5 = (montesinosOfRat 1 [5 / 3]).numCrossings by decide +kernel)),
    fun _ => 0, by decide +kernel, by decide +kernel⟩,
  ⟨by decide +kernel,
    (finCongr (show (montesinosOfRat 2 [2 / 3]).numCrossings = 5 by decide +kernel)).trans
      (finCongr (show 5 = (montesinosOfRat 0 [8 / 3]).numCrossings by decide +kernel)),
    fun _ => 0, by decide +kernel, by decide +kernel⟩,
  ⟨by decide +kernel,
    (finCongr (show (montesinosOfRat 2 [3 / 5]).numCrossings = 6 by decide +kernel)).trans
      (finCongr (show 6 = (montesinosOfRat 0 [13 / 5]).numCrossings by decide +kernel)),
    fun _ => 0, by decide +kernel, by decide +kernel⟩,
  ⟨by decide +kernel,
    (finCongr (show (montesinosOfRat 1 [1 / 3, 1 / 3, 1 / 3]).numCrossings = 10 by decide +kernel)).trans
      (finCongr (show 10 = (montesinosOfRat 0 [1 / 3, 1 / 3, 4 / 3]).numCrossings by decide +kernel)),
    fun _ => 0, by decide +kernel, by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
/-- Moving the last tangle of the closed row `1/2, 1/3, -2/3` to its front relabels the eight
crossings cyclically; turning the diagram over gives the row in the reversed order. -/
theorem row_dihedral_iso :
    (montesinosOfRat 0 [1 / 2, 1 / 3, -2 / 3]).Iso (montesinosOfRat 0 [1 / 3, -2 / 3, 1 / 2]) ∧
    (montesinosOfRat 0 [1 / 2, 1 / 3, -2 / 3]).turnOver.Iso
      (montesinosOfRat 0 [-2 / 3, 1 / 3, 1 / 2]) :=
  ⟨⟨by decide +kernel,
    (finCongr (show (montesinosOfRat 0 [1 / 2, 1 / 3, -2 / 3]).numCrossings = 8 by
      decide +kernel)).trans
      ((⟨![6, 7, 0, 1, 2, 3, 4, 5], ![2, 3, 4, 5, 6, 7, 0, 1], by decide, by decide⟩ :
          Fin 8 ≃ Fin 8).trans
        (finCongr (show 8 = (montesinosOfRat 0 [1 / 3, -2 / 3, 1 / 2]).numCrossings by
          decide +kernel))),
    fun _ => 0, by decide +kernel, by decide +kernel⟩,
  ⟨by decide +kernel,
    (finCongr (show (montesinosOfRat 0 [1 / 2, 1 / 3, -2 / 3]).numCrossings = 8 by
      decide +kernel)).trans
      ((⟨![6, 7, 3, 4, 5, 1, 0, 2], ![6, 5, 7, 2, 3, 4, 0, 1], by decide, by decide⟩ :
          Fin 8 ≃ Fin 8).trans
        (finCongr (show 8 = (montesinosOfRat 0 [-2 / 3, 1 / 3, 1 / 2]).numCrossings by
          decide +kernel))),
    fun _ => 3, by decide +kernel, by decide +kernel⟩⟩

/-- The source's moves on an example: a cyclic permutation and the reversal of the tangles give
the same link. -/
theorem isMontesinosLink_dihedral {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMontesinosLink 0 [1 / 2, 1 / 3, -2 / 3] L) :
    IsMontesinosLink 0 [1 / 3, -2 / 3, 1 / 2] L ∧ IsMontesinosLink 0 [-2 / 3, 1 / 3, 1 / 2] L :=
  ⟨isMontesinosLink_of_iso h row_dihedral_iso.1 (by simp) (by norm_num),
    isMontesinosLink_of_turnOver_iso h row_dihedral_iso.2 (by simp) (by norm_num)⟩

/-- The link `M(2; 2/3) = M(1; 5/3) = M(0; 8/3)` has two components. -/
theorem exists_isMontesinosLink_eight_thirds :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      IsMontesinosLink 2 [2 / 3] L.toSphere ∧ IsMontesinosLink 1 [5 / 3] L.toSphere ∧
        IsMontesinosLink 0 [8 / 3] L.toSphere := by
  obtain ⟨n, L, hL⟩ := exists_isMontesinosLink 2 [2 / 3] (by simp) (by norm_num)
  have h2 : (montesinosOfRat 2 [2 / 3]).numComponentsB = 2 := by decide +kernel
  obtain rfl : n = 2 := (numComponents_of_isMontesinosLink hL).symm.trans h2
  exact ⟨L, hL, isMontesinosLink_of_iso hL band_absorb_iso.1 (by simp) (by norm_num),
    isMontesinosLink_of_iso hL band_absorb_iso.2.1 (by simp) (by norm_num)⟩

/-- With three tangles, `M(1; 1/3, 1/3, 1/3) = M(0; 1/3, 1/3, 4/3)` has two components, while
`M(0; 1/3, 1/3, 1/3)` is a knot. -/
theorem exists_isMontesinosLink_band_absorb :
    (∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      IsMontesinosLink 1 [1 / 3, 1 / 3, 1 / 3] L.toSphere ∧
        IsMontesinosLink 0 [1 / 3, 1 / 3, 4 / 3] L.toSphere) ∧
    ∀ (n : ℕ) (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      IsMontesinosLink 0 [1 / 3, 1 / 3, 1 / 3] L → n = 1 := by
  refine ⟨?_, fun n L h => ?_⟩
  · obtain ⟨n, L, hL⟩ := exists_isMontesinosLink 1 [1 / 3, 1 / 3, 1 / 3] (by simp) (by norm_num)
    have h2 : (montesinosOfRat 1 [1 / 3, 1 / 3, 1 / 3]).numComponentsB = 2 := by decide +kernel
    obtain rfl : n = 2 := (numComponents_of_isMontesinosLink hL).symm.trans h2
    exact ⟨L, hL, isMontesinosLink_of_iso hL band_absorb_iso.2.2.2 (by simp) (by norm_num)⟩
  · have h1 : (montesinosOfRat 0 [1 / 3, 1 / 3, 1 / 3]).numComponentsB = 1 := by decide +kernel
    exact (numComponents_of_isMontesinosLink h).symm.trans h1

/-! ### Closed braids -/

/-- A closed braid whose diagram is, up to a relabelling, that of `M(e; r₁, …, rₖ)` is this
Montesinos link. -/
theorem isMontesinosLink_closedBraid {k n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : Braid.IsClosedBraid w L) {e : ℤ} {r : List ℚ}
    (hi : (Braid.closureDiagram w).Iso (montesinosOfRat e r))
    (h0 : r ≠ []) (hr : ∀ x ∈ r, 2 ≤ x.den) : IsMontesinosLink e r L.toSphere :=
  ⟨h0, hr, MontesinosSanity.isDiagramOfSphere_of_iso
    (Diagram.PD.isDiagramOfSphere_toSphere_iff.2 hL.isDiagramOf) hi⟩

set_option maxRecDepth 100000 in
/-- Up to relabelling, the closure of `σ₁σ₂⁻¹σ₁σ₂⁻²` is the diagram of `M(0; 8/3)`, that of
`σ₁²σ₂⁻¹σ₁σ₂⁻²` the diagram of `M(0; 13/5)`, and that of `σ₁²σ₂⁻¹σ₁²σ₂⁻¹` the diagram of
`M(0; 1/2, 1/2, 1/2)`. -/
theorem closureDiagram_iso :
    (Braid.closureDiagram (n := 3)
      [(0, true), (1, false), (0, true), (1, false), (1, false)]).Iso
        (montesinosOfRat 0 [8 / 3]) ∧
    (Braid.closureDiagram (n := 3)
      [(0, true), (0, true), (1, false), (0, true), (1, false), (1, false)]).Iso
        (montesinosOfRat 0 [13 / 5]) ∧
    (Braid.closureDiagram (n := 3)
      [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false)]).Iso
        (montesinosOfRat 0 [1 / 2, 1 / 2, 1 / 2]) :=
  ⟨⟨by decide +kernel,
    (⟨![0, 2, 1, 3, 4], ![0, 2, 1, 3, 4], by decide, by decide⟩ : Fin 5 ≃ Fin 5).trans
      (finCongr (show 5 = (montesinosOfRat 0 [8 / 3]).numCrossings by decide +kernel)),
    ![0, 3, 2, 3, 3], by decide +kernel, by decide +kernel⟩,
  ⟨by decide +kernel,
    (⟨![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5], by decide, by decide⟩ : Fin 6 ≃ Fin 6).trans
      (finCongr (show 6 = (montesinosOfRat 0 [13 / 5]).numCrossings by decide +kernel)),
    ![0, 0, 3, 2, 3, 3], by decide +kernel, by decide +kernel⟩,
  ⟨by decide +kernel,
    (⟨![0, 1, 5, 3, 2, 4], ![0, 1, 4, 3, 5, 2], by decide, by decide⟩ : Fin 6 ≃ Fin 6).trans
      (finCongr (show 6 = (montesinosOfRat 0 [1 / 2, 1 / 2, 1 / 2]).numCrossings by
        decide +kernel)),
    ![0, 0, 1, 2, 2, 3], by decide +kernel, by decide +kernel⟩⟩

/-- A knot with a continued fraction of four entries: every closure of the braid
`σ₁²σ₂⁻¹σ₁σ₂⁻²` is `M(0; 13/5)`. -/
theorem isMontesinosLink_thirteen_fifths {k : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : Braid.IsClosedBraid (n := 3)
      [(0, true), (0, true), (1, false), (0, true), (1, false), (1, false)] L) :
    IsMontesinosLink 0 [13 / 5] L.toSphere :=
  isMontesinosLink_closedBraid hL closureDiagram_iso.2.1 (by simp) (by norm_num)

/-- Three tangles and three components: the closure of `σ₁²σ₂⁻¹σ₁²σ₂⁻¹` is
`M(0; 1/2, 1/2, 1/2)`. -/
theorem exists_isMontesinosLink_three_components :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3,
      Braid.IsClosedBraid (n := 3)
        [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false)] L ∧
      IsMontesinosLink 0 [1 / 2, 1 / 2, 1 / 2] L.toSphere := by
  obtain ⟨k, L, hw, -⟩ := Braid.ClosureDiagramSanity.exists_isClosedBraid_isDiagramOf (n := 3)
    [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false)]
  have hL := isMontesinosLink_closedBraid hw closureDiagram_iso.2.2 (by simp) (by norm_num)
  have h3 : (montesinosOfRat 0 [1 / 2, 1 / 2, 1 / 2]).numComponentsB = 3 := by decide +kernel
  obtain rfl : k = 3 := (numComponents_of_isMontesinosLink hL).symm.trans h3
  exact ⟨L, hw, hL⟩

/-! ### General moves of the data -/

/-- For every list of fractions: without band their cyclic order does not matter. -/
theorem isMontesinosLink_iff_of_isRotated {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {r r' : List ℚ}
    (h : r.IsRotated r') : IsMontesinosLink 0 r L ↔ IsMontesinosLink 0 r' L :=
  isMontesinosLink_zero_of_isRotated h

/-- For all data with band and last fraction not negative: an integer passes from the last
fraction to the band, `M(e; …, x + 1) = M(e + 1; …, x)`. -/
theorem isMontesinosLink_iff_shift {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {e : ℤ} (he : 0 ≤ e)
    (r : List ℚ) {x : ℚ} (hx : 0 ≤ x) :
    IsMontesinosLink e (r ++ [x + 1]) L ↔ IsMontesinosLink (e + 1) (r ++ [x]) L :=
  isMontesinosLink_shift he r hx

/-! ### Mirror images -/

set_option maxRecDepth 100000 in
/-- Mirror images are kept apart: the left-handed trefoil is `M(-1; -1/2)` and is not
`M(1; 1/2)`. -/
theorem not_isMontesinosLink_leftTrefoil_mirror :
    IsMontesinosLink (-1) [-1 / 2] Knot.leftTrefoil.toSphere ∧
      ¬ IsMontesinosLink 1 [1 / 2] Knot.leftTrefoil.toSphere := by
  refine ⟨isMontesinosLink_trefoils.1, ?_⟩
  rintro ⟨-, -, o, ho⟩
  have hj := (Diagram.PD.PresentsSanity.jones_eq_of_isDiagramOfSphere _ _ o
    Diagram.Example.trefoilLeftOrientation _ _ ho
    Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil (Knot.Link.IsotopicB.refl _)).2
  have hw : (montesinosOfRat 1 [1 / 2]).writhe o = 3 :=
    LinkPoly.KauffmanBracketSanity.writhe_of_table _ (· = 3) (by decide +kernel) o
  have h1 := LinkPoly.writhe_eq_sub (montesinosOfRat 1 [1 / 2]) o
  have h2 := LinkPoly.card_pos_add_card_neg (montesinosOfRat 1 [1 / 2]) o
  have hn : (montesinosOfRat 1 [1 / 2]).numCrossings = 3 := by decide +kernel
  have hp : (Finset.univ.filter fun c => (montesinosOfRat 1 [1 / 2]).sign o c = 1).card = 3 := by
    omega
  have hm : (Finset.univ.filter fun c => (montesinosOfRat 1 [1 / 2]).sign o c = -1).card = 0 := by
    omega
  have h3 := congrArg (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101))
    LinkPoly.KauffmanBracketSanity.two p) hj
  simp only [LinkPoly.JonesSanity.eval₂_jones] at h3
  unfold LinkPoly.jonesAt at h3
  rw [hp, hm] at h3
  revert h3
  decide +kernel

end MontesinosLinkSanity

end Knot
