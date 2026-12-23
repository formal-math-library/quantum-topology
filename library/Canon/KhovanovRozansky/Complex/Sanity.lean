/-
Tests for the complex of factorizations of a marked tangle diagram.
-/
import Canon.KhovanovRozansky.Complex
import Canon.KhovanovRozansky.Crossing.Sanity
import Canon.KhovanovRozansky.Marking.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.Lemmas.KhovanovRozansky.ClosedDiagram
import Canon.Lemmas.KhovanovRozansky.MarkedCircle
import Canon.Lemmas.KhovanovRozansky.ComplexNullHomotopy
import Canon.Lemmas.MatrixFactorization.RestrictFinite
import Canon.Lemmas.KhovanovRozansky.LinkCube
import Canon.Lemmas.KhovanovRozansky.Moves.Calculus
import Canon.Lemmas.KhovanovRozansky.Moves.Marks
import Canon.Lemmas.KhovanovRozansky.Degree
import Canon.Lemmas.KhovanovRozansky.ChiParameter
import Canon.KhovanovRozansky.LinkHomology.Sanity
import Canon.Khovanov.EulerCharacteristic.Sanity
import Mathlib.Tactic

/-!
# Tests for the complex of a marked tangle diagram

The potential of the end points of a diagram, and the parts of the complex `C(D)` for the example
codes of `Canon.Lemmas.Tangle.ExampleCodes`: a strand, a crossing of two strands, a curl, two
strands that cross twice, and circles without crossings.  For the marked diagram
`Marking.linkedCurlMarking`, with three crossings `p₁`, `p₂`, `p₃` and nine marks, the tensor
factors are those that Khovanov and Rozansky write for their example:
`C(D) = C^{p₁} ⊗ C^{p₂} ⊗ C^{p₃} ⊗ L⁴₅ ⊗ L⁹₂`.

The complex itself is tested in four ways.  The complex of a crossing of two strands has the
homotopy class of `χ₀`, or of `χ₁`, for differential, whatever the integer parameter of the map.
The tensor product of the pieces of any diagram splits over the cube of its resolutions, so the
complex vanishes outside the cohomological degrees between minus the number of negative crossings
and the number of positive ones.  Every term of the complex of any diagram has finite-dimensional
cohomology (`complex.finite_cohomology_complex_X`): the terms are factorizations of the category
`hmf_w` of the source, although they have infinite rank over the polynomial ring in the end
points as soon as the diagram has a mark that is not an end point.  For closed diagrams the
cohomology of the factorizations turns the complex into a complex of rational vector spaces with
finite-dimensional homology: the ground field for the empty diagram, the algebra `ℚ[X]/(Xⁿ)` with
its grading shifted for the unknot without crossings, with or without a mark on it, and, for
`n = 1`, the ground field in cohomological degree `0` and degree `0` for the diagrams of the
unknot with one crossing of either sign, the two parities taken together.

The complexes of any diagram with two markings are isomorphic up to homotopy
(`complex.nonempty_complex_iso_of_markings`).

The last section fixes which crossing is positive, for `n = 2`, where the two signs give different
answers.  A crossing of a link diagram is positive for the complex exactly when its local writhe
is `-1`.  The complex of a planar link diagram computes the rational Khovanov homology of the
mirror image with the second degree reversed.  For the standard diagram of the Hopf link this
gives the Poincaré polynomial `1 + q² + t⁻²q⁴ + t⁻²q⁶` when both crossings have local writhe
`+1`, whose Euler characteristic is that of the Khovanov homology of the same diagram, and
`1 + q⁻² + t²q⁻⁴ + t²q⁻⁶` when one component is reversed; the diagram of the unknot
with one crossing gives `q⁻¹ + q`, the homology of the round circle.
-/

namespace KhovanovRozansky

open TangleB.PD.Example MatrixFactorization CategoryTheory

open scoped DirectSum

/-! ### The potential of the end points -/

/-- Value. One strand that starts at the bottom end point and ends at the top one: the potential
is `x_topⁿ⁺¹ - x_bottomⁿ⁺¹`, the potential of an arc from the bottom mark to the top mark. -/
theorem boundaryPotential_strand (n : ℕ) :
    boundaryPotential n (fun p : Fin 1 ⊕ Fin 1 => p.isLeft)
      = MvPolynomial.X (Sum.inr 0) ^ (n + 1) - MvPolynomial.X (Sum.inl 0) ^ (n + 1) := by
  simp [boundaryPotential, Fintype.sum_sum_type]
  ring

/-- Value. Two strands that start at the two bottom end points and end at the two top ones: the
potential is that of a crossing whose outgoing marks are the top end points and whose incoming
marks are the bottom ones. -/
theorem boundaryPotential_two_strands (n : ℕ) :
    boundaryPotential n (fun p : Fin 2 ⊕ Fin 2 => p.isLeft)
      = crossingPotential n (Sum.inr 0) (Sum.inr 1) (Sum.inl 1) (Sum.inl 0) := by
  simp [boundaryPotential, crossingPotential, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

/-- Value. Six end points, the strands directed outward at the first, the second and the fourth
and inward at the other three: the potential is
`x₀ⁿ⁺¹ + x₁ⁿ⁺¹ - x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹`. -/
theorem boundaryPotential_six (n : ℕ) :
    boundaryPotential n ![false, false, true, false, true, true]
      = MvPolynomial.X 0 ^ (n + 1) + MvPolynomial.X 1 ^ (n + 1) - MvPolynomial.X 2 ^ (n + 1)
        + MvPolynomial.X 3 ^ (n + 1) - MvPolynomial.X 4 ^ (n + 1)
        - MvPolynomial.X 5 ^ (n + 1) := by
  simp [boundaryPotential, Fin.sum_univ_succ]
  ring

/-- Value. A diagram without end points has the potential `0`. -/
theorem boundaryPotential_of_isEmpty {ι : Type} [Fintype ι] [IsEmpty ι] (n : ℕ) (ε : ι → Bool) :
    boundaryPotential n ε = 0 :=
  Finset.sum_of_isEmpty _

/-- Value. The monomial `xᵢⁿ⁺¹` has the coefficient `-1` in the potential if a strand starts at
the end point `i`, and `1` if a strand ends there. -/
theorem coeff_boundaryPotential {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (ε : ι → Bool)
    (i : ι) :
    MvPolynomial.coeff (Finsupp.single i (n + 1)) (boundaryPotential n ε)
      = if ε i = true then -1 else 1 := by
  unfold boundaryPotential
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.X_pow_eq_monomial]
    split_ifs <;> simp
  · intro j _ hji
    have hne : Finsupp.single j (n + 1) ≠ Finsupp.single i (n + 1) := fun h =>
      hji ((Finsupp.single_left_inj (Nat.succ_ne_zero n)).1 h)
    rw [MvPolynomial.X_pow_eq_monomial]
    split_ifs
    · rw [neg_one_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_monomial, if_neg hne, neg_zero]
    · rw [one_mul, MvPolynomial.coeff_monomial, if_neg hne]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Restriction. The potential of an oriented tangle diagram: at the directions that an
orientation `o` gives to the end points, the potential is the sum of the powers `xₚⁿ⁺¹` over the
end points `p` at which a strand ends, directed outward, minus the sum over the end points at
which a strand starts. -/
theorem boundaryPotential_orientation {a b : ℕ} (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) :
    boundaryPotential n (fun p : Fin a ⊕ Fin b => o.out (Sum.inr p))
      = ∑ p with o.out (Sum.inr p) = false,
          (MvPolynomial.X p : MvPolynomial (Fin a ⊕ Fin b) ℚ) ^ (n + 1)
        - ∑ p with o.out (Sum.inr p) = true, MvPolynomial.X p ^ (n + 1) := by
  unfold boundaryPotential
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases h : o.out (Sum.inr p) with _ | _ <;> simp [h]

/-- Property. Reversing all strands changes the sign of the potential. -/
theorem boundaryPotential_not {ι : Type} [Fintype ι] (n : ℕ) (ε : ι → Bool) :
    boundaryPotential n (fun i => !ε i) = -boundaryPotential n ε := by
  unfold boundaryPotential
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h : ε i with _ | _ <;> simp [h]

/-- Property. The potential is homogeneous of degree `2 n + 2`, every variable having degree
`2`. -/
theorem hasDegree_boundaryPotential {ι : Type} [Fintype ι] (n : ℕ) (ε : ι → Bool) :
    HasDegree (boundaryPotential n ε) (2 * (n + 1)) := by
  unfold boundaryPotential
  refine HasDegree.sum _ _ _ fun i _ => ?_
  have h : HasDegree ((MvPolynomial.X i : MvPolynomial ι ℚ) ^ (n + 1)) (2 * (n + 1)) :=
    ((HasDegree.X i).pow (n + 1)).congr (by push_cast; ring)
  split_ifs
  · exact (HasDegree.one.neg.mul h).congr (zero_add _)
  · exact (HasDegree.one.mul h).congr (zero_add _)

/-- Non-example. The potential of one strand is not zero, and it is not the potential of the
strand with the opposite direction. -/
theorem boundaryPotential_strand_ne (n : ℕ) :
    boundaryPotential n (fun p : Fin 1 ⊕ Fin 1 => p.isLeft) ≠ 0 ∧
      boundaryPotential n (fun p : Fin 1 ⊕ Fin 1 => p.isLeft)
        ≠ boundaryPotential n (fun p : Fin 1 ⊕ Fin 1 => !p.isLeft) := by
  have h := coeff_boundaryPotential n (fun p : Fin 1 ⊕ Fin 1 => p.isLeft) (Sum.inl 0)
  have h' := coeff_boundaryPotential n (fun p : Fin 1 ⊕ Fin 1 => !p.isLeft) (Sum.inl 0)
  constructor
  · intro h0
    rw [h0] at h
    simp at h
  · intro h0
    rw [h0, h'] at h
    simp at h
    norm_num at h

/-! ### The parts of the complex of a diagram -/

namespace complex

variable {a b : ℕ}

/-- Example. The strand directed from its bottom end point to its top end point. -/
def strandUp : (strands 1).Orientation where
  out d := decide (d = Sum.inr (Sum.inl 0))
  out_edge := by decide
  out_opp x := x.1.elim0
  loopDir i := i.elim0

/-- Example. An orientation with all strands reversed. -/
def reversed {D : TangleB.PD a b} (o : D.Orientation) : D.Orientation where
  out d := !o.out d
  out_edge d := by rw [o.out_edge]
  out_opp x := by rw [o.out_opp]
  loopDir l := !o.loopDir l

/-- Value. A crossing of two strands directed upwards is positive exactly when the strand from the
lower left to the upper right passes behind the other one. -/
theorem isPositive_crossing_up :
    ∀ ov : Bool, isPositive (crossing ov) (crossingOrient ov true) 0 = !ov := by
  decide

/-- Value. When the strand from the lower right to the upper left is reversed, the sign of the
crossing changes. -/
theorem isPositive_crossing_down :
    ∀ ov : Bool, isPositive (crossing ov) (crossingOrient ov false) 0 = ov := by
  decide

/-- Value. The crossing of the curl is positive exactly when the branch through the lower left
and the upper right end passes behind the other branch. -/
theorem isPositive_curl : ∀ ov : Bool, isPositive (curl ov) (curlUp ov) 0 = !ov := by
  decide

/-- Value. The two crossings of two upward strands, the left one pushed over the right one, have
opposite signs: the lower crossing is negative and the upper one positive. -/
theorem isPositive_bigon :
    isPositive bigon bigonUp 0 = false ∧ isPositive bigon bigonUp 1 = true := by
  decide

/-- Value. The signs of the three crossings of the diagram `Marking.linkedCurl`: the crossing
`p₁` is positive exactly when the strand is in front of the closed curve there, the crossing
`p₂` exactly when the closed curve is in front of the strand, and the crossing `p₃` of the curl
exactly when the branch through its lower right and upper left ends is in front. -/
theorem isPositive_linkedCurl (ov : Fin 3 → Bool) :
    isPositive (Marking.linkedCurl ov) (Marking.linkedCurlUp ov) 0 = ov 0 ∧
      isPositive (Marking.linkedCurl ov) (Marking.linkedCurlUp ov) 1 = ov 1 ∧
      isPositive (Marking.linkedCurl ov) (Marking.linkedCurlUp ov) 2 = !ov 2 := by
  refine ⟨?_, ?_, ?_⟩
  · show (!((decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3)) == ov 0)) = ov 0
    cases ov 0 <;> rfl
  · show (!((decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3)) == ov 1)) = ov 1
    cases ov 1 <;> rfl
  · show (!((decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3)) == ov 2)) = !ov 2
    cases ov 2 <;> rfl

/-- Property. The sign of a crossing does not change when all strands are reversed. -/
theorem isPositive_reversed (D : TangleB.PD a b) (o : D.Orientation) (c : D.Crossing) :
    isPositive D (reversed o) c = isPositive D o c := by
  have hj : outIndex (reversed o) c = outIndex o c + 2 := by
    show (if (!o.out (Sum.inl (c, 0))) = true then
        (if (!o.out (Sum.inl (c, 1))) = true then (0 : ZMod 4) else 3)
      else (if (!o.out (Sum.inl (c, 1))) = true then 1 else 2)) = outIndex o c + 2
    unfold outIndex
    cases o.out (Sum.inl (c, 0)) <;> cases o.out (Sum.inl (c, 1)) <;> decide
  have hk : ∀ j : ZMod 4, decide (j + 2 = 1 ∨ j + 2 = 3) = decide (j = 1 ∨ j = 3) := by decide
  unfold isPositive TangleB.PD.isOver
  rw [hj]
  exact congrArg (fun t => !(t == D.oddOver c)) (hk _)

set_option synthInstance.maxSize 2048 in
/-- Value. The marks next to a crossing of two strands directed upwards, with no mark added:
`x₁`, `x₂` are the left and right top end points, `x₃`, `x₄` the right and left bottom end
points. -/
theorem crossingMarks_crossing :
    ∀ ov : Bool, crossingMarks (crossing ov) (crossingOrient ov true) (Marking.minimal _) 0
      = ((Marking.minimal _).boundaryMark _ (Sum.inr 0),
        (Marking.minimal _).boundaryMark _ (Sum.inr 1),
        (Marking.minimal _).boundaryMark _ (Sum.inl 1),
        (Marking.minimal _).boundaryMark _ (Sum.inl 0)) := by
  decide

set_option synthInstance.maxSize 2048 in
/-- Property. In the two upward strands that cross twice, with the fewest marks, the two
crossings share the marks on the two segments between them: the marks `x₁`, `x₂` of the lower
crossing are the marks `x₄`, `x₃` of the upper one, and they are different marks. -/
theorem crossingMarks_bigon :
    (crossingMarks bigon bigonUp (Marking.minimal _) 0).1
        = (crossingMarks bigon bigonUp (Marking.minimal _) 1).2.2.2 ∧
      (crossingMarks bigon bigonUp (Marking.minimal _) 0).2.1
        = (crossingMarks bigon bigonUp (Marking.minimal _) 1).2.2.1 ∧
      (crossingMarks bigon bigonUp (Marking.minimal _) 0).1
        ≠ (crossingMarks bigon bigonUp (Marking.minimal _) 0).2.1 := by
  decide

set_option synthInstance.maxSize 2048 in
/-- Value. The strand directed upwards, with no mark added, has one tensor factor: the
factorization of the arc from the bottom end point to the top end point. -/
theorem pieces_strand (n : ℕ) :
    pieces n (strands 1) strandUp (Marking.minimal _)
      = [Piece.ofFactorization (arcFactorizationB n
          ((Marking.minimal _).boundaryMark _ (Sum.inr 0))
          ((Marking.minimal _).boundaryMark _ (Sum.inl 0)))] := by
  have h1 : (Marking.minimal (strands 1)).arcs strandUp
      = [((Marking.minimal _).boundaryMark _ (Sum.inl 0),
          (Marking.minimal _).boundaryMark _ (Sum.inr 0))] := by decide
  have h2 : (Marking.minimal (strands 1)).marklessLoops = [] := by decide
  unfold pieces
  rw [h1, h2]
  rfl

set_option synthInstance.maxSize 2048 in
/-- Value. A crossing of two strands directed upwards, with no mark added, has one tensor factor:
the complex of a crossing, positive exactly when the strand from the lower left to the upper
right passes behind, whose outgoing marks are the left and right top end points and whose
incoming marks are the right and left bottom end points. -/
theorem pieces_crossing (n : ℕ) (ov : Bool) :
    pieces n (crossing ov) (crossingOrient ov true) (Marking.minimal _)
      = [⟨_, crossingComplexB n (!ov)
          ((Marking.minimal _).boundaryMark _ (Sum.inr 0))
          ((Marking.minimal _).boundaryMark _ (Sum.inr 1))
          ((Marking.minimal _).boundaryMark _ (Sum.inl 1))
          ((Marking.minimal _).boundaryMark _ (Sum.inl 0))⟩] := by
  have h1 : ∀ ov : Bool, (Marking.minimal (crossing ov)).arcs (crossingOrient ov true) = [] := by
    decide
  have h2 : ∀ ov : Bool, (Marking.minimal (crossing ov)).marklessLoops = [] := by decide
  unfold pieces
  rw [h1, h2]
  show [crossingPiece n (crossing ov) (crossingOrient ov true) (Marking.minimal _) 0] = _
  unfold crossingPiece
  rw [crossingMarks_crossing ov, isPositive_crossing_up ov]

set_option synthInstance.maxSize 2048 in
/-- Value. The marks next to the crossing of the curl directed upwards, with the fewest marks:
`x₁` is the top end point, `x₄` the bottom end point, and `x₂`, `x₃` are both the one mark on the
segment that leaves the crossing at its upper right end and comes back at its lower right end. -/
theorem crossingMarks_curl :
    ∀ ov : Bool, crossingMarks (curl ov) (curlUp ov) (Marking.minimal _) 0
      = ((Marking.minimal _).boundaryMark _ (Sum.inr 0),
        (Marking.minimal _).arcMark (curlUp ov) ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩,
        (Marking.minimal _).arcMark (curlUp ov) ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩,
        (Marking.minimal _).boundaryMark _ (Sum.inl 0)) := by
  decide

set_option synthInstance.maxSize 2048 in
/-- Value. The curl directed upwards, with the fewest marks, has one tensor factor: the complex
of a crossing whose marks `x₂` and `x₃` are the same mark, the one on the segment that leaves
the crossing and comes back to it, while `x₁` and `x₄` are the top and bottom end points. -/
theorem pieces_curl (n : ℕ) (ov : Bool) :
    pieces n (curl ov) (curlUp ov) (Marking.minimal _)
      = [⟨_, crossingComplexB n (!ov)
          ((Marking.minimal _).boundaryMark _ (Sum.inr 0))
          ((Marking.minimal _).arcMark (curlUp ov) ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩)
          ((Marking.minimal _).arcMark (curlUp ov) ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩)
          ((Marking.minimal _).boundaryMark _ (Sum.inl 0))⟩] := by
  have h1 : ∀ ov : Bool, (Marking.minimal (curl ov)).arcs (curlUp ov) = [] := by
    decide
  have h2 : ∀ ov : Bool, (Marking.minimal (curl ov)).marklessLoops = [] := by decide
  unfold pieces
  rw [h1, h2]
  show [crossingPiece n (curl ov) (curlUp ov) (Marking.minimal _) 0] = _
  unfold crossingPiece
  rw [crossingMarks_curl ov, isPositive_curl ov]

set_option synthInstance.maxSize 2048 in
/-- Example. The two upward strands that cross twice, with two marks on the right segment between
the crossings and one on the left segment: the tensor factors are the complexes of the two
crossings and the factorization of the arc from the first to the second mark on the right
segment.  The lower crossing has the first of these two marks as its mark `x₂`, the upper
crossing has the second as its mark `x₃`. -/
theorem pieces_bigonMarking (n : ℕ) :
    let m := Marking.bigonMarking 1 0
    let y := m.arcMark bigonUp ⟨Sum.inl (0, 1), rfl⟩
    pieces n bigon bigonUp m
        = [crossingPiece n bigon bigonUp m 0, crossingPiece n bigon bigonUp m 1,
          Piece.ofFactorization (arcFactorizationB n (y ⟨1, Nat.lt_succ_self 1⟩)
            (y ⟨0, Nat.succ_pos 1⟩))] ∧
      (crossingMarks bigon bigonUp m 0).2.1 = y ⟨0, Nat.succ_pos 1⟩ ∧
      (crossingMarks bigon bigonUp m 1).2.2.1 = y ⟨1, Nat.lt_succ_self 1⟩ := by
  intro m y
  refine ⟨?_, ?_, ?_⟩
  · have h2 : (Marking.bigonMarking 1 0).marklessLoops = [] := by decide
    show pieces n bigon bigonUp (Marking.bigonMarking 1 0) = _
    unfold pieces
    rw [Marking.arcs_bigonMarking, h2]
    rfl
  · show (crossingMarks bigon bigonUp (Marking.bigonMarking 1 0) 0).2.1
        = (Marking.bigonMarking 1 0).arcMark bigonUp ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.succ_pos 1⟩
    decide
  · show (crossingMarks bigon bigonUp (Marking.bigonMarking 1 0) 1).2.2.1
        = (Marking.bigonMarking 1 0).arcMark bigonUp ⟨Sum.inl (0, 1), rfl⟩
          ⟨1, Nat.lt_succ_self 1⟩
    decide

/-- Value. Circles without crossings and without marks: one copy of the factorization of a
circle for each of them. -/
theorem pieces_circles (n k : ℕ) (o : (circles k).Orientation) :
    pieces n (circles k) o (Marking.minimal _)
      = List.replicate k (Piece.ofFactorization (loopFactor _ n)) := by
  have h1 : (Marking.minimal (circles k)).arcs o = [] := by
    unfold Marking.arcs
    rw [List.append_eq_nil_iff]
    refine ⟨rfl, List.flatten_eq_nil_iff.2 fun l hl => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    rfl
  have h2 : (Marking.minimal (circles k)).marklessLoops = List.finRange k := by
    simp [Marking.marklessLoops, Marking.minimal]
  unfold pieces
  rw [h1, h2]
  simp [List.ofFn_zero]

/-- Value. Three circles without crossings, the first without marks, the second with one mark and
the third with two marks: the tensor factors are the factorization of the arc from the mark of
the second circle to itself, the factorizations of the two arcs of the third circle, from its
first mark to its second and back, and one copy of the factorization of a circle, for the first
circle. -/
theorem pieces_circlesMarking (n : ℕ) (o : (circles 3).Orientation) :
    pieces n (circles 3) o (Marking.circlesMarking 3)
      = [Piece.ofFactorization (arcFactorizationB n
          ((Marking.circlesMarking 3).loopMark o 1 ⟨0, Nat.one_pos⟩)
          ((Marking.circlesMarking 3).loopMark o 1 ⟨0, Nat.one_pos⟩)),
        Piece.ofFactorization (arcFactorizationB n
          ((Marking.circlesMarking 3).loopMark o 2 ⟨1, Nat.one_lt_two⟩)
          ((Marking.circlesMarking 3).loopMark o 2 ⟨0, Nat.two_pos⟩)),
        Piece.ofFactorization (arcFactorizationB n
          ((Marking.circlesMarking 3).loopMark o 2 ⟨0, Nat.two_pos⟩)
          ((Marking.circlesMarking 3).loopMark o 2 ⟨1, Nat.one_lt_two⟩)),
        Piece.ofFactorization (loopFactor _ n)] := by
  unfold pieces
  rw [Marking.arcs_circlesMarking, Marking.marklessLoops_circlesMarking]
  rfl

/-- Property. The potentials of the tensor factors of a marked oriented diagram add up to the
potential of its end points, written in the variables of all marks: the terms of the marks that
are not end points cancel. -/
theorem sum_pieces_fst (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ((pieces n D o m).map Sigma.fst).sum
      = MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε) := by
  rw [← Piece.tensorList_fst]
  exact tensorList_pieces_fst n D o m ε hε

/-- Value. The marks next to the three crossings of the marked diagram
`Marking.linkedCurlMarking`: `(x₁, x₈, x₆, x₇)` at `p₁`, `(x₅, x₆, x₈, x₉)` at `p₂` and
`(x₃, x₇, x₄, x₃)` at `p₃`.  So `p₁` and `p₂` share the marks `x₆` and `x₈`, and `p₃` shares
the mark `x₇` with `p₁`. -/
theorem crossingMarks_linkedCurl (ov : Fin 3 → Bool) :
    crossingMarks (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
          (Marking.linkedCurlMarking ov) 0
        = (Marking.linkedCurlMark ov 0, Marking.linkedCurlMark ov 7,
          Marking.linkedCurlMark ov 5, Marking.linkedCurlMark ov 6) ∧
      crossingMarks (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
          (Marking.linkedCurlMarking ov) 1
        = (Marking.linkedCurlMark ov 4, Marking.linkedCurlMark ov 5,
          Marking.linkedCurlMark ov 7, Marking.linkedCurlMark ov 8) ∧
      crossingMarks (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
          (Marking.linkedCurlMarking ov) 2
        = (Marking.linkedCurlMark ov 2, Marking.linkedCurlMark ov 6,
          Marking.linkedCurlMark ov 3, Marking.linkedCurlMark ov 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Example. The tensor factors of the marked diagram `Marking.linkedCurlMarking`, with three
crossings and nine marks: the complexes of the crossings `p₁`, `p₂`, `p₃`, then the
factorization `L⁴₅` of the arc from `x₅` to `x₄` and the factorization `L⁹₂` of the arc from
`x₂` to `x₉`, so that `C(D) = C^{p₁} ⊗ C^{p₂} ⊗ C^{p₃} ⊗ L⁴₅ ⊗ L⁹₂`. -/
theorem pieces_linkedCurl (n : ℕ) (ov : Fin 3 → Bool) :
    let x := Marking.linkedCurlMark ov
    pieces n (Marking.linkedCurl ov) (Marking.linkedCurlUp ov) (Marking.linkedCurlMarking ov)
      = [⟨_, crossingComplexB n (ov 0) (x 0) (x 7) (x 5) (x 6)⟩,
        ⟨_, crossingComplexB n (ov 1) (x 4) (x 5) (x 7) (x 8)⟩,
        ⟨_, crossingComplexB n (!ov 2) (x 2) (x 6) (x 3) (x 2)⟩,
        Piece.ofFactorization (arcFactorizationB n (x 3) (x 4)),
        Piece.ofFactorization (arcFactorizationB n (x 8) (x 1))] := by
  intro x
  have h2 : (Marking.linkedCurlMarking ov).marklessLoops = [] := rfl
  obtain ⟨s0, s1, s2⟩ := isPositive_linkedCurl ov
  obtain ⟨c0, c1, c2⟩ := crossingMarks_linkedCurl ov
  unfold pieces
  rw [Marking.arcs_linkedCurlMarking, h2]
  show [crossingPiece n (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
      (Marking.linkedCurlMarking ov) 0,
    crossingPiece n (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
      (Marking.linkedCurlMarking ov) 1,
    crossingPiece n (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
      (Marking.linkedCurlMarking ov) 2,
    Piece.ofFactorization (arcFactorizationB n (Marking.linkedCurlMark ov 3)
      (Marking.linkedCurlMark ov 4)),
    Piece.ofFactorization (arcFactorizationB n (Marking.linkedCurlMark ov 8)
      (Marking.linkedCurlMark ov 1))] = _
  unfold crossingPiece
  rw [c0, c1, c2, s0, s1, s2]

/-- Value. The potentials of the five tensor factors of the marked diagram
`Marking.linkedCurlMarking` add up to `x₁ⁿ⁺¹ - x₂ⁿ⁺¹`: the strand ends at the top end point `x₁`
and starts at the bottom end point `x₂`, and the terms of the other seven marks cancel. -/
theorem sum_pieces_linkedCurl_fst (n : ℕ) (ov : Fin 3 → Bool) :
    ((pieces n (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
        (Marking.linkedCurlMarking ov)).map Sigma.fst).sum
      = MvPolynomial.X (Marking.linkedCurlMark ov 0) ^ (n + 1)
        - MvPolynomial.X (Marking.linkedCurlMark ov 1) ^ (n + 1) := by
  rw [show pieces n (Marking.linkedCurl ov) (Marking.linkedCurlUp ov)
    (Marking.linkedCurlMarking ov) = _ from pieces_linkedCurl n ov]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Piece.ofFactorization,
    crossingPotential]
  ring

/-- Value. The tensor product of no complexes is the unit, that of one complex is this complex,
and a further complex is tensored on the left. -/
theorem tensorList_values {ι : Type} {n : ℕ} (P Q R : Piece ι n) :
    Piece.tensorList ([] : List (Piece ι n)) = Piece.unit ι n ∧ Piece.tensorList [P] = P ∧
      Piece.tensorList [P, Q] = P.tensor Q ∧
      Piece.tensorList [P, Q, R] = P.tensor (Q.tensor R) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Value. A factorization placed in cohomological degree `0`: the term of degree `0` of the
complex is the factorization itself, and the terms of all other degrees are zero. -/
theorem Piece.ofFactorization_X {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) :
    (Piece.ofFactorization M).2.X 0 = M
      ∧ ∀ i : ℤ, i ≠ 0 → Limits.IsZero ((Piece.ofFactorization M).2.X i) :=
  ⟨HomologicalComplex.single_obj_X_self _ _ _,
    fun _ hi => HomologicalComplex.isZero_single_obj_X _ _ _ _ hi⟩

/-- Property. The terms of the complex of a diagram before the passage to homotopy classes of
maps: if `P` is the tensor product of all pieces of the diagram, then the potential of `P` is the
potential of the end points, and the term in each degree is the term of `P`, seen over the
polynomial ring in the end points. -/
theorem strict_X_of_tensorList_eq (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (P : Piece (m.Mark o) n)
    (hP : Piece.tensorList (pieces n D o m) = P) (i : ℤ) :
    ∃ h : P.1 = MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε),
      (strict n D o m ε hε).X i
        = (ofEqFunctor h ⋙ restrictFunctor (m.boundaryMark o) (m.boundaryMark_injective o) n
            (boundaryPotential n ε)).obj (P.2.X i) := by
  subst hP
  exact ⟨tensorList_pieces_fst n D o m ε hε, rfl⟩

/-- Example. The complex of the strand directed upwards, with no mark added: in cohomological
degree `0` it is the factorization of the arc from the bottom end point to the top end point,
a factorization of the potential `x_topⁿ⁺¹ - x_bottomⁿ⁺¹`. -/
theorem strict_strand_X_zero (n : ℕ) :
    let x := (Marking.minimal (strands 1)).boundaryMark strandUp
    let w := boundaryPotential n (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool)
    ∃ h, (strict n (strands 1) strandUp (Marking.minimal _) Sum.isLeft (by decide)).X 0
      = (ofEqFunctor h ⋙ restrictFunctor x
            ((Marking.minimal _).boundaryMark_injective strandUp) n w).obj
          (arcFactorizationB n (x (Sum.inr 0)) (x (Sum.inl 0))) := by
  intro x w
  obtain ⟨h, e⟩ := strict_X_of_tensorList_eq n (strands 1) strandUp (Marking.minimal _)
    (fun p => p.isLeft) (by decide) _ (congrArg Piece.tensorList (pieces_strand n)) 0
  exact ⟨h, e⟩

/-- Example. The complex of the strand directed upwards vanishes in every cohomological degree
other than `0`. -/
theorem isZero_strict_strand_X (n : ℕ) (hε : ∀ p, strandUp.out (Sum.inr p) = p.isLeft) (i : ℤ)
    (hi : i ≠ 0) :
    Limits.IsZero
      ((strict n (strands 1) strandUp (Marking.minimal _) (fun p => p.isLeft) hε).X i) := by
  obtain ⟨h, e⟩ := strict_X_of_tensorList_eq n (strands 1) strandUp (Marking.minimal _)
    (fun p => p.isLeft) hε _ (congrArg Piece.tensorList (pieces_strand n)) i
  rw [e]
  exact Functor.map_isZero _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

/-- Example. The complex of a crossing of two strands directed upwards vanishes outside the
cohomological degrees `0` and `1` if the crossing is positive, and outside the degrees `-1` and
`0` if it is negative. -/
theorem isZero_strict_crossing_X (n : ℕ) (ov : Bool)
    (hε : ∀ p, (crossingOrient ov true).out (Sum.inr p) = p.isLeft) (i : ℤ) (hi : i ≠ 0)
    (hi' : i ≠ if ov = true then -1 else 1) :
    Limits.IsZero ((strict n (crossing ov) (crossingOrient ov true) (Marking.minimal _)
      (fun p => p.isLeft) hε).X i) := by
  obtain ⟨h, e⟩ := strict_X_of_tensorList_eq n (crossing ov) (crossingOrient ov true)
    (Marking.minimal _) (fun p => p.isLeft) hε _
    (congrArg Piece.tensorList (pieces_crossing n ov)) i
  rw [e]
  refine Functor.map_isZero _ ?_
  cases ov
  · show Limits.IsZero ((HomologicalComplex.double (chiZeroB n 0 _ _ _ _)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)).X i)
    exact HomologicalComplex.isZero_double_X _ _ i hi hi'
  · show Limits.IsZero ((HomologicalComplex.double (chiOneB n 0 _ _ _ _)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)).X i)
    exact HomologicalComplex.isZero_double_X _ _ i hi' hi

/-- Example. The complex of a positive crossing of two strands directed upwards: its terms in the
cohomological degrees `0` and `1` are the factorizations `C(Γ⁰){1 - n}` and `C(Γ¹){-n}` of the
two resolutions, with the marks `x₁`, `x₂` at the left and right top end points and `x₃`, `x₄`
at the right and left bottom end points. -/
theorem strict_crossing_X_of_positive (n : ℕ) :
    let x := (Marking.minimal (crossing false)).boundaryMark (crossingOrient false true)
    let x₁ := x (Sum.inr 0)
    let x₂ := x (Sum.inr 1)
    let x₃ := x (Sum.inl 1)
    let x₄ := x (Sum.inl 0)
    let w := boundaryPotential n (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
    let C := strict n (crossing false) (crossingOrient false true) (Marking.minimal _)
      Sum.isLeft (by decide)
    ∃ h, let F := ofEqFunctor h ⋙ restrictFunctor x
          ((Marking.minimal _).boundaryMark_injective _) n w
      C.X 0 = F.obj ((resolutionZero n x₁ x₂ x₃ x₄).gradingShift (1 - n)) ∧
        C.X 1 = F.obj ((resolutionOne n x₁ x₂ x₃ x₄).gradingShift (-n)) := by
  intro x x₁ x₂ x₃ x₄ w C
  obtain ⟨h, e0⟩ := strict_X_of_tensorList_eq n (crossing false) (crossingOrient false true)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_crossing n false)) 0
  obtain ⟨_, e1⟩ := strict_X_of_tensorList_eq n (crossing false) (crossingOrient false true)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_crossing n false)) 1
  exact ⟨h, e0.trans (congrArg _ (if_pos rfl)),
    e1.trans (congrArg _ ((if_neg (by decide)).trans (if_pos rfl)))⟩

/-- Example. The complex of a negative crossing of two strands directed upwards: its terms in the
cohomological degrees `-1` and `0` are the factorizations `C(Γ¹){n}` and `C(Γ⁰){n - 1}`. -/
theorem strict_crossing_X_of_negative (n : ℕ) :
    let x := (Marking.minimal (crossing true)).boundaryMark (crossingOrient true true)
    let x₁ := x (Sum.inr 0)
    let x₂ := x (Sum.inr 1)
    let x₃ := x (Sum.inl 1)
    let x₄ := x (Sum.inl 0)
    let w := boundaryPotential n (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
    let C := strict n (crossing true) (crossingOrient true true) (Marking.minimal _)
      Sum.isLeft (by decide)
    ∃ h, let F := ofEqFunctor h ⋙ restrictFunctor x
          ((Marking.minimal _).boundaryMark_injective _) n w
      C.X (-1) = F.obj ((resolutionOne n x₁ x₂ x₃ x₄).gradingShift n) ∧
        C.X 0 = F.obj ((resolutionZero n x₁ x₂ x₃ x₄).gradingShift (n - 1)) := by
  intro x x₁ x₂ x₃ x₄ w C
  obtain ⟨h, e0⟩ := strict_X_of_tensorList_eq n (crossing true) (crossingOrient true true)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_crossing n true)) (-1)
  obtain ⟨_, e1⟩ := strict_X_of_tensorList_eq n (crossing true) (crossingOrient true true)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_crossing n true)) 0
  exact ⟨h, e0.trans (congrArg _ (if_pos rfl)),
    e1.trans (congrArg _ ((if_neg (by decide)).trans (if_pos rfl)))⟩

/-- Example. The complex of the curl directed upwards whose crossing is positive: its terms in the
cohomological degrees `0` and `1` are the factorizations `C(Γ⁰){1 - n}` and `C(Γ¹){-n}` in which
the marks `x₂` and `x₃` are the same mark `y`, the one on the segment that leaves the crossing
and comes back to it; they are seen over the polynomial ring in the two end points, and `y` is
no longer a variable. -/
theorem strict_curl_X_of_positive (n : ℕ) :
    let x := (Marking.minimal (curl false)).boundaryMark (curlUp false)
    let y := (Marking.minimal (curl false)).arcMark (curlUp false) ⟨Sum.inl (0, 1), rfl⟩
      ⟨0, Nat.one_pos⟩
    let w := boundaryPotential n (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool)
    let C := strict n (curl false) (curlUp false) (Marking.minimal _) Sum.isLeft (by decide)
    ∃ h, let F := ofEqFunctor h ⋙ restrictFunctor x
          ((Marking.minimal _).boundaryMark_injective _) n w
      C.X 0 = F.obj ((resolutionZero n (x (Sum.inr 0)) y y (x (Sum.inl 0))).gradingShift
          (1 - n)) ∧
        C.X 1 = F.obj ((resolutionOne n (x (Sum.inr 0)) y y (x (Sum.inl 0))).gradingShift
          (-n)) := by
  intro x y w C
  obtain ⟨h, e0⟩ := strict_X_of_tensorList_eq n (curl false) (curlUp false)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_curl n false)) 0
  obtain ⟨_, e1⟩ := strict_X_of_tensorList_eq n (curl false) (curlUp false)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_curl n false)) 1
  exact ⟨h, e0.trans (congrArg _ (if_pos rfl)),
    e1.trans (congrArg _ ((if_neg (by decide)).trans (if_pos rfl)))⟩

/-! ### Finite rank over the ring of all marks -/

/-- A zero object among the graded factorizations has no basis element. -/
theorem isEmpty_gen_of_isZero {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) (hM : Limits.IsZero M) : IsEmpty M.Gen := by
  refine ⟨fun g => M.basis.ne_zero g ?_⟩
  have h : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  exact LinearMap.congr_fun (congrArg Subtype.val h) (M.basis g)

/-- A complex of graded factorizations whose terms have finite bases and vanish outside a finite
set of degrees has finitely many basis elements in total. -/
theorem finite_gen_of_isZero {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (X : CochainComplex (GradedFactorization ι n w) ℤ) (s : Finset ℤ)
    (hs : ∀ k, k ∉ s → Limits.IsZero (X.X k)) (hf : ∀ k ∈ s, Finite (X.X k).Gen) :
    Finite (Σ k : ℤ, (X.X k).Gen) := by
  have : ∀ k : s, Finite (X.X k.1).Gen := fun k => hf k.1 k.2
  refine Finite.of_surjective
    (fun x : Σ k : s, (X.X k.1).Gen => (⟨x.1.1, x.2⟩ : Σ k : ℤ, (X.X k).Gen)) ?_
  rintro ⟨k, g⟩
  by_cases hk : k ∈ s
  · exact ⟨⟨⟨k, hk⟩, g⟩, rfl⟩
  · exact ((isEmpty_gen_of_isZero _ (hs k hk)).false g).elim

/-- Property. A factorization of finite rank placed in cohomological degree `0` is a complex
whose terms have finitely many basis elements in total. -/
theorem finite_gen_ofFactorization {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) [Finite M.Gen] :
    Finite (Σ k : ℤ, ((Piece.ofFactorization M).2.X k).Gen) := by
  refine finite_gen_of_isZero _ {0}
    (fun k hk => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simpa using hk)) ?_
  intro k hk
  obtain rfl : k = 0 := by simpa using hk
  have e : ((Piece.ofFactorization M).2.X 0) = M :=
    HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 M
  rw [e]
  infer_instance

/-- Property. The tensor product of two complexes whose terms have finitely many basis elements
in total has finitely many basis elements in total. -/
theorem finite_gen_tensor {ι : Type} {n : ℕ} (P Q : Piece ι n)
    [Finite (Σ k : ℤ, (P.2.X k).Gen)] [Finite (Σ k : ℤ, (Q.2.X k).Gen)] :
    Finite (Σ k : ℤ, ((P.tensor Q).2.X k).Gen) := by
  refine Finite.of_injective
    (fun x : Σ k : ℤ, ((P.tensor Q).2.X k).Gen =>
      ((⟨x.2.1.1.1, x.2.2.1⟩ : Σ k : ℤ, (P.2.X k).Gen),
        (⟨x.2.1.1.2, x.2.2.2⟩ : Σ k : ℤ, (Q.2.X k).Gen))) ?_
  rintro ⟨k, ⟨⟨i, j⟩, h⟩, g₁, g₂⟩ ⟨k', ⟨⟨i', j'⟩, h'⟩, g₁', g₂'⟩ e
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at e
  obtain ⟨⟨rfl, e₁⟩, rfl, e₂⟩ := e
  simp only at h h'
  subst h
  subst h'
  simp only [heq_eq_eq] at e₁ e₂
  subst e₁
  subst e₂
  rfl

/-- The tensor product of a list of complexes, each with finitely many basis elements in total,
has finitely many basis elements in total. -/
theorem finite_gen_tensorList {ι : Type} {n : ℕ} : ∀ l : List (Piece ι n),
    (∀ P ∈ l, Finite (Σ k : ℤ, (P.2.X k).Gen)) →
      Finite (Σ k : ℤ, ((Piece.tensorList l).2.X k).Gen)
  | [], _ => by
    have : Finite (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0).Gen :=
      inferInstanceAs (Finite Unit)
    exact finite_gen_ofFactorization _
  | [P], h => h P (by simp)
  | P :: Q :: l, h => by
    have := h P (by simp)
    have := finite_gen_tensorList (Q :: l) fun P' hP' => h P' (List.mem_cons_of_mem _ hP')
    exact finite_gen_tensor P (Piece.tensorList (Q :: l))

/-- The complex of a crossing has finitely many basis elements in total. -/
theorem finite_gen_crossingComplex {ι : Type} (n : ℕ) (p : Bool) (i₁ i₂ i₃ i₄ : ι) :
    Finite (Σ k : ℤ, ((crossingComplexB n p i₁ i₂ i₃ i₄).X k).Gen) := by
  have h0 : ∀ k : ℤ, Finite ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift k).Gen :=
    fun _ => inferInstanceAs (Finite (Fin 2 ⊕ Fin 2))
  have h1 : ∀ k : ℤ, Finite ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift k).Gen :=
    fun _ => inferInstanceAs (Finite (Fin 2 ⊕ Fin 2))
  cases p
  · refine finite_gen_of_isZero _ {-1, 0} (fun k hk => ?_) ?_
    · have hk' : k ≠ -1 ∧ k ≠ 0 := by simpa using hk
      exact HomologicalComplex.isZero_double_X (chiOneB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) k hk'.1 hk'.2
    · intro k hk
      have hk' : k = -1 ∨ k = 0 := by simpa using hk
      rcases hk' with rfl | rfl
      · have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X (-1)
            = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n := if_pos rfl
        rw [e]
        exact h1 _
      · have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X 0
            = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
          (if_neg (by decide)).trans (if_pos rfl)
        rw [e]
        exact h0 _
  · refine finite_gen_of_isZero _ {0, 1} (fun k hk => ?_) ?_
    · have hk' : k ≠ 0 ∧ k ≠ 1 := by simpa using hk
      exact HomologicalComplex.isZero_double_X (chiZeroB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) k hk'.1 hk'.2
    · intro k hk
      have hk' : k = 0 ∨ k = 1 := by simpa using hk
      rcases hk' with rfl | rfl
      · have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 0
            = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n) := if_pos rfl
        rw [e]
        exact h0 _
      · have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 1
            = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) :=
          (if_neg (by decide)).trans (if_pos rfl)
        rw [e]
        exact h1 _

/-- Property. The tensor product of all pieces of a marked oriented diagram, taken over the
polynomial ring in all marks and not yet seen over the end points, is free of finite rank: the
bases of its terms have finitely many elements in total. -/
theorem finite_gen_tensorList_pieces (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) :
    Finite (Σ k : ℤ, ((Piece.tensorList (pieces n D o m)).2.X k).Gen) := by
  refine finite_gen_tensorList _ fun P hP => ?_
  unfold pieces at hP
  rw [List.mem_append, List.mem_append, List.mem_ofFn, List.mem_map, List.mem_map] at hP
  rcases hP with (⟨c, rfl⟩ | ⟨p, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact finite_gen_crossingComplex n _ _ _ _ _
  · have : Finite (arcFactorizationB n p.2 p.1).Gen := inferInstanceAs (Finite (Fin 2))
    exact finite_gen_ofFactorization _
  · have : Finite (loopFactor (m.Mark o) n).Gen := inferInstanceAs (Finite (Fin n))
    exact finite_gen_ofFactorization _

/-- Property. Every term of the tensor product of all pieces of a marked oriented diagram is a
free module of finite rank over the polynomial ring in all marks. -/
theorem free_finite_tensorList_pieces_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (k : ℤ) :
    Module.Free (MvPolynomial (m.Mark o) ℚ) ((Piece.tensorList (pieces n D o m)).2.X k).carrier ∧
      Module.Finite (MvPolynomial (m.Mark o) ℚ)
        ((Piece.tensorList (pieces n D o m)).2.X k).carrier := by
  have := finite_gen_tensorList_pieces n D o m
  have : Finite ((Piece.tensorList (pieces n D o m)).2.X k).Gen :=
    Finite.of_injective
      (fun g => (⟨k, g⟩ : Σ k : ℤ, ((Piece.tensorList (pieces n D o m)).2.X k).Gen))
      fun g g' e => by simpa using e
  exact ⟨Module.Free.of_basis ((Piece.tensorList (pieces n D o m)).2.X k).basis,
    Module.Finite.of_basis ((Piece.tensorList (pieces n D o m)).2.X k).basis⟩

/-- Counterexample. Seen over the polynomial ring in the two end points only, the term of degree
`0` of the complex of the curl is not of finite rank: the mark on the segment that leaves the
crossing and comes back to it is not a variable of that ring, and its powers give infinitely many
basis elements. -/
theorem infinite_gen_strict_curl_X (n : ℕ)
    (hε : ∀ p, (curlUp false).out (Sum.inr p) = p.isLeft) :
    Infinite ((strict n (curl false) (curlUp false) (Marking.minimal _) (fun p => p.isLeft)
      hε).X 0).Gen := by
  obtain ⟨h, e, -⟩ := strict_curl_X_of_positive n
  rw [show (strict n (curl false) (curlUp false) (Marking.minimal _) (fun p => p.isLeft)
    hε).X 0 = _ from e]
  have : Nonempty {i // i ∉ Set.range ((Marking.minimal (curl false)).boundaryMark
      (curlUp false))} :=
    ⟨⟨(Marking.minimal _).arcMark (curlUp false) ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩, by
      rintro ⟨p, hp⟩
      cases hp⟩⟩
  have : Nonempty (Fin 2 ⊕ Fin 2) := ⟨Sum.inl 0⟩
  exact inferInstanceAs (Infinite ((Fin 2 ⊕ Fin 2) ×
    ({i // i ∉ Set.range ((Marking.minimal (curl false)).boundaryMark (curlUp false))} →₀ ℕ)))

/-- Property. The terms and the differential of the complex of a diagram are those of the complex
before the passage to homotopy classes of maps, seen in the homotopy category. -/
theorem complex_X_d (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (i j : ℤ) :
    (complex n D o m ε hε).X i = (toHmfAll _ n _).obj ((strict n D o m ε hε).X i) ∧
      (complex n D o m ε hε).d i j = (toHmfAll _ n _).map ((strict n D o m ε hε).d i j) :=
  ⟨rfl, rfl⟩

/-! ### The differential of a crossing and the parameter of `χ` -/

/-- Property. The complex of a diagram is the tensor product `P` of all pieces of the diagram,
seen over the polynomial ring in the end points and then in the homotopy category: terms and
differentials. -/
theorem complex_eq_of_tensorList_eq (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (P : Piece (m.Mark o) n) (hP : Piece.tensorList (pieces n D o m) = P) :
    ∃ h : P.1 = MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε),
      complex n D o m ε hε
        = (((ofEqFunctor h ⋙ restrictFunctor (m.boundaryMark o) (m.boundaryMark_injective o) n
            (boundaryPotential n ε)) ⋙ toHmfAll _ n _).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P.2 := by
  subst hP
  exact ⟨tensorList_pieces_fst n D o m ε hε, rfl⟩

/-- The change of the potential along an equality followed by the restriction to fewer variables
sends homotopic homomorphisms to homotopic homomorphisms. -/
theorem homotopic_ofEq_restrict {ι κ : Type} {n : ℕ} (f : κ → ι) (hf : Function.Injective f)
    {w' : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} (h : w' = MvPolynomial.rename f w)
    {M N : GradedFactorization ι n w'} {φ ψ : M ⟶ N} (H : GradedFactorization.Homotopic φ ψ) :
    GradedFactorization.Homotopic
      ((ofEqFunctor h ⋙ restrictFunctor f hf n w).map φ)
      ((ofEqFunctor h ⋙ restrictFunctor f hf n w).map ψ) := by
  subst h
  exact GradedFactorization.Homotopic.restrict f hf H

/-- The image under a functor of a complex with two terms and one map `f`: the two terms are the
images of the terms, and the differential is the image of `f`. -/
theorem map_double_d {C D : Type*} [Category C] [Category D] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroObject C] [Limits.HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {X₀ X₁ : C} (f : X₀ ⟶ X₁) {i₀ i₁ : ℤ}
    (hrel : (ComplexShape.up ℤ).Rel i₀ i₁) (h : i₀ ≠ i₁) :
    ∃ (e₀ : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.double f hrel)).X i₀ = F.obj X₀)
      (e₁ : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.double f hrel)).X i₁ = F.obj X₁),
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (HomologicalComplex.double f hrel)).d i₀ i₁
        = eqToHom e₀ ≫ F.map f ≫ eqToHom e₁.symm := by
  have h₀ : (HomologicalComplex.double f hrel).X i₀ = X₀ := if_pos rfl
  have h₁ : (HomologicalComplex.double f hrel).X i₁ = X₁ :=
    (if_neg h.symm).trans (if_pos rfl)
  refine ⟨congrArg F.obj h₀, congrArg F.obj h₁, ?_⟩
  have hd : (HomologicalComplex.double f hrel).d i₀ i₁ = eqToHom h₀ ≫ f ≫ eqToHom h₁.symm :=
    HomologicalComplex.double_d f hrel h
  show F.map ((HomologicalComplex.double f hrel).d i₀ i₁) = _
  rw [hd, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- Property. The choice of the parameter of `χ₀` is harmless: the complex of a positive crossing
of two strands directed upwards has the factorizations `C(Γ⁰){1 - n}` and `C(Γ¹){-n}` in the
cohomological degrees `0` and `1`, seen over the four end points, and its differential is the
homotopy class of the map `χ₀` taken with any integer parameter `μ`. -/
theorem complex_crossing_d_of_positive (n : ℕ) (μ : ℤ) :
    let x := (Marking.minimal (crossing false)).boundaryMark (crossingOrient false true)
    let x₁ := x (Sum.inr 0)
    let x₂ := x (Sum.inr 1)
    let x₃ := x (Sum.inl 1)
    let x₄ := x (Sum.inl 0)
    let w := boundaryPotential n (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
    let C := complex n (crossing false) (crossingOrient false true) (Marking.minimal _)
      Sum.isLeft (by decide)
    ∃ h : crossingPotential n x₁ x₂ x₃ x₄ = MvPolynomial.rename x w,
      let F := (ofEqFunctor h ⋙ restrictFunctor x ((Marking.minimal _).boundaryMark_injective _)
        n w) ⋙ toHmfAll _ n w
      ∃ (e₀ : C.X 0 = F.obj ((resolutionZero n x₁ x₂ x₃ x₄).gradingShift (1 - n)))
        (e₁ : C.X 1 = F.obj ((resolutionOne n x₁ x₂ x₃ x₄).gradingShift (-n))),
        C.d 0 1 = eqToHom e₀ ≫ F.map (chiZeroB n μ x₁ x₂ x₃ x₄) ≫ eqToHom e₁.symm := by
  intro x x₁ x₂ x₃ x₄ w C
  obtain ⟨h, e⟩ := complex_eq_of_tensorList_eq n (crossing false) (crossingOrient false true)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_crossing n false))
  refine ⟨h, ?_⟩
  intro F
  rw [show C = _ from e]
  obtain ⟨e₀, e₁, hd⟩ := map_double_d
    ((ofEqFunctor h ⋙ restrictFunctor x ((Marking.minimal _).boundaryMark_injective _) n w) ⋙
      toHmfAll _ n w)
    (chiZeroB n 0 x₁ x₂ x₃ x₄) (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)
  refine ⟨e₀, e₁, hd.trans (congrArg (fun t => eqToHom e₀ ≫ t ≫ eqToHom e₁.symm) ?_)⟩
  refine (toHmfAll_map_eq_iff _ _).2 (homotopic_ofEq_restrict _ _ h ?_)
  have H := homotopic_positiveCrossingHom_chiZero n μ x₁ x₂ x₃ x₄
  rwa [positiveCrossingHom_eq] at H

/-- Property. The choice of the parameter of `χ₁` is harmless: the complex of a negative crossing
of two strands directed upwards has the factorizations `C(Γ¹){n}` and `C(Γ⁰){n - 1}` in the
cohomological degrees `-1` and `0`, seen over the four end points, and its differential is the
homotopy class of the map `χ₁` taken with any integer parameter `l`. -/
theorem complex_crossing_d_of_negative (n : ℕ) (l : ℤ) :
    let x := (Marking.minimal (crossing true)).boundaryMark (crossingOrient true true)
    let x₁ := x (Sum.inr 0)
    let x₂ := x (Sum.inr 1)
    let x₃ := x (Sum.inl 1)
    let x₄ := x (Sum.inl 0)
    let w := boundaryPotential n (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
    let C := complex n (crossing true) (crossingOrient true true) (Marking.minimal _)
      Sum.isLeft (by decide)
    ∃ h : crossingPotential n x₁ x₂ x₃ x₄ = MvPolynomial.rename x w,
      let F := (ofEqFunctor h ⋙ restrictFunctor x ((Marking.minimal _).boundaryMark_injective _)
        n w) ⋙ toHmfAll _ n w
      ∃ (e₀ : C.X (-1) = F.obj ((resolutionOne n x₁ x₂ x₃ x₄).gradingShift n))
        (e₁ : C.X 0 = F.obj ((resolutionZero n x₁ x₂ x₃ x₄).gradingShift (n - 1))),
        C.d (-1) 0 = eqToHom e₀ ≫ F.map (chiOneB n l x₁ x₂ x₃ x₄) ≫ eqToHom e₁.symm := by
  intro x x₁ x₂ x₃ x₄ w C
  obtain ⟨h, e⟩ := complex_eq_of_tensorList_eq n (crossing true) (crossingOrient true true)
    (Marking.minimal _) (fun p => p.isLeft) (by decide) _
    (congrArg Piece.tensorList (pieces_crossing n true))
  refine ⟨h, ?_⟩
  intro F
  rw [show C = _ from e]
  obtain ⟨e₀, e₁, hd⟩ := map_double_d
    ((ofEqFunctor h ⋙ restrictFunctor x ((Marking.minimal _).boundaryMark_injective _) n w) ⋙
      toHmfAll _ n w)
    (chiOneB n 0 x₁ x₂ x₃ x₄) (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by decide)
  refine ⟨e₀, e₁, hd.trans (congrArg (fun t => eqToHom e₀ ≫ t ≫ eqToHom e₁.symm) ?_)⟩
  refine (toHmfAll_map_eq_iff _ _).2 (homotopic_ofEq_restrict _ _ h ?_)
  have H := homotopic_negativeCrossingHom_chiOne n l x₁ x₂ x₃ x₄
  rwa [negativeCrossingHom_eq] at H


/-- Property. The parameters of the maps `χ₀` and `χ₁` do not matter: `complex` takes the
parameter `0` at every crossing, and the complex built in the same way with the parameter `μ c`
at the crossing `c` is the same complex of objects and morphisms of the homotopy category of
graded factorizations. -/
theorem complex_eq_complexWith (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (μ : D.Crossing → ℤ) :
    complex n D o m ε hε = complexWith n D o m ε hε μ :=
  (complexWith_eq_complex n D o m ε hε μ).symm

/-! ### The cube of resolutions -/

/-- Property. The cube of resolutions: the tensor product of all pieces of a marked oriented
diagram splits into summands indexed by the choices `t` of a resolution at every crossing.  The
summand at `t` sits in the cohomological degree that is the number of crossings where `t` is
true minus the number of negative crossings, and the differential has no component between two
choices unless the second arises from the first by changing one value from false to true. -/
theorem exists_splitting_tensorList_pieces (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) :
    ∃ S : Splitting (Piece.tensorList (pieces n D o m)).2 (Fin D.numCrossings → Bool),
      (∀ t, S.deg t
        = ∑ c, ((if t c then 1 else 0) - (if isPositive D o c then 0 else 1) : ℤ)) ∧
      ∀ t t', (∀ c, t c = false → t' ≠ Function.update t c true) → S.mat t t' = 0 := by
  obtain ⟨S, h1, -, h3, -⟩ := exists_splitting_pieces n D o m
  refine ⟨S, fun t => (h1 t).trans (Finset.sum_congr rfl fun c _ => ?_), h3⟩
  exact crossingSplitting_deg n _ _ _ _ _ _

/-- A term of a complex with a splitting is zero in a degree in which no summand sits. -/
theorem isZero_X_of_splitting {C : Type*} [Category C] [Preadditive C]
    {X : CochainComplex C ℤ} {T : Type} [Fintype T] (S : Splitting X T) (k : ℤ)
    (hk : ∀ t, S.deg t ≠ k) : Limits.IsZero (X.X k) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← S.sum_π_ι k]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [S.ι_eq_zero k t (fun h => hk t h.symm), Limits.comp_zero]

/-- Property. The complex of a marked oriented diagram vanishes in the cohomological degrees
above the number of its positive crossings and below minus the number of its negative
crossings. -/
theorem isZero_complex_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (k : ℤ)
    (hk : ((Finset.univ.filter fun c => isPositive D o c = true).card : ℤ) < k ∨
      k < -((Finset.univ.filter fun c => isPositive D o c = false).card : ℤ)) :
    Limits.IsZero ((complex n D o m ε hε).X k) := by
  obtain ⟨S, h1, -⟩ := exists_splitting_tensorList_pieces n D o m
  have hpos : ∀ t : Fin D.numCrossings → Bool,
      (∑ c, ((if t c then 1 else 0) - (if isPositive D o c then 0 else 1) : ℤ))
        ≤ ((Finset.univ.filter fun c => isPositive D o c = true).card : ℤ) := by
    intro t
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    cases t c <;> cases isPositive D o c <;> simp
  have hneg : ∀ t : Fin D.numCrossings → Bool,
      -((Finset.univ.filter fun c => isPositive D o c = false).card : ℤ)
        ≤ ∑ c, ((if t c then 1 else 0) - (if isPositive D o c then 0 else 1) : ℤ) := by
    intro t
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    cases t c <;> cases isPositive D o c <;> simp
  have hz : Limits.IsZero ((Piece.tensorList (pieces n D o m)).2.X k) := by
    refine isZero_X_of_splitting S k fun t ht => ?_
    rw [h1 t] at ht
    rcases hk with hk | hk
    · exact absurd (ht ▸ hpos t) (not_le.2 hk)
    · exact absurd (ht ▸ hneg t) (not_le.2 hk)
  exact Functor.map_isZero (toHmfAll _ n _)
    (Functor.map_isZero (ofEqFunctor (tensorList_pieces_fst n D o m ε hε) ⋙
      restrictFunctor (m.boundaryMark o) (m.boundaryMark_injective o) n
        (boundaryPotential n ε)) hz)

/-! ### The terms have finite-dimensional cohomology -/

/-- Property. Every term of the complex of a marked oriented tangle diagram has finite-dimensional
cohomology: its cohomology spaces in the two parities and in all degrees, taken together, form a
finite-dimensional rational vector space.  This is the condition that defines the factorizations
of the category `hmf_w` among all graded factorizations of `w`; it holds although the term has
infinite rank over the polynomial ring in the end points as soon as the diagram has a mark that
is not an end point.  The reason is that the `n`-th power of the variable at such a mark acts on
the term by a map homotopic to zero. -/
theorem finite_cohomology_complex_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (i : ℤ) :
    Module.Finite ℚ
      (⨁ p : ZMod 2 × ℤ, (cohomologyFunctor p.1 p.2).obj ((complex n D o m ε hε).X i)) := by
  have := finite_gen_tensorList_pieces n D o m
  have hG : Finite ((Piece.tensorList (pieces n D o m)).2.X i).Gen :=
    Finite.of_injective
      (fun g => (⟨i, g⟩ : Σ k : ℤ, ((Piece.tensorList (pieces n D o m)).2.X k).Gen))
      fun g g' e => by simpa using e
  have : Finite (((Piece.tensorList (pieces n D o m)).2.X i).ofEq
      (tensorList_pieces_fst n D o m ε hε)).Gen := hG
  exact GradedFactorization.finite_directSum_cohomology_restrict (m.boundaryMark o)
    (m.boundaryMark_injective o)
    (((Piece.tensorList (pieces n D o m)).2.X i).ofEq (tensorList_pieces_fst n D o m ε hε))
    (fun k hk => ⟨n, Submodule.mem_sup_left (isNullHomotopic_tensorList_pieces_X n D o m k hk i)⟩)

/-! ### Closed diagrams: back to finite-dimensional vector spaces -/

/-- Value. The complex of the diagram without crossings and without components, for any `n`, is
the polynomial ring without variables placed in cohomological degree `0`, the empty tensor
product: the homology of the resulting complex of rational vector spaces is the ground field in
cohomological degree `0`, even parity and degree `0`, and zero otherwise. -/
theorem finite_and_finrank_homology_complex_empty (n : ℕ)
    (O : (TangleB.PD.ofLinkCode Diagram.Example.empty).Orientation)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (i j : ℤ) :
    Module.Finite ℚ ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode Diagram.Example.empty) O
        (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.empty)) ε hε)).homology i) ∧
    Module.finrank ℚ ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode Diagram.Example.empty) O
        (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.empty)) ε hε)).homology i)
      = if i = 0 ∧ e = 0 ∧ j = 0 then 1 else 0 :=
  finite_and_finrank_homology_complex_of_loops_eq_zero Diagram.Example.empty O rfl rfl n ε hε
    e j (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode Diagram.Example.empty) O
        (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.empty)) ε hε)) rfl i

/-- Example. The complex of the diagram of the unknot without crossings, for any `n`: taking the
cohomology of its factorizations in the parity `e` and the degree `j` gives a complex of rational
vector spaces whose homology is finite-dimensional, of dimension one in cohomological degree `0`,
odd parity and each of the degrees `1 - n, 3 - n, …, n - 1`, and zero otherwise.  This is the
algebra `ℚ[X]/(Xⁿ)` with its grading shifted. -/
theorem finite_and_finrank_homology_complex_unknot (n : ℕ)
    (O : (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)).Orientation)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (i j : ℤ) :
    Module.Finite ℚ ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)) O
        (Marking.minimal (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1))) ε hε)).homology i) ∧
    Module.finrank ℚ ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)) O
        (Marking.minimal (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1))) ε hε)).homology i)
      = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 :=
  finite_and_finrank_homology_complex_of_loops_eq_one (Diagram.Example.unlink 1) O rfl rfl n ε hε
    e j (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)) O
        (Marking.minimal (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1))) ε hε)) rfl i

/-- Example. Marks do not change the homology: the complex of the diagram of the unknot without
crossings with one mark placed on the circle, for any `n`, has the same homology as the complex
of the diagram without marks, of dimension one in cohomological degree `0`, odd parity and each
of the degrees `1 - n, 3 - n, …, n - 1`, and zero otherwise.  Here the circle is cut by its mark
into one arc, and the factor `A⟨1⟩` is replaced by the factorization of that arc. -/
theorem finite_and_finrank_homology_complex_unknot_of_loopMarks_eq_one (n : ℕ)
    (O : (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)).Orientation)
    (m : Marking (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1))) (hm : ∀ l, m.loopMarks l = 1)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (i j : ℤ) :
    Module.Finite ℚ ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)) O m ε hε)).homology i) ∧
    Module.finrank ℚ ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)) O m ε hε)).homology i)
      = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 :=
  finite_and_finrank_homology_complex_of_loopMarks_eq_one (Diagram.Example.unlink 1) O rfl rfl m
    hm n ε hε e j (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode (Diagram.Example.unlink 1)) O m ε hε)) rfl i

/-- Example. For `n = 1`, the complex of the diagram of the unknot with one positive crossing,
the diagram that a move of type I turns into the diagram without crossings: taking the cohomology
of its factorizations gives complexes of rational vector spaces with finite-dimensional homology
which, the two parities taken together, is the ground field in cohomological degree `0` and
degree `0`, and zero otherwise. -/
theorem finite_and_finrank_homology_complex_one_kink
    (O : (TangleB.PD.ofLinkCode Diagram.Example.kink).Orientation)
    (hO : ∀ d, O.out (Sum.inl d) = decide (d.2 = 1 ∨ d.2 = 2))
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (i j : ℤ) :
    let H : ZMod 2 → ModuleCat ℚ := fun e =>
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 1 (TangleB.PD.ofLinkCode Diagram.Example.kink) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.kink)) ε hε)).homology i
    (∀ e, Module.Finite ℚ (H e)) ∧
      Module.finrank ℚ (H 0) + Module.finrank ℚ (H 1) = if i = 0 ∧ j = 0 then 1 else 0 := by
  intro H
  have k := fun e : ZMod 2 =>
    finite_and_finrank_homology_complex_one_of_numCrossings_eq_one Diagram.Example.kink O
      rfl rfl (by decide) hO ε hε e j
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 1 (TangleB.PD.ofLinkCode Diagram.Example.kink) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.kink)) ε hε)) rfl i
  refine ⟨fun e => (k e).1, ((congrArg₂ (· + ·) (k 0).2 (k 1).2).trans ?_)⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- Example. For `n = 1`, the complex of the diagram of the unknot with one negative crossing:
the homology, the two parities taken together, is again the ground field in cohomological degree
`0` and degree `0`, and zero otherwise. -/
theorem finite_and_finrank_homology_complex_one_kinkNeg
    (O : (TangleB.PD.ofLinkCode Diagram.Example.kinkNeg).Orientation)
    (hO : ∀ d, O.out (Sum.inl d) = decide (d.2 = 1 ∨ d.2 = 2))
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (i j : ℤ) :
    let H : ZMod 2 → ModuleCat ℚ := fun e =>
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 1 (TangleB.PD.ofLinkCode Diagram.Example.kinkNeg) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.kinkNeg)) ε hε)).homology i
    (∀ e, Module.Finite ℚ (H e)) ∧
      Module.finrank ℚ (H 0) + Module.finrank ℚ (H 1) = if i = 0 ∧ j = 0 then 1 else 0 := by
  intro H
  have k := fun e : ZMod 2 =>
    finite_and_finrank_homology_complex_one_of_numCrossings_eq_one Diagram.Example.kinkNeg O
      rfl rfl (by decide) hO ε hε e j
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 1 (TangleB.PD.ofLinkCode Diagram.Example.kinkNeg) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.kinkNeg)) ε hε)) rfl i
  refine ⟨fun e => (k e).1, ((congrArg₂ (· + ·) (k 0).2 (k 1).2).trans ?_)⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-! ### Which crossing is positive: link diagrams for `n = 2` -/

/-- An orientation of the tangle code of a link diagram that has the directions of the
orientation `o` at the crossings and on the components without crossings is the orientation
`linkOrientation D o`. -/
theorem eq_linkOrientation (D : Diagram.PD) (o : D.Orientation)
    (O : (TangleB.PD.ofLinkCode D).Orientation) (hO : ∀ d, O.out (Sum.inl d) = o.out d)
    (hl : ∀ l, O.loopDir l = o.loopDir l) : O = linkOrientation D o := by
  obtain ⟨out, h1, h2, ld⟩ := O
  have e1 : out = Sum.elim o.out fun _ => false := by
    funext d
    rcases d with d | p
    · exact hO d
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
  have e2 : ld = o.loopDir := funext hl
  subst e1 e2
  rfl

/-- Property. The signs against the usual ones: a crossing of an oriented link diagram is
positive for the complex exactly when its local writhe is `-1`, that is, when it is a negative
crossing in the right-handed convention. -/
theorem isPositive_iff_sign_eq_neg_one (D : Diagram.PD) (o : D.Orientation)
    (O : (TangleB.PD.ofLinkCode D).Orientation) (hO : ∀ d, O.out (Sum.inl d) = o.out d)
    (c : D.Crossing) :
    isPositive (TangleB.PD.ofLinkCode D) O c = true ↔ D.sign o c = -1 := by
  have hs : D.sign ⟨o.out, o.out_edge, o.out_opp, O.loopDir⟩ c = D.sign o c := rfl
  rw [eq_linkOrientation D ⟨o.out, o.out_edge, o.out_opp, O.loopDir⟩ O hO fun _ => rfl,
    isPositive_iff_sign_mirror, Diagram.PD.mirror_sign D ⟨o.out, o.out_edge, o.out_opp, O.loopDir⟩
      ⟨o.out, o.out_edge, o.out_opp, O.loopDir⟩ rfl c, hs, neg_eq_iff_eq_neg]

/-- Value. In the standard diagram of the Hopf link with the directions of `hopfOrientation`
both crossings have local writhe `+1` and are negative for the complex; with one component
reversed both have local writhe `-1` and are positive for the complex. -/
theorem isPositive_hopf (O : (TangleB.PD.ofLinkCode Diagram.Example.hopf).Orientation) :
    ((∀ d, O.out (Sum.inl d) = Diagram.Example.hopfOrientation.out d) →
        ∀ c, Diagram.Example.hopf.sign Diagram.Example.hopfOrientation c = 1 ∧
          isPositive (TangleB.PD.ofLinkCode Diagram.Example.hopf) O c = false) ∧
      ((∀ d, O.out (Sum.inl d) = Diagram.Example.hopfOrientationNeg.out d) →
        ∀ c, Diagram.Example.hopf.sign Diagram.Example.hopfOrientationNeg c = -1 ∧
          isPositive (TangleB.PD.ofLinkCode Diagram.Example.hopf) O c = true) := by
  refine ⟨fun hO c => ?_, fun hO c => ?_⟩
  · have hs : Diagram.Example.hopf.sign Diagram.Example.hopfOrientation c = 1 := by
      revert c
      decide
    refine ⟨hs, ?_⟩
    rw [← Bool.not_eq_true, isPositive_iff_sign_eq_neg_one _ _ O hO, hs]
    decide
  · have hs : Diagram.Example.hopf.sign Diagram.Example.hopfOrientationNeg c = -1 := by
      revert c
      decide
    exact ⟨hs, (isPositive_iff_sign_eq_neg_one _ _ O hO c).2 hs⟩

/-- The homology of the Khovanov bracket over the rational numbers is finite-dimensional. -/
theorem finite_bracketHomology (D : Diagram.PD) (a b : ℤ) :
    Module.Finite ℚ (KhovanovB.bracketHomology ℚ D a b) :=
  inferInstanceAs (Module.Finite ℚ
    (↥(LinearMap.ker (KhovanovB.differential ℚ D) ⊓ KhovanovB.bracketPiece ℚ D a b) ⧸
      ((KhovanovB.bracketPiece ℚ D (a - 1) b).map (KhovanovB.differential ℚ D)).comap
        (LinearMap.ker (KhovanovB.differential ℚ D) ⊓ KhovanovB.bracketPiece ℚ D a b).subtype))

/-- Property. For `n = 2` the complex of a planar oriented link diagram computes the rational
Khovanov homology of the mirror image with the second degree reversed: taking the cohomology of
its factorizations gives complexes of rational vector spaces with finite-dimensional homology,
and in cohomological degree `i` and degree `j` the dimensions in the two parities add up to the
dimension of the Khovanov homology, in the bidegree `(i, -j)`, of the mirror image with the same
directions of the strands. -/
theorem finite_and_finrank_homology_complex_two (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsPlanar) (O : (TangleB.PD.ofLinkCode D).Orientation)
    (hO : ∀ d, O.out (Sum.inl d) = o.out d) (hl : ∀ l, O.loopDir l = o.loopDir l)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (i j : ℤ) :
    let H : ZMod 2 → ModuleCat ℚ := fun e =>
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 2 (TangleB.PD.ofLinkCode D) O
          (Marking.minimal (TangleB.PD.ofLinkCode D)) ε hε)).homology i
    (∀ e, Module.Finite ℚ (H e)) ∧
      Module.finrank ℚ (H 0) + Module.finrank ℚ (H 1) = Module.finrank ℚ
        (KhovanovB.homology ℚ D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ i (-j)) := by
  intro H
  obtain rfl := eq_linkOrientation D o O hO hl
  obtain rfl : ε = fun _ => false := funext fun p => p.elim (fun i => i.elim0) fun i => i.elim0
  obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv_homology_mirror D o hD i j
  have e' : (H 0 × H 1) ≃ₗ[ℚ]
      KhovanovB.homology ℚ D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ i (-j) := e
  have hF : Module.Finite ℚ
      (KhovanovB.homology ℚ D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ i (-j)) :=
    finite_bracketHomology D.mirror _ _
  have hP : Module.Finite ℚ (H 0 × H 1) := Module.Finite.equiv e'.symm
  have h0 : Module.Finite ℚ (H 0) :=
    Module.Finite.of_surjective (LinearMap.fst ℚ (H 0) (H 1)) LinearMap.fst_surjective
  have h1 : Module.Finite ℚ (H 1) :=
    Module.Finite.of_surjective (LinearMap.snd ℚ (H 0) (H 1)) LinearMap.snd_surjective
  refine ⟨fun e => ?_, ?_⟩
  · have h2 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases h2 e with rfl | rfl
    · exact h0
    · exact h1
  · rw [← Module.finrank_prod, e'.finrank_eq]

/-- Value. For `n = 2`, the complex of the standard diagram of the Hopf link directed so that
both crossings have local writhe `+1`: the homology, the two parities taken together, is
one-dimensional in the bidegrees `(0, 0)`, `(0, 2)`, `(-2, 4)` and `(-2, 6)`, and zero in all the
others.  These crossings are negative for the complex, so the classes outside the cohomological
degree `0` are in the degree `-2`; the Poincaré polynomial `1 + q² + t⁻²q⁴ + t⁻²q⁶` is that of
the Khovanov homology `1 + q⁻² + t⁻²q⁻⁴ + t⁻²q⁻⁶` of the mirror image with `q` inverted. -/
theorem finite_and_finrank_homology_complex_two_hopf
    (O : (TangleB.PD.ofLinkCode Diagram.Example.hopf).Orientation)
    (hO : ∀ d, O.out (Sum.inl d) = Diagram.Example.hopfOrientation.out d)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (i j : ℤ) :
    let H : ZMod 2 → ModuleCat ℚ := fun e =>
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 2 (TangleB.PD.ofLinkCode Diagram.Example.hopf) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.hopf)) ε hε)).homology i
    (∀ e, Module.Finite ℚ (H e)) ∧
      Module.finrank ℚ (H 0) + Module.finrank ℚ (H 1)
        = if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = -2 ∧ (j = 4 ∨ j = 6)) then 1 else 0 := by
  intro H
  obtain ⟨hF, hr⟩ := finite_and_finrank_homology_complex_two Diagram.Example.hopf
    Diagram.Example.hopfOrientation (by decide) O hO (fun l => l.elim0) ε hε i j
  obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv_homology_mirror Diagram.Example.hopf
    Diagram.Example.hopfOrientation (by decide) i j
  exact ⟨hF, hr.trans (e.finrank_eq.symm.trans (finrank_linkHomology_two_hopf i j))⟩

/-- Value. For `n = 2`, the complex of the same diagram with one component reversed, so that
both crossings have local writhe `-1` and are positive for the complex: the homology is
one-dimensional in the bidegrees `(0, 0)`, `(0, -2)`, `(2, -4)` and `(2, -6)`, and zero in all
the others.  The classes outside the cohomological degree `0` are now in the degree `2`: the
complex tells the two Hopf links apart. -/
theorem finite_and_finrank_homology_complex_two_hopf_neg
    (O : (TangleB.PD.ofLinkCode Diagram.Example.hopf).Orientation)
    (hO : ∀ d, O.out (Sum.inl d) = Diagram.Example.hopfOrientationNeg.out d)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (i j : ℤ) :
    let H : ZMod 2 → ModuleCat ℚ := fun e =>
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 2 (TangleB.PD.ofLinkCode Diagram.Example.hopf) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.hopf)) ε hε)).homology i
    (∀ e, Module.Finite ℚ (H e)) ∧
      Module.finrank ℚ (H 0) + Module.finrank ℚ (H 1)
        = if (i = 0 ∧ (j = 0 ∨ j = -2)) ∨ (i = 2 ∧ (j = -4 ∨ j = -6)) then 1 else 0 := by
  intro H
  obtain ⟨hF, hr⟩ := finite_and_finrank_homology_complex_two Diagram.Example.hopf
    Diagram.Example.hopfOrientationNeg (by decide) O hO (fun l => l.elim0) ε hε i j
  obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv_homology_mirror Diagram.Example.hopf
    Diagram.Example.hopfOrientationNeg (by decide) i j
  exact ⟨hF, hr.trans (e.finrank_eq.symm.trans (finrank_linkHomology_two_hopf_neg i j))⟩

/-- Property. The Euler characteristic for `n = 2` of the standard diagram of the Hopf link with
two crossings of local writhe `+1` is the one of the Khovanov homology of the same diagram, not of
its mirror image: in the degree `j` both are the coefficient of `qʲ` in `1 + q² + q⁴ + q⁶`, as
`P₂(L)` is the Euler characteristic of `H(L)`. -/
theorem eulerChar_complex_two_hopf
    (O : (TangleB.PD.ofLinkCode Diagram.Example.hopf).Orientation)
    (hO : ∀ d, O.out (Sum.inl d) = Diagram.Example.hopfOrientation.out d)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (j : ℤ) :
    let h : ℤ → ℤ := fun i => ∑ e : ZMod 2, (Module.finrank ℚ
      ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 2 (TangleB.PD.ofLinkCode Diagram.Example.hopf) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.hopf)) ε hε)).homology i) : ℤ)
    ∑ i ∈ Finset.Icc (-2) 2, (i.negOnePow : ℤ) * h i =
      (KhovanovB.gradedEulerChar ℚ Diagram.Example.hopf Diagram.Example.hopfOrientation).coeff j := by
  intro h
  have hh : ∀ i, h i = if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = -2 ∧ (j = 4 ∨ j = 6)) then 1 else 0 :=
    fun i => by
      have := (finite_and_finrank_homology_complex_two_hopf O hO ε hε i j).2
      simp only [h, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl,
        Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide)]
      exact_mod_cast this
  rw [show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} from rfl, KhovanovB.EulerCharacteristicSanity.gradedEulerChar_hopf]
  by_cases h0 : j = 0 <;> by_cases h2 : j = 2 <;> by_cases h4 : j = 4 <;> by_cases h6 : j = 6 <;>
    simp [hh, h0, h2, h4, h6, Int.negOnePow_def, ← LaurentPolynomial.T_zero, eq_comm (b := j)]

/-- Property. The marks do not matter (Proposition 35 of the source): the complexes of an
oriented tangle diagram with any two markings are isomorphic in the homotopy category of
complexes over `hmfAll`. -/
theorem nonempty_complex_iso_of_markings (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m m' : Marking D) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    Nonempty
      ((HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε))
            (ComplexShape.up ℤ)).obj (complex n D o m ε hε) ≅
        (HomotopyCategory.quotient _ _).obj (complex n D o m' ε hε)) :=
  ((wiringCalculus n).complexEquiv_strict_dartComplex D o m ε hε).trans
    ((wiringCalculus n).complexEquiv_strict_dartComplex D o m' ε hε).symm

/-- Value. For `n = 2`, the complex of the diagram of the unknot with one crossing has the
homology of the diagram without crossings, as the first Reidemeister move demands: it is
one-dimensional in the bidegrees `(0, -1)` and `(0, 1)`, and zero in all the others.  Unlike for
`n = 1`, the factorization of the wide edge is not contractible here. -/
theorem finite_and_finrank_homology_complex_two_kink
    (O : (TangleB.PD.ofLinkCode Diagram.Example.kink).Orientation)
    (hO : ∀ d, O.out (Sum.inl d) = Diagram.Example.kinkOrientation.out d)
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (i j : ℤ) :
    let H : ZMod 2 → ModuleCat ℚ := fun e =>
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex 2 (TangleB.PD.ofLinkCode Diagram.Example.kink) O
          (Marking.minimal (TangleB.PD.ofLinkCode Diagram.Example.kink)) ε hε)).homology i
    (∀ e, Module.Finite ℚ (H e)) ∧
      Module.finrank ℚ (H 0) + Module.finrank ℚ (H 1)
        = if i = 0 ∧ (j = -1 ∨ j = 1) then 1 else 0 := by
  intro H
  obtain ⟨hF, hr⟩ := finite_and_finrank_homology_complex_two Diagram.Example.kink
    Diagram.Example.kinkOrientation (by decide) O hO (fun l => l.elim0) ε hε i j
  obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv_homology_mirror Diagram.Example.kink
    Diagram.Example.kinkOrientation (by decide) i j
  exact ⟨hF, hr.trans (e.finrank_eq.symm.trans (finrank_linkHomology_two_kink i j))⟩

end complex

end KhovanovRozansky
