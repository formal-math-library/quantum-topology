import Canon.KhovanovRozansky.DiagramPotential
import Canon.Lemmas.Tangle.ExampleCodes
import Mathlib.Tactic

/-!
# Tests for the potential of an oriented tangle diagram

The potential is computed for a curl, for a crossing with its strands directed alike and
oppositely, and for a diagram with six end points; it vanishes for a diagram without end points.
Its coefficient at `xᵢⁿ⁺¹` is the sign of the end point `i`, it is homogeneous, it changes sign
when all strands are reversed, and it is the potential of the tensor product of all pieces of a
marked diagram.
-/

namespace KhovanovRozansky

open TangleB.PD.Example MatrixFactorization

variable {a b : ℕ}

/-- Example. The curl directed from its bottom end point to its top end point, with either
crossing: the potential is `x_topⁿ⁺¹ - x_bottomⁿ⁺¹`, as for an arc from the bottom mark to the top
mark. -/
theorem potential_curlUp (n : ℕ) (ov : Bool) :
    potential n (curl ov) (curlUp ov)
      = MvPolynomial.X (Sum.inr 0) ^ (n + 1) - MvPolynomial.X (Sum.inl 0) ^ (n + 1) := by
  simp [potential, boundaryPotential, Fintype.sum_sum_type, curlUp]
  ring

/-- Value. A crossing with both strands directed upwards: the top end points are the outgoing ones
and the potential is `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`. -/
theorem potential_crossingOrient_up (n : ℕ) (ov : Bool) :
    potential n (crossing ov) (crossingOrient ov true)
      = MvPolynomial.X (Sum.inr 0) ^ (n + 1) + MvPolynomial.X (Sum.inr 1) ^ (n + 1)
        - MvPolynomial.X (Sum.inl 0) ^ (n + 1) - MvPolynomial.X (Sum.inl 1) ^ (n + 1) := by
  simp [potential, boundaryPotential, Fintype.sum_sum_type, Fin.sum_univ_two, crossingOrient]
  ring

/-- Value. A crossing with one strand directed upwards from the lower left end point and the other
one downwards: the strands end at the upper right and at the lower right end point, and start at
the other two. -/
theorem potential_crossingOrient_down (n : ℕ) (ov : Bool) :
    potential n (crossing ov) (crossingOrient ov false)
      = MvPolynomial.X (Sum.inr 1) ^ (n + 1) + MvPolynomial.X (Sum.inl 1) ^ (n + 1)
        - MvPolynomial.X (Sum.inl 0) ^ (n + 1) - MvPolynomial.X (Sum.inr 0) ^ (n + 1) := by
  simp [potential, boundaryPotential, Fintype.sum_sum_type, Fin.sum_univ_two, crossingOrient]
  ring

/-- Value. Six end points: two on the bottom line, where the strands start at the first and end at
the second, and four on the top line, where the strands end at the first and the fourth and start
at the other two. -/
theorem potential_arcsOrient (n : ℕ) :
    potential n arcs arcsOrient
      = MvPolynomial.X (Sum.inl 1) ^ (n + 1) + MvPolynomial.X (Sum.inr 0) ^ (n + 1)
        + MvPolynomial.X (Sum.inr 3) ^ (n + 1) - MvPolynomial.X (Sum.inl 0) ^ (n + 1)
        - MvPolynomial.X (Sum.inr 1) ^ (n + 1) - MvPolynomial.X (Sum.inr 2) ^ (n + 1) := by
  simp [potential, boundaryPotential, Fintype.sum_sum_type, Fin.sum_univ_succ, arcsOrient]
  ring

/-- Value. A diagram without end points, that is, a link diagram, has the potential zero. -/
theorem potential_of_closed (n : ℕ) (D : TangleB.PD 0 0) (o : D.Orientation) :
    potential n D o = 0 := by
  simp [potential, boundaryPotential]

/-- Property. The coefficient of `xᵢⁿ⁺¹` in the potential is the sign of the end point `i`: `-1`
where the strand starts and `1` where it ends. -/
theorem coeff_potential (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (p : Fin a ⊕ Fin b) :
    MvPolynomial.coeff (Finsupp.single p (n + 1)) (potential n D o)
      = if o.out (Sum.inr p) = true then -1 else 1 := by
  unfold potential boundaryPotential
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single p]
  · rw [MvPolynomial.X_pow_eq_monomial]
    split_ifs <;> simp
  · intro q _ hq
    have hne : Finsupp.single q (n + 1) ≠ Finsupp.single p (n + 1) := fun h =>
      hq ((Finsupp.single_left_inj (Nat.succ_ne_zero n)).1 h)
    rw [MvPolynomial.X_pow_eq_monomial]
    split_ifs
    · rw [neg_one_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_monomial, if_neg hne, neg_zero]
    · rw [one_mul, MvPolynomial.coeff_monomial, if_neg hne]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- Property. The potential is homogeneous of degree `2 n + 2`, every end point having degree
`2`. -/
theorem hasDegree_potential (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) :
    HasDegree (potential n D o) (2 * (n + 1)) := by
  unfold potential boundaryPotential
  refine HasDegree.sum _ _ _ fun p _ => ?_
  have h : HasDegree ((MvPolynomial.X p : MvPolynomial (Fin a ⊕ Fin b) ℚ) ^ (n + 1))
      (2 * (n + 1)) :=
    ((HasDegree.X p).pow (n + 1)).congr (by push_cast; ring)
  split_ifs
  · exact (HasDegree.one.neg.mul h).congr (zero_add _)
  · exact (HasDegree.one.mul h).congr (zero_add _)

/-- Property. Two oriented diagrams whose strands are directed alike at every end point have the
same potential, whatever their crossings are. -/
theorem potential_congr (n : ℕ) (D D' : TangleB.PD a b) (o : D.Orientation) (o' : D'.Orientation)
    (h : ∀ p : Fin a ⊕ Fin b, o'.out (Sum.inr p) = o.out (Sum.inr p)) :
    potential n D' o' = potential n D o := by
  unfold potential
  exact congrArg (boundaryPotential n) (funext h)

/-- Property. Reversing the strands at all end points changes the sign of the potential. -/
theorem potential_eq_neg_of_reversed (n : ℕ) (D D' : TangleB.PD a b) (o : D.Orientation)
    (o' : D'.Orientation) (h : ∀ p : Fin a ⊕ Fin b, o'.out (Sum.inr p) = !o.out (Sum.inr p)) :
    potential n D' o' = -potential n D o := by
  unfold potential boundaryPotential
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  beta_reduce
  rw [h p]
  rcases o.out (Sum.inr p) with _ | _ <;> simp

/-- Property. The tensor product of all pieces of a marked oriented diagram is a factorization of
the potential of the diagram, written in the marks at the end points. -/
theorem tensorList_pieces_fst_eq_rename_potential (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) :
    (complex.Piece.tensorList (complex.pieces n D o m)).1
      = MvPolynomial.rename (m.boundaryMark o) (potential n D o) :=
  complex.tensorList_pieces_fst n D o m _ fun _ => rfl

/-- Non-example. The potential of the curl is not zero, and it is not the potential `x_bottomⁿ⁺¹ -
x_topⁿ⁺¹` with the two signs exchanged. -/
theorem potential_curlUp_ne (n : ℕ) (ov : Bool) :
    potential n (curl ov) (curlUp ov) ≠ 0 ∧
      potential n (curl ov) (curlUp ov)
        ≠ MvPolynomial.X (Sum.inl 0) ^ (n + 1) - MvPolynomial.X (Sum.inr 0) ^ (n + 1) := by
  have h := coeff_potential n (curl ov) (curlUp ov) (Sum.inr 0)
  have hne : (Finsupp.single (Sum.inl 0 : Fin 1 ⊕ Fin 1) (n + 1))
      ≠ Finsupp.single (Sum.inr 0) (n + 1) := fun h =>
    Sum.inl_ne_inr ((Finsupp.single_left_injective (Nat.succ_ne_zero n)) h)
  constructor
  · intro h0
    rw [h0] at h
    simp [curlUp] at h
  · intro h0
    rw [h0, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      if_neg hne, if_pos rfl] at h
    simp [curlUp] at h
    norm_num at h

end KhovanovRozansky
