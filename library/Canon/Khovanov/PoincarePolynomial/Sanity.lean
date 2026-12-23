/-
Tests for the Khovanov polynomial as a sum of graded dimensions.
-/
import Canon.Khovanov.PoincarePolynomial
import Canon.Khovanov.EulerCharacteristic.Sanity
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.IteratedPoincare

/-!
# Tests for the Khovanov polynomial as a sum of graded dimensions

The polynomial `KhovanovB.poincarePolynomial F D o` is computed for the empty diagram, the round
circle, the two diagrams of the unknot with one crossing and the Hopf link with both relative
orientations of its components, and one of its coefficients for the right-handed trefoil.  Its
coefficient of `t ^ r * q ^ j` is the dimension of the part of degree `j` of the homology in
homological degree `r`; it is the polynomial `KhovanovB.khovanovPolynomial`, which is written as
one sum over the pairs `(r, j)`; putting `-1` for `t` gives the unnormalized Jones polynomial;
and it does not change under the oriented Reidemeister moves.  The graded dimension
`KhovanovB.qdim` is computed for the space `V` with one basis vector in each of the degrees `1`
and `-1` and for its shifts.
-/

namespace KhovanovB

namespace PoincarePolynomialSanity

open Diagram LaurentPolynomial Module EulerCharacteristicSanity

/-! ### Graded dimensions -/

/-- The graded dimension of a family of coordinate spaces `F ^ (n m)` with finitely many nonzero
members is `∑ n m * q ^ m`. -/
theorem qdim_pi (F : Type) [Field F] (n : ℤ → ℕ) :
    qdim F (fun m : ℤ => Fin (n m) → F) = ∑ᶠ m : ℤ, n m • (T m : ℤ[T;T⁻¹]) := by
  unfold qdim
  exact finsum_congr fun m => by rw [Module.finrank_fin_fun]

/-- Value. The graded dimension of the space `V` with one basis vector `v₊` of degree `1` and one
basis vector `v₋` of degree `-1` is `q + q⁻¹`. -/
theorem qdim_V (F : Type) [Field F] :
    qdim F (fun m : ℤ => Fin (if m = 1 ∨ m = -1 then 1 else 0) → F) = T 1 + T (-1) := by
  rw [qdim_pi, finsum_eq_sum_of_support_subset (s := {1, -1})]
  · rw [Finset.sum_pair (by decide)]
    simp
  · intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    exact hm (by rw [if_neg h, zero_smul])

/-- Property. Shifting a graded space by `l`, so that its part of degree `m` becomes the part of
degree `m - l` of the old one, multiplies the graded dimension by `q ^ l`. -/
theorem qdim_shift (F : Type) [Field F] (W : ℤ → Type) [∀ m, AddCommGroup (W m)]
    [∀ m, Module F (W m)] (hW : (Function.support fun m => finrank F (W m)).Finite) (l : ℤ) :
    qdim F (fun m : ℤ => W (m - l)) = T l * qdim F W := by
  unfold qdim
  have hsupp : (Function.support fun m : ℤ => finrank F (W m) • (T m : ℤ[T;T⁻¹])).Finite := by
    refine hW.subset fun m hm => ?_
    simp only [Function.mem_support, ne_eq] at hm ⊢
    intro h0
    exact hm (by rw [h0, zero_smul])
  rw [mul_finsum' _ _ hsupp]
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.subRight l))
  refine finsum_congr fun m => ?_
  rw [Equiv.subRight_apply, mul_smul_comm, ← T_add, add_sub_cancel]

/-! ### Coefficients and the link with `KhovanovB.khovanovPolynomial` -/

/-- Property. The coefficient of `t ^ r * q ^ j` in the Khovanov polynomial is the dimension of
the part of degree `j` of the homology in homological degree `r`. -/
theorem coeff_coeff_poincarePolynomial (F : Type) [Field F] (D : PD) (o : D.Orientation)
    (r j : ℤ) :
    ((poincarePolynomial F D o).coeff r).coeff j = (finrank F (homology F D o r j) : ℤ) :=
  PoincareSeries.coeff_coeff_finsum_C_finsum (fun r m => finrank F (homology F D o r m))
    (finite_support_finrank F D o) (Equiv.refl ℤ) (Equiv.refl ℤ) r j

/-- Link. The sum over the homological degrees of the graded dimensions is the polynomial
`KhovanovB.khovanovPolynomial`, the sum over all bidegrees. -/
theorem poincarePolynomial_eq_khovanovPolynomial (F : Type) [Field F] (D : PD)
    (o : D.Orientation) : poincarePolynomial F D o = khovanovPolynomial F D o :=
  PoincareSeries.finsum_C_finsum_mul_T (fun r m => finrank F (homology F D o r m))
    (finite_support_finrank F D o) (Equiv.refl ℤ) (Equiv.refl ℤ)

/-- Property. The powers of `t` in the Khovanov polynomial of an oriented diagram with `n₊`
positive and `n₋` negative crossings lie between `-n₋` and `n₊`. -/
theorem coeff_poincarePolynomial_of_height (F : Type) [Field F] (D : PD) (o : D.Orientation)
    (r : ℤ)
    (h : r < -((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ∨
      ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) < r) :
    (poincarePolynomial F D o).coeff r = 0 := by
  rw [poincarePolynomial_eq_khovanovPolynomial]
  exact coeff_khovanovPolynomial_of_height F D o r h

/-! ### Values -/

/-- Value. The empty diagram has the Khovanov polynomial `1`. -/
theorem poincarePolynomial_empty (F : Type) [Field F] (o : Example.empty.Orientation) :
    poincarePolynomial F Example.empty o = 1 := by
  rw [poincarePolynomial_eq_khovanovPolynomial]
  exact khovanovPolynomial_empty F o

/-- Value. The round circle has the Khovanov polynomial `q + q⁻¹`, without `t`, and this is the
graded dimension of its homology in homological degree `0`. -/
theorem poincarePolynomial_unknot (F : Type) [Field F] (o : Example.unknot.Orientation) :
    poincarePolynomial F Example.unknot o = C (T 1 + T (-1)) ∧
      qdim F (fun m : ℤ => homology F Example.unknot o 0 m) = T 1 + T (-1) := by
  have h : poincarePolynomial F Example.unknot o = C (T 1 + T (-1)) := by
    rw [poincarePolynomial_eq_khovanovPolynomial]
    exact khovanovPolynomial_unknot F o
  refine ⟨h, ?_⟩
  have hsupp : (Function.support fun m : ℤ =>
      finrank F (homology F Example.unknot o 0 m) • (T m : ℤ[T;T⁻¹])).Finite := by
    refine ((finite_support_finrank F Example.unknot o).image Prod.snd).subset fun m hm => ?_
    simp only [Function.mem_support, ne_eq] at hm
    refine ⟨(0, m), fun h0 => hm ?_, rfl⟩
    have h0' : finrank F (homology F Example.unknot o 0 m) = 0 := h0
    rw [h0', zero_smul]
  refine LaurentPolynomial.ext fun j => ?_
  have hj := coeff_coeff_poincarePolynomial F Example.unknot o 0 j
  rw [h] at hj
  unfold qdim
  rw [PoincareSeries.coeff_finsum _ hsupp j, finsum_eq_single _ j (fun m hm => by
    rw [AddMonoidAlgebra.coeff_smul_apply, T_apply, if_neg hm, smul_zero])]
  rw [AddMonoidAlgebra.coeff_smul_apply, T_apply, if_pos rfl, nsmul_eq_mul, mul_one, ← hj]
  simp

/-- Value. The diagram of the unknot with one positive crossing has the Khovanov polynomial
`q + q⁻¹` of the round circle. -/
theorem poincarePolynomial_kink (F : Type) [Field F] :
    poincarePolynomial F Example.kink Example.kinkOrientation = C (T 1 + T (-1)) := by
  rw [poincarePolynomial_eq_khovanovPolynomial]
  exact khovanovPolynomial_kink F

/-- Value. The diagram of the unknot with one negative crossing has the Khovanov polynomial
`q + q⁻¹` of the round circle as well. -/
theorem poincarePolynomial_kinkNeg (F : Type) [Field F] :
    poincarePolynomial F Example.kinkNeg Example.kinkNegOrientation = C (T 1 + T (-1)) := by
  rw [poincarePolynomial_eq_khovanovPolynomial]
  exact khovanovPolynomial_kinkNeg F

/-- Value. The Hopf link with two positive crossings has the Khovanov polynomial
`1 + q ^ 2 + t ^ 2 * q ^ 4 + t ^ 2 * q ^ 6`, over every field. -/
theorem poincarePolynomial_hopf (F : Type) [Field F] :
    poincarePolynomial F Example.hopf Example.hopfOrientation =
      C (1 + T 2) + C (T 4 + T 6) * T 2 := by
  rw [poincarePolynomial_eq_khovanovPolynomial]
  exact khovanovPolynomial_hopf F

/-- Value. The Hopf link with two negative crossings has the Khovanov polynomial
`1 + q ^ (-2) + t ^ (-2) * q ^ (-4) + t ^ (-2) * q ^ (-6)`: negative powers of `t` occur. -/
theorem poincarePolynomial_hopfNeg (F : Type) [Field F] :
    poincarePolynomial F Example.hopf Example.hopfOrientationNeg =
      C (1 + T (-2)) + C (T (-4) + T (-6)) * T (-2) := by
  rw [poincarePolynomial_eq_khovanovPolynomial]
  exact khovanovPolynomial_hopfNeg F

/-- Value. The coefficient of `t ^ 3 * q ^ 9` in the Khovanov polynomial of the right-handed
trefoil is `1`: the homology in homological degree `3` has a part of degree `9`, of dimension
one. -/
theorem coeff_poincarePolynomial_trefoilRight (F : Type) [Field F] :
    ((poincarePolynomial F Example.trefoilRight Example.trefoilRightOrientation).coeff 3).coeff 9
      = 1 := by
  rw [poincarePolynomial_eq_khovanovPolynomial]
  exact (coeff_khovanovPolynomial_trefoilRight F).1

/-- Value. The Khovanov polynomial of the right-handed trefoil involves `t`: it is not a
polynomial in `q` alone, as the polynomial of the round circle is. -/
theorem poincarePolynomial_trefoilRight_ne_C (F : Type) [Field F] (P : ℤ[T;T⁻¹]) :
    poincarePolynomial F Example.trefoilRight Example.trefoilRightOrientation ≠ C P := by
  intro h
  have h39 := coeff_poincarePolynomial_trefoilRight F
  rw [h] at h39
  simp at h39

/-! ### Properties -/

/-- Property. Putting `-1` for `t` in the Khovanov polynomial of a planar diagram gives its
unnormalized Jones polynomial. -/
theorem eval₂_neg_one_poincarePolynomial (F : Type) [Field F] (D : PD) (hD : D.IsPlanar)
    (o : D.Orientation) :
    eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (poincarePolynomial F D o) =
      LinkPoly.unnormalizedJones D o := by
  rw [poincarePolynomial_eq_khovanovPolynomial, eval₂_neg_one_khovanovPolynomial]
  exact gradedEulerChar_eq_unnormalizedJones F D hD o

/-- Property. The Khovanov polynomial does not change under an oriented Reidemeister move
between planar diagrams, of any of the three types and in any of its oriented forms. -/
theorem poincarePolynomial_of_isOrientedMove (F : Type) [Field F]
    (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) (X Y : Σ D : PD, D.Orientation)
    (h : PD.IsOrientedMove τ X Y) (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) :
    poincarePolynomial F X.1 X.2 = poincarePolynomial F Y.1 Y.2 := by
  rw [poincarePolynomial_eq_khovanovPolynomial, poincarePolynomial_eq_khovanovPolynomial]
  unfold khovanovPolynomial
  refine finsum_congr fun p => ?_
  obtain ⟨e⟩ := nonempty_homologyEquiv_of_isPlanarStep F ⟨hX, hY, Or.inr ⟨τ, Or.inl h⟩⟩ p.1 p.2
  rw [e.finrank_eq]

end PoincarePolynomialSanity

end KhovanovB
