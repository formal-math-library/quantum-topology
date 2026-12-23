/-
Tests for the grading and the split Grothendieck rings of Rouquier's category of quiver Hecke
algebras.
-/
import Canon.Algebra.GradedQuiverHeckeAlgebra
import Canon.KacMoody.HalfDecategorification
import Canon.KacMoody.StandardDatum
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Lemmas.KacMoody.HalfDecategorification
import Canon.Lemmas.KacMoody.HalfDecategorificationFactorial
import Canon.Lemmas.KacMoody.HalfDecategorificationSerre
import Canon.Lemmas.KacMoody.HalfDecategorificationThree
import Canon.Lemmas.KacMoody.HalfDividedPowerStep
import Canon.Lemmas.KacMoody.HalfSerreGeneral
import Canon.Lemmas.KacMoody.SerreLift
import Canon.Lemmas.KacMoody.Spanning.Datum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Tests for the decategorification of the category `B`

* The unit and the products of classes of objects in `B_i^{≤1}` and in `B_{•i}^{≤1}`; the first
  divided-power classes, which are different, satisfy `[E_s^{(1)}]^2 = 2 [E_s^{(2)}]` and do not
  commute for two joined colours.
* The decompositions `[E_s]^2 = 2 [E_s^{(2)}]`, `[E_s]^3 = 6 [E_s^{(3)}]` and
  `[E_s]^n = n! [E_s^{(n)}]` for every `n` (Lemma 4.1 of the source).
* Their graded forms `[E_s]^2 = (T^{d_s} + T^{-d_s}) [E_s^{(2)}]`,
  `[E_s]^3 = (T^{d_s} + T^{-d_s}) (T^{2 d_s} + 1 + T^{-2 d_s}) [E_s^{(3)}]` and
  `[E_s]^n = [n]_s! [E_s^{(n)}]` for every `n`, with the quantum factorial
  `QuantumGroup.qFactorial` at `T^{d_s}`; the first holds for no other grading shift of the
  divided power and takes the form with the factor `T^{2 d_s}` for the opposite grading shift.
* The Serre relation `[E_s] [E_t] [E_s] = [E_t] [E_s^{(2)}] + [E_s^{(2)}] [E_t]` for
  `a_st = -1`, in `B_i^{≤1}`, for the matrix of a graph, and in `B_{•i}^{≤1}`.
* The Serre relation for every `a_st = -m`:
  `∑_{i = 0}^{m + 1} (-1)^i [E_s^{(i)}] [E_t] [E_s^{(m + 1 - i)}] = 0` in `B_i^{≤1}` and, with no
  power of the variable, in `B_{•i}^{≤1}` (`Canon/Lemmas/KacMoody/HalfSerreGeneral.lean`); in
  type `B₂` with the matrix `Q` of Khovanov and Lauda it has four terms.
* The degrees of the generating arrows, also for the matrix `Q` of Khovanov and Lauda of a
  Cartan datum (`KacMoody.standardDatum`) and over the quotient `k•` of any ring by the
  coefficients of `Q` of the wrong degree.
* Rouquier's ring `k•` of a Cartan datum with its matrix `Q`: `Q` has the homogeneity that the
  grading asks for, every scalar of `k•` having degree zero; over his ring `k` it has not, already
  in type `A₂`.
* The action of the variable by the grading shift, the values of the grading shift of the
  divided powers, and the invariance of the graded divided power `E_s^{(n)}` under turning the
  diagrams upside down: its class is the class of the image of `b_n` turned upside down with
  the opposite grading shift, `-3 d_s` against `3 d_s` for three strands.
-/

namespace KacMoody.B

universe u w

open CategoryTheory CategoryTheory.Bicategory

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The unit of `B_i^{≤1}` is the class of the unit object. -/
theorem K0_one : (1 : K0 k Q) = K0.of k Q (𝟙 (obj k Q)) :=
  (SplitGrothendieck.classOf_id _).symm

/-- In `B_i^{≤1}` the product of the classes of the objects of two words is the class of the
object of their concatenation: `[E_v] [E_w] = [E_v E_w]`. -/
theorem K0_of_mul (v w : List I) :
    K0.of k Q (word k Q v) * K0.of k Q (word k Q w) = K0.of k Q (word k Q (v ++ w)) :=
  SplitGrothendieck.classOf_comp (word k Q w) (word k Q v)

/-- For the graph with two vertices joined by an edge, over `ℚ`, the product of the classes of
`E_0` and `E_1`, the class of `E_0 E_1`, is not the class of `E_1 E_0`: the order of the product
matters. -/
theorem K0_of_mul_ne :
    K0.of ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2)))
        (E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0) *
      K0.of ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2)))
        (E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1) ≠
    K0.of ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2)))
      (word ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) [1, 0]) :=
  K0.of_mul_of_ne _ (by simp [KLRAlgebra.graphDatum])

/-- The class of `E_s^{(0)}` is the unit of `B_i^{≤1}`. -/
theorem divClass_zero (s : I) : divClass k Q s 0 = 1 :=
  (SplitGrothendieck.classOfIdem_congr _ (halfDivCell_zero s) _ (Category.id_comp _)).trans
    (SplitGrothendieck.classOf_id _)

/-- The class of `E_s^{(1)}` is the class of `E_s`. -/
theorem divClass_one (s : I) : divClass k Q s 1 = K0.of k Q (E k Q s) :=
  SplitGrothendieck.classOfIdem_congr _ (halfDivCell_one s) _ (Category.id_comp _)

/-- For one colour over `ℚ`, the class of the second divided power `E^{(2)}` is not the class
of `E E`: the divided power is a proper summand. -/
theorem divClass_two_ne :
    divClass ℚ (fun _ _ : Unit => 0) () 2 ≠
      K0.of ℚ (fun _ _ : Unit => 0)
        (E ℚ (fun _ _ : Unit => 0) () ≫ E ℚ (fun _ _ : Unit => 0) ()) :=
  divClass_two_ne_of_comp _

/-- The square of the class of `E_s` is twice the class of the second divided power:
`[E_s]^2 = 2 [E_s^{(2)}]`, the case `n = 2` of `E_s^n ≃ n! · E_s^{(n)}`. -/
theorem K0_of_E_mul_self (s : I) :
    K0.of k Q (E k Q s) * K0.of k Q (E k Q s) = divClass k Q s 2 + divClass k Q s 2 :=
  K0.of_E_mul_self k Q s

/-- For one colour over `ℚ`, the class of the second divided power `E^{(2)}` is not zero. -/
theorem divClass_two_ne_zero : divClass ℚ (fun _ _ : Unit => 0) () 2 ≠ 0 :=
  divClass_two_ne_zero_of_nontrivial _

/-- For one colour over `ℚ`, the classes of the divided powers `E^{(2)}` and `E^{(1)}` are
different. -/
theorem divClass_two_ne_divClass_one :
    divClass ℚ (fun _ _ : Unit => 0) () 2 ≠ divClass ℚ (fun _ _ : Unit => 0) () 1 :=
  divClass_two_ne_divClass_one_of_nontrivial _

/-- The relation `e_s e_s = 2 e_s^{(2)}` of the divided powers holds for their classes:
`[E_s^{(1)}] [E_s^{(1)}] = 2 [E_s^{(2)}]`. -/
theorem divClass_one_mul_self (s : I) :
    divClass k Q s 1 * divClass k Q s 1 = 2 • divClass k Q s 2 := by
  rw [divClass_one, K0_of_E_mul_self, two_nsmul]

/-- The cube of the class of `E_s` is six times the class of the third divided power:
`[E_s]^3 = 6 [E_s^{(3)}]`, the case `n = 3` of `E_s^n ≃ n! · E_s^{(n)}`. -/
theorem K0_of_E_pow_three (s : I) :
    K0.of k Q (E k Q s) * K0.of k Q (E k Q s) * K0.of k Q (E k Q s) = 6 • divClass k Q s 3 :=
  ((congrArg (· * K0.of k Q (E k Q s)) (K0_of_mul k Q [s] [s])).trans
    (K0_of_mul k Q [s, s] [s])).trans (K0.of_power_three k Q s)

/-- The relation `e_s^3 = 6 e_s^{(3)}` of the divided powers holds for their classes:
`[E_s^{(1)}]^3 = 6 [E_s^{(3)}]`. -/
theorem divClass_one_pow_three (s : I) :
    divClass k Q s 1 * divClass k Q s 1 * divClass k Q s 1 = 6 • divClass k Q s 3 := by
  rw [divClass_one, K0_of_E_pow_three]

/-- Lemma 4.1 of the source for every `n`: `E_s^n` is the sum of `n!` copies of the divided
power `E_s^{(n)}`, so that the `n`-th power of the class of `E_s` is `n!` times the class of the
`n`-th divided power, `[E_s]^n = n! [E_s^{(n)}]`. -/
theorem K0_of_E_pow (s : I) (n : ℕ) :
    K0.of k Q (E k Q s) ^ n = n.factorial • divClass k Q s n :=
  K0.of_E_pow k Q s n

/-- The relation `e_s^n = n! e_s^{(n)}` of the divided powers holds for their classes, for every
`n`: `[E_s^{(1)}]^n = n! [E_s^{(n)}]`. -/
theorem divClass_one_pow (s : I) (n : ℕ) :
    divClass k Q s 1 ^ n = n.factorial • divClass k Q s n := by
  rw [divClass_one, K0_of_E_pow]

/-- The Serre relation for `a_st = -1`. Let `a` be a matrix of integers and `Q` a matrix of
polynomials of the kind attached to it: `Q_ts(u, v) = Q_st(v, u)` and, for `s ≠ t`, the
monomials of `Q_st` are `u^(-a_st)`, with an invertible coefficient, `v^(-a_ts)` and monomials
`u^r v^p` with `r < -a_st` and `p < -a_ts`. If `s ≠ t` and `a_st = -1`, then
`E_s E_t E_s ≃ E_t E_s^{(2)} ⊕ E_s^{(2)} E_t`, so that in `B_i^{≤1}`
`[E_s] [E_t] [E_s] = [E_t] [E_s^{(2)}] + [E_s^{(2)}] [E_t]`. -/
theorem K0_of_E_mul_of_E_mul_of_E (a : Matrix I I ℤ)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-a s t).toNat) (Q s t)))
    (hQm : ∀ s t, s ≠ t → ∀ m ∈ (Q s t).support,
      m = Finsupp.single 0 (-a s t).toNat ∨ m = Finsupp.single 1 (-a t s).toNat ∨
        (m 0 < (-a s t).toNat ∧ m 1 < (-a t s).toNat))
    {s t : I} (hst : s ≠ t) (h1 : a s t = -1) :
    K0.of k Q (E k Q s) * K0.of k Q (E k Q t) * K0.of k Q (E k Q s) =
      K0.of k Q (E k Q t) * divClass k Q s 2 + divClass k Q s 2 * K0.of k Q (E k Q t) := by
  have e : (-a s t).toNat = 1 := by rw [h1]; rfl
  have hu := hQu s t hst
  have hm := hQm s t hst
  rw [e] at hu hm
  exact K0.of_E_mul_of_E_mul_of_E k Q hst (hQs s t) hu (forall_support_of_lt_one hm)

/-- The Serre relation `e_s^{(2)} e_t - e_s e_t e_s + e_t e_s^{(2)} = 0` of the enveloping
algebra for `a_st = -1` holds for the classes of the divided powers, for `Q` of the kind
attached to the matrix `a`:
`[E_s^{(2)}] [E_t^{(1)}] - [E_s^{(1)}] [E_t^{(1)}] [E_s^{(1)}] + [E_t^{(1)}] [E_s^{(2)}] = 0`. -/
theorem divClass_serre (a : Matrix I I ℤ)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-a s t).toNat) (Q s t)))
    (hQm : ∀ s t, s ≠ t → ∀ m ∈ (Q s t).support,
      m = Finsupp.single 0 (-a s t).toNat ∨ m = Finsupp.single 1 (-a t s).toNat ∨
        (m 0 < (-a s t).toNat ∧ m 1 < (-a t s).toNat))
    {s t : I} (hst : s ≠ t) (h1 : a s t = -1) :
    divClass k Q s 2 * divClass k Q t 1 -
        divClass k Q s 1 * divClass k Q t 1 * divClass k Q s 1 +
      divClass k Q t 1 * divClass k Q s 2 = 0 := by
  rw [divClass_one, divClass_one, K0_of_E_mul_of_E_mul_of_E k Q a hQs hQu hQm hst h1]
  abel

/-- For the matrix `Q` of a simple graph and two vertices `s`, `t` joined by an edge, the
Serre relation of Khovanov and Lauda holds in `B_i^{≤1}`:
`[E_s] [E_t] [E_s] = [E_t] [E_s^{(2)}] + [E_s^{(2)}] [E_t]`. -/
theorem K0_of_E_mul_of_E_mul_of_E_of_adj (G : SimpleGraph I) {s t : I} (h : G.Adj s t) :
    K0.of k (KLRAlgebra.graphDatum G) (E k (KLRAlgebra.graphDatum G) s) *
          K0.of k (KLRAlgebra.graphDatum G) (E k (KLRAlgebra.graphDatum G) t) *
        K0.of k (KLRAlgebra.graphDatum G) (E k (KLRAlgebra.graphDatum G) s) =
      K0.of k (KLRAlgebra.graphDatum G) (E k (KLRAlgebra.graphDatum G) t) *
          divClass k (KLRAlgebra.graphDatum G) s 2 +
        divClass k (KLRAlgebra.graphDatum G) s 2 *
          K0.of k (KLRAlgebra.graphDatum G) (E k (KLRAlgebra.graphDatum G) t) := by
  have hst : KLRAlgebra.graphDatum (k := k) G s t = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    simp [KLRAlgebra.graphDatum, h, h.ne]
  have hts : KLRAlgebra.graphDatum (k := k) G t s = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    simp [KLRAlgebra.graphDatum, h.symm, h.ne']
  refine K0.of_E_mul_of_E_mul_of_E k _ h.ne ?_ ?_ ?_
  · rw [hst, hts]
    exact X_add_X_eq_rename_swap
  · rw [hst]
    exact isUnit_coeff_X_add_X
  · rw [hst]
    exact forall_support_X_add_X

/-- For the graph with two vertices joined by an edge, over `ℚ`, the classes of the first
divided powers of the two colours do not commute: `[E_0^{(1)}] [E_1^{(1)}]` is not
`[E_1^{(1)}] [E_0^{(1)}]`. -/
theorem divClass_one_mul_ne :
    divClass ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 1 *
        divClass ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 1 ≠
      divClass ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 1 *
        divClass ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 1 := by
  rw [divClass_one, divClass_one]
  intro h
  exact K0_of_mul_ne (h.trans (K0_of_mul ℚ _ [1] [0]))

/-- In the grading of `B`, the dot `x_s` has degree `2 d_s`. -/
theorem dot_mem_deg (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    dot k Q s ∈ (grading k Q C hQ).deg (E k Q s) (E k Q s) (2 * (C.d s : ℤ)) :=
  PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
    (PresentedBicategory.mem_homogeneousPart_of_eq
      (halfDot_mem_homogeneousPart C.pairing [] s [])
      (by rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]))

/-- For one colour with symmetrizer `1` over `ℚ`, where the dot has degree `2`, the dot does
not have degree `-2`. -/
theorem dot_notMem_deg_neg :
    dot ℚ (fun _ _ : Unit => 0) () ∉
      (grading ℚ (fun _ _ : Unit => 0)
        ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ => Nat.one_pos, fun _ _ => rfl⟩
        fun i j h => absurd (Subsingleton.elim i j) h).deg
        (E ℚ (fun _ _ : Unit => 0) ()) (E ℚ (fun _ _ : Unit => 0) ()) (-2) := by
  intro h
  have h2 : dot ℚ (fun _ _ : Unit => 0) () ∈
      (grading ℚ (fun _ _ : Unit => 0)
        ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ => Nat.one_pos, fun _ _ => rfl⟩
        fun i j h => absurd (Subsingleton.elim i j) h).deg
        (E ℚ (fun _ _ : Unit => 0) ()) (E ℚ (fun _ _ : Unit => 0) ()) 2 :=
    PresentedBicategory.mk_mem_grading_deg (halfDeg _) _ _
      (halfDot_mem_homogeneousPart _ [] () [])
  have hind := ((grading ℚ (fun _ _ : Unit => 0)
    ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
      fun _ => Nat.one_pos, fun _ _ => rfl⟩
    fun i j h => absurd (Subsingleton.elim i j) h).isInternal
    (E ℚ (fun _ _ : Unit => 0) ()) (E ℚ (fun _ _ : Unit => 0) ())).addSubgroup_iSupIndep
  have hd := hind.pairwiseDisjoint (show (2 : ℤ) ≠ -2 by norm_num)
  exact halfDotCell_ne_zero _ (AddSubgroup.disjoint_def.1 hd h2 h)

/-- For one colour with symmetrizer `1` over `ℚ`, the dot is homogeneous of degree `n` only
for `n = 2`. -/
theorem dot_mem_deg_iff (n : ℤ) :
    dot ℚ (fun _ _ : Unit => 0) () ∈
      (grading ℚ (fun _ _ : Unit => 0)
        ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ => Nat.one_pos, fun _ _ => rfl⟩
        fun i j h => absurd (Subsingleton.elim i j) h).deg
        (E ℚ (fun _ _ : Unit => 0) ()) (E ℚ (fun _ _ : Unit => 0) ()) n ↔ n = 2 := by
  have h2 : dot ℚ (fun _ _ : Unit => 0) () ∈
      (grading ℚ (fun _ _ : Unit => 0)
        ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ => Nat.one_pos, fun _ _ => rfl⟩
        fun i j h => absurd (Subsingleton.elim i j) h).deg
        (E ℚ (fun _ _ : Unit => 0) ()) (E ℚ (fun _ _ : Unit => 0) ()) 2 :=
    PresentedBicategory.mk_mem_grading_deg (halfDeg _) _ _
      (halfDot_mem_homogeneousPart _ [] () [])
  constructor
  · intro h
    by_contra hn
    have hind := ((grading ℚ (fun _ _ : Unit => 0)
      ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
        fun _ => Nat.one_pos, fun _ _ => rfl⟩
      fun i j h => absurd (Subsingleton.elim i j) h).isInternal
      (E ℚ (fun _ _ : Unit => 0) ()) (E ℚ (fun _ _ : Unit => 0) ())).addSubgroup_iSupIndep
    have hd := hind.pairwiseDisjoint (Ne.symm hn)
    exact halfDotCell_ne_zero _ (AddSubgroup.disjoint_def.1 hd h2 h)
  · rintro rfl
    exact h2

/-- In the grading of `B`, the crossing `τ_st` has degree `-d_s a_st`. -/
theorem cross_mem_deg (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s t : I) :
    cross k Q s t ∈ (grading k Q C hQ).deg (E k Q t ≫ E k Q s) (E k Q s ≫ E k Q t)
      (-((C.d s : ℤ) * C.cartan s t)) :=
  PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
    (halfCross_mem_homogeneousPart C.pairing [] s t [])

/-- The graded category `B_•(C)` of a Cartan datum `C`: the matrix `Q` of Khovanov and Lauda
satisfies the homogeneity that the grading asks for, and in the resulting grading the crossing
`τ_st` has degree `-d_s a_st`. -/
theorem cross_mem_deg_standardDatum (C : QuantumGroup.CartanDatum I) (s t : I) :
    cross k (standardDatum k C) s t ∈
      (grading k (standardDatum k C) C (standardDatum_isWeightedHomogeneous k C)).deg
        (E k (standardDatum k C) t ≫ E k (standardDatum k C) s)
        (E k (standardDatum k C) s ≫ E k (standardDatum k C) t)
        (-((C.d s : ℤ) * C.cartan s t)) :=
  cross_mem_deg k (standardDatum k C) C (standardDatum_isWeightedHomogeneous k C) s t

/-- The homogeneity that the grading of `B` asks of `Q_ij` is the condition that defines the
ring `k•` of the source: the coefficient of `u^r v^p` in `Q_ij` vanishes unless
`d_i r + d_j p = -d_i a_ij`. -/
theorem isWeightedHomogeneous_iff_coeff (C : QuantumGroup.CartanDatum I) (i j : I) :
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)) ↔
      ∀ m : Fin 2 →₀ ℕ, (C.d i : ℤ) * m 0 + (C.d j : ℤ) * m 1 ≠ -((C.d i : ℤ) * C.cartan i j) →
        MvPolynomial.coeff m (Q i j) = 0 := by
  have hw : ∀ m : Fin 2 →₀ ℕ, Finsupp.weight ![C.pairing i i, C.pairing j j] m =
      2 * ((C.d i : ℤ) * m 0 + (C.d j : ℤ) * m 1) := by
    intro m
    rw [Finsupp.weight_apply, Finsupp.sum_fintype m _ (fun i => by simp)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul,
      QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    ring
  constructor
  · intro h m hm
    by_contra hc
    have := h hc
    rw [hw, QuantumGroup.CartanDatum.pairing] at this
    omega
  · intro h m hm
    rw [hw, QuantumGroup.CartanDatum.pairing]
    by_contra hc
    exact hm (h m (fun h' => hc (by rw [h']; ring)))

/-- The ideal of `k` generated by the coefficients of `u^r v^p` in the `Q_ij`, `i ≠ j`, with
`d_i r + d_j p ≠ -d_i a_ij`. The ring `k•` of the source is the quotient of its universal ring
`k` by this ideal. -/
def inhomogeneousIdeal (C : QuantumGroup.CartanDatum I) : Ideal k :=
  Ideal.span {c | ∃ (i j : I) (m : Fin 2 →₀ ℕ), i ≠ j ∧
    (C.d i : ℤ) * m 0 + (C.d j : ℤ) * m 1 ≠ -((C.d i : ℤ) * C.cartan i j) ∧
    c = MvPolynomial.coeff m (Q i j)}

/-- The ideal of the coefficients of the wrong degree is zero, so that `k•` is `k` itself,
exactly when the `Q_ij` have the homogeneity that the grading of `B` asks for. -/
theorem inhomogeneousIdeal_eq_bot_iff (C : QuantumGroup.CartanDatum I) :
    inhomogeneousIdeal k Q C = ⊥ ↔
      ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
        (Q i j) (-(2 * C.pairing i j)) := by
  rw [inhomogeneousIdeal, Ideal.span_eq_bot]
  constructor
  · intro h i j hij
    exact (isWeightedHomogeneous_iff_coeff k Q C i j).2 fun m hm => h _ ⟨i, j, m, hij, hm, rfl⟩
  · rintro h c ⟨i, j, m, hij, hm, rfl⟩
    exact (isWeightedHomogeneous_iff_coeff k Q C i j).1 (h i j hij) m hm

/-- Over the quotient `k•` of any ring `k` by the ideal of the coefficients of the `Q_ij` of
the wrong degree, the images of the `Q_ij` have the homogeneity that the grading of `B` asks
for. -/
theorem isWeightedHomogeneous_map_mk (C : QuantumGroup.CartanDatum I) (i j : I) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (MvPolynomial.map (Ideal.Quotient.mk (inhomogeneousIdeal k Q C)) (Q i j))
      (-(2 * C.pairing i j)) := by
  refine (isWeightedHomogeneous_iff_coeff _ (fun i j => MvPolynomial.map
    (Ideal.Quotient.mk (inhomogeneousIdeal k Q C)) (Q i j)) C i j).2 fun m hm => ?_
  rw [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, j, m, hij, hm, rfl⟩

/-- The graded category `B_•` of the source, the category `B` over the quotient `k•` of `k` by
the ideal of the coefficients of the `Q_ij` of the wrong degree: there the dot `x_s` has degree
`2 d_s` and the crossing `τ_st` has degree `-d_s a_st`. -/
theorem dot_cross_mem_deg_quotient (C : QuantumGroup.CartanDatum I) (s t : I) :
    dot (k ⧸ inhomogeneousIdeal k Q C)
        (fun i j => MvPolynomial.map (Ideal.Quotient.mk (inhomogeneousIdeal k Q C)) (Q i j)) s ∈
      (grading (k ⧸ inhomogeneousIdeal k Q C)
        (fun i j => MvPolynomial.map (Ideal.Quotient.mk (inhomogeneousIdeal k Q C)) (Q i j)) C
        (isWeightedHomogeneous_map_mk k Q C)).deg _ _ (2 * (C.d s : ℤ)) ∧
    cross (k ⧸ inhomogeneousIdeal k Q C)
        (fun i j => MvPolynomial.map (Ideal.Quotient.mk (inhomogeneousIdeal k Q C)) (Q i j)) s t ∈
      (grading (k ⧸ inhomogeneousIdeal k Q C)
        (fun i j => MvPolynomial.map (Ideal.Quotient.mk (inhomogeneousIdeal k Q C)) (Q i j)) C
        (isWeightedHomogeneous_map_mk k Q C)).deg _ _ (-((C.d s : ℤ) * C.cartan s t)) :=
  ⟨dot_mem_deg _ _ C _ s, cross_mem_deg _ _ C _ s t⟩

/-- Over Rouquier's ring `k•` of a Cartan datum, the quotient of his universal ring by the
parameters `t_ijrs` with `d_i r + d_j s ≠ -b_ij`, the universal matrix has the homogeneity that
the grading asks for: each parameter that is left stands at a monomial of degree `-2 b_ij`. -/
theorem gradedMatrix_isWeightedHomogeneous (C : QuantumGroup.CartanDatum I) (i j : I)
    (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (QuiverHeckeAlgebra.gradedMatrix C.cartan (fun i => (C.d i : ℤ)) i j)
      (-(2 * C.pairing i j)) := by
  classical
  have hi := C.cartan_nonpos i j hij
  have hj := C.cartan_nonpos j i hij.symm
  have hs := C.symm i j
  have hw : ∀ m : Fin 2 →₀ ℕ, Finsupp.weight ![C.pairing i i, C.pairing j j] m =
      2 * ((C.d i : ℤ) * m 0 + (C.d j : ℤ) * m 1) := by
    intro m
    rw [Finsupp.weight_apply, Finsupp.sum_fintype m _ (fun i => by simp)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul,
      QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    ring
  rw [QuiverHeckeAlgebra.gradedMatrix_apply_of_ne _ _ hij]
  split_ifs with h0
  · refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    simp [QuantumGroup.CartanDatum.pairing, h0]
  refine ((MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_).add
    (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_)).add
      (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun r _ =>
        MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun p _ => ?_)
  · rw [hw, QuantumGroup.CartanDatum.pairing]
    simp [Int.toNat_of_nonneg (neg_nonneg.2 hi)]
  · rw [hw, QuantumGroup.CartanDatum.pairing]
    simp [Int.toNat_of_nonneg (neg_nonneg.2 hj), hs]
  · by_cases h : (C.d i : ℤ) * (r : ℕ) + (C.d j : ℤ) * (p : ℕ) =
        -((C.d i : ℤ) * C.cartan i j)
    · refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
      rw [hw, QuantumGroup.CartanDatum.pairing]
      simp [h]
    · rw [QuiverHeckeAlgebra.mixedParameter_eq_zero C.cartan _ hij r p h, MvPolynomial.monomial_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

/-- A scalar has degree zero: times a scalar, the dot `x_s` still has degree `2 d_s` and the
crossing `τ_st` degree `-b_st`. -/
theorem smul_dot_cross_mem_deg (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (c : k) (s t : I) :
    c • dot k Q s ∈ (grading k Q C hQ).deg _ _ (2 * (C.d s : ℤ)) ∧
    c • cross k Q s t ∈ (grading k Q C hQ).deg _ _ (-((C.d s : ℤ) * C.cartan s t)) :=
  ⟨Submodule.smul_mem (PresentedBicategory.Hom₂.degree (halfDeg _) _ _ _ _ _) _
      (dot_mem_deg _ _ C hQ s),
    Submodule.smul_mem (PresentedBicategory.Hom₂.degree (halfDeg _) _ _ _ _ _) _
      (cross_mem_deg _ _ C hQ s t)⟩

/-- Rouquier's graded category `B_•` over `k•` with its matrix: the dot `x_s` has degree `2 d_s`
and the crossing `τ_st` degree `-b_st`. -/
theorem gradedMatrix_mem_deg (C : QuantumGroup.CartanDatum I) (s t : I) :
    dot _ (QuiverHeckeAlgebra.gradedMatrix C.cartan fun i => (C.d i : ℤ)) s ∈
      (grading _ (QuiverHeckeAlgebra.gradedMatrix C.cartan fun i => (C.d i : ℤ)) C
        (gradedMatrix_isWeightedHomogeneous C)).deg _ _ (2 * (C.d s : ℤ)) ∧
    cross _ (QuiverHeckeAlgebra.gradedMatrix C.cartan fun i => (C.d i : ℤ)) s t ∈
      (grading _ (QuiverHeckeAlgebra.gradedMatrix C.cartan fun i => (C.d i : ℤ)) C
        (gradedMatrix_isWeightedHomogeneous C)).deg _ _ (-((C.d s : ℤ) * C.cartan s t)) :=
  ⟨dot_mem_deg _ _ C _ s, cross_mem_deg _ _ C _ s t⟩

/-- Over the universal ring itself the matrix is not homogeneous, already in type `A₂`: the
constant term `t_0100` of `Q_01` is not zero, so that the passage to `k•` is needed. -/
theorem parameterMatrix_not_isWeightedHomogeneous :
    ¬ MvPolynomial.IsWeightedHomogeneous
      ![(QuantumGroup.CartanDatum.typeA 2).pairing 0 0,
        (QuantumGroup.CartanDatum.typeA 2).pairing 1 1]
      (QuiverHeckeAlgebra.parameterMatrix (QuantumGroup.CartanDatum.typeA 2).cartan 0 1)
      (-(2 * (QuantumGroup.CartanDatum.typeA 2).pairing 0 1)) := by
  classical
  intro h
  have ha : (QuantumGroup.CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have hb : (QuantumGroup.CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hc : MvPolynomial.coeff 0 (QuiverHeckeAlgebra.parameterMatrix
      (QuantumGroup.CartanDatum.typeA 2).cartan 0 1) ≠ 0 := by
    rw [← MvPolynomial.constantCoeff_eq, QuiverHeckeAlgebra.parameterMatrix,
      dif_neg (by decide : (0 : Fin 2) ≠ 1), if_neg (by rw [ha]; decide)]
    have hne : (-(QuantumGroup.CartanDatum.typeA 2).cartan 0 1).toNat ≠ 0 := by rw [ha]; decide
    have hne' : (-(QuantumGroup.CartanDatum.typeA 2).cartan 1 0).toNat ≠ 0 := by rw [hb]; decide
    simp only [map_add, map_mul, map_pow, map_sum, MvPolynomial.constantCoeff_X,
      MvPolynomial.constantCoeff_C, zero_pow hne, zero_pow hne', mul_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single (⟨0, by rw [ha]; decide⟩ : Fin _),
      Finset.sum_eq_single (⟨0, by rw [hb]; decide⟩ : Fin _)]
    · simp [QuiverHeckeAlgebra.mixedParameter, MvPolynomial.X_ne_zero]
    · intro p _ hp
      exact absurd (Fin.ext (by have := p.2; simp only [hb] at this; simp at this ⊢; omega)) hp
    · simp
    · intro p _ hp
      exact absurd (Fin.ext (by have := p.2; simp only [ha] at this; simp at this ⊢; omega)) hp
    · simp
  have := h hc
  simp [QuantumGroup.CartanDatum.pairing, QuantumGroup.CartanDatum.typeA,
    QuantumGroup.CartanDatum.ofSymm] at this
  revert this
  decide

/-- The unit of `B_{•i}^{≤1}` is the class of the unit object without shift. -/
theorem gradedK0_one (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    (1 : gradedK0 k Q C hQ) = gradedK0.of k Q C hQ (𝟙 (obj k Q)) 0 :=
  gradedK0.one_eq k Q C hQ

/-- In `B_{•i}^{≤1}` the product of the classes of the objects of two words with grading shifts
is the class of the object of their concatenation with the sum of the shifts:
`[E_v(s)] [E_w(t)] = [E_v E_w(s + t)]`. -/
theorem gradedK0_of_mul (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (v w : List I) (s t : ℤ) :
    gradedK0.of k Q C hQ (word k Q v) s * gradedK0.of k Q C hQ (word k Q w) t =
      gradedK0.of k Q C hQ (word k Q (v ++ w)) (t + s) :=
  gradedK0.of_mul_of k Q C hQ (word k Q v) (word k Q w) s t

/-- In type `A_2` over `ℚ`, with the matrix `Q` of Khovanov and Lauda, the product in
`B_{•i}^{≤1}` of the classes of `E_0` and `E_1`, the class of `E_0 E_1`, is not the class of
`E_1 E_0`: the order of the product matters. -/
theorem gradedK0_of_mul_ne :
    gradedK0.of ℚ (standardDatum ℚ (QuantumGroup.CartanDatum.typeA 2))
        (QuantumGroup.CartanDatum.typeA 2) (standardDatum_isWeightedHomogeneous ℚ _)
        (E ℚ (standardDatum ℚ (QuantumGroup.CartanDatum.typeA 2)) 0) 0 *
      gradedK0.of ℚ (standardDatum ℚ (QuantumGroup.CartanDatum.typeA 2))
        (QuantumGroup.CartanDatum.typeA 2) (standardDatum_isWeightedHomogeneous ℚ _)
        (E ℚ (standardDatum ℚ (QuantumGroup.CartanDatum.typeA 2)) 1) 0 ≠
    gradedK0.of ℚ (standardDatum ℚ (QuantumGroup.CartanDatum.typeA 2))
      (QuantumGroup.CartanDatum.typeA 2) (standardDatum_isWeightedHomogeneous ℚ _)
      (word ℚ (standardDatum ℚ (QuantumGroup.CartanDatum.typeA 2)) [1, 0]) 0 :=
  gradedK0.of_mul_of_ne _ _ _ (by
    simp [standardDatum, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
      CartanMatrix.A]) 0 0 0

/-- In `B_{•i}^{≤1}` the monomial `T ^ n` acts by the grading shift by `n`:
`T ^ n • [M(t)] = [M(t + n)]`. -/
theorem T_smul_of (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (M : obj k Q ⟶ obj k Q) (t n : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • gradedK0.of k Q C hQ M t =
      gradedK0.of k Q C hQ M (t + n) :=
  gradedK0.T_smul_of k Q C hQ M t n

/-- In `B_{•i}^{≤1}` the variable `T` sends the unit to the class of the unit object with the
grading shift `1`. -/
theorem T_smul_one (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • (1 : gradedK0 k Q C hQ) =
      gradedK0.of k Q C hQ (𝟙 (obj k Q)) 1 := by
  rw [gradedK0.one_eq, gradedK0.T_smul_of, zero_add]

/-- For one colour with symmetrizer `1` over `ℚ`, the variable `T` does not send the unit of
`B_{•i}^{≤1}` to the class of the unit object with the grading shift `-1`. -/
theorem T_smul_one_ne :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        (1 : gradedK0 ℚ (fun _ _ : Unit => 0)
          ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
            fun _ => Nat.one_pos, fun _ _ => rfl⟩
          fun i j h => absurd (Subsingleton.elim i j) h) ≠
      gradedK0.of ℚ (fun _ _ : Unit => 0)
        ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ => Nat.one_pos, fun _ _ => rfl⟩
        (fun i j h => absurd (Subsingleton.elim i j) h) (𝟙 (obj ℚ (fun _ _ : Unit => 0))) (-1) := by
  rw [T_smul_one]
  exact gradedK0.of_one_ne _ _ _ (show (1 : ℤ) ≠ -1 by norm_num)

/-- For one colour with symmetrizer `1` over `ℚ`, the variable `T` does not fix the unit of
`B_{•i}^{≤1}`: the grading shift by one is not the identity. -/
theorem T_smul_one_ne_one :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        (1 : gradedK0 ℚ (fun _ _ : Unit => 0)
          ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
            fun _ => Nat.one_pos, fun _ _ => rfl⟩
          fun i j h => absurd (Subsingleton.elim i j) h) ≠ 1 := by
  rw [T_smul_one, gradedK0.one_eq]
  exact gradedK0.of_one_ne _ _ _ (show (1 : ℤ) ≠ 0 by norm_num)

/-- The endomorphism `b_n` has degree zero in the grading of `B`. -/
theorem divIdem_mem_deg_zero (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    divIdem k Q s n ∈ (grading k Q C hQ).deg (power k Q s n) (power k Q s n) 0 :=
  divIdem_mem_grading k Q C hQ s n

/-- The class of the graded divided power `E_s^{(0)}` is the unit of `B_{•i}^{≤1}`. -/
theorem gradedDivClass_zero (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    gradedDivClass k Q C hQ s 0 = 1 := by
  let _ := grading k Q C hQ
  have h : divIdem k Q s 0 = 𝟙 _ := halfDivCell_zero s
  exact (SplitGrothendieck.classOfIdem_congr _ (Subtype.ext h)
    (Subtype.ext (divIdem_comp_divIdem k Q s 0))
    (Category.id_comp _)).trans (SplitGrothendieck.classOf_id (Shifted.mk (obj k Q)))

/-- The class of the graded divided power `E_s^{(1)}` is the class of `E_s` without shift. -/
theorem gradedDivClass_one (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    gradedDivClass k Q C hQ s 1 = gradedK0.of k Q C hQ (E k Q s) 0 :=
  gradedDivClass_one_eq k Q C hQ s

/-- In `B_{•i}^{≤1}` the square of the class of `E_s` is `(T^{d_s} + T^{-d_s}) [E_s^{(2)}]`:
the two summands `E_s^{(2)}` of `E_s E_s` carry the grading shifts `d_s` and `-d_s`, the case
`n = 2` of `E_s^n ≃ [n]_s! · E_s^{(n)}` with the quantum factorial invariant under `T ↦ T⁻¹`. -/
theorem gradedDivClass_two (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    (LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ)) :
        LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s 2 =
      gradedK0.of k Q C hQ (E k Q s) 0 * gradedK0.of k Q C hQ (E k Q s) 0 := by
  rw [gradedK0.of_mul_of, add_zero]
  exact gradedDivClass_two_smul k Q C hQ s

/-- The relation `θ_s θ_s = (v_s + v_s⁻¹) θ_s^{(2)}` of the quantum divided powers holds for
the classes of the graded divided powers:
`[E_s^{(1)}] [E_s^{(1)}] = (T^{d_s} + T^{-d_s}) [E_s^{(2)}]`. -/
theorem gradedDivClass_one_mul_self (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    gradedDivClass k Q C hQ s 1 * gradedDivClass k Q C hQ s 1 =
      (LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ)) :
        LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s 2 := by
  rw [gradedDivClass_one, gradedDivClass_two]

/-- In the ring `B_{•i}^{≤1}` of the graded category `B_•(C)` of a Cartan datum `C`, with the
matrix `Q` of Khovanov and Lauda: `[E_s]^2 = (T^{d_s} + T^{-d_s}) [E_s^{(2)}]`. -/
theorem gradedDivClass_two_standardDatum (C : QuantumGroup.CartanDatum I) (s : I) :
    (LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ)) :
        LaurentPolynomial ℤ) •
      gradedDivClass k (standardDatum k C) C (standardDatum_isWeightedHomogeneous k C) s 2 =
      gradedK0.of k (standardDatum k C) C (standardDatum_isWeightedHomogeneous k C)
          (E k (standardDatum k C) s) 0 *
        gradedK0.of k (standardDatum k C) C (standardDatum_isWeightedHomogeneous k C)
          (E k (standardDatum k C) s) 0 :=
  gradedDivClass_two k (standardDatum k C) C (standardDatum_isWeightedHomogeneous k C) s

/-- In `B_{•i}^{≤1}` the cube of the class of `E_s` is `[3]_s! [E_s^{(3)}]`, with the quantum
factorial `[3]_s! = (T^{d_s} + T^{-d_s}) (T^{2 d_s} + 1 + T^{-2 d_s})` invariant under
`T ↦ T⁻¹`: the six summands `E_s^{(3)}` of `E_s E_s E_s` carry the grading shifts `3 d_s`,
`d_s`, `d_s`, `-d_s`, `-d_s`, `-3 d_s`; the case `n = 3` of `E_s^n ≃ [n]_s! · E_s^{(n)}`. -/
theorem gradedDivClass_three (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    ((LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ))) *
        (LaurentPolynomial.T (2 * (C.d s : ℤ)) + 1 + LaurentPolynomial.T (-(2 * (C.d s : ℤ)))) :
        LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s 3 =
      gradedK0.of k Q C hQ (E k Q s) 0 * gradedK0.of k Q C hQ (E k Q s) 0 *
        gradedK0.of k Q C hQ (E k Q s) 0 := by
  have h := (congrArg (· * gradedK0.of k Q C hQ (E k Q s) 0)
    (gradedK0_of_mul k Q C hQ [s] [s] 0 0)).trans (gradedK0_of_mul k Q C hQ [s, s] [s] (0 + 0) 0)
  rw [add_zero, add_zero] at h
  exact (gradedDivClass_three_smul k Q C hQ s).trans h.symm

/-- The relation `θ_s^3 = [3]_s! θ_s^{(3)}` of the quantum divided powers holds for the classes
of the graded divided powers:
`[E_s^{(1)}]^3 = (T^{d_s} + T^{-d_s}) (T^{2 d_s} + 1 + T^{-2 d_s}) [E_s^{(3)}]`. -/
theorem gradedDivClass_one_pow_three (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    gradedDivClass k Q C hQ s 1 * gradedDivClass k Q C hQ s 1 * gradedDivClass k Q C hQ s 1 =
      ((LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ))) *
        (LaurentPolynomial.T (2 * (C.d s : ℤ)) + 1 + LaurentPolynomial.T (-(2 * (C.d s : ℤ)))) :
        LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s 3 := by
  rw [gradedDivClass_one, gradedDivClass_three]

/-- For every `n`, the `n`-th power of the class of `E_s` is `[n]_s! [E_s^{(n)}]` in
`B_{•i}^{≤1}`, where `[n]_s!` is the product over `j < n` of the quantum integers
`[j + 1]_s = T^{j d_s} + T^{(j - 2) d_s} + ⋯ + T^{-j d_s}`: the `n!` summands `E_s^{(n)}` of
`E_s^n` carry the grading shifts whose generating function is the quantum factorial, which is
invariant under `T ↦ T⁻¹`. -/
theorem gradedK0_of_E_pow (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    gradedK0.of k Q C hQ (E k Q s) 0 ^ n =
      (∏ j ∈ Finset.range n, ∑ r ∈ Finset.range (j + 1),
        (LaurentPolynomial.T (((j : ℤ) - 2 * (r : ℤ)) * (C.d s : ℤ)) : LaurentPolynomial ℤ)) •
        gradedDivClass k Q C hQ s n :=
  gradedK0.of_E_pow k Q C hQ s n

/-- The powers of the unit `T^d` of the ring of Laurent polynomials are the monomials
`T^{m d}`. -/
theorem val_unit_T_zpow (d m : ℤ) (h₁ h₂) :
    (((⟨LaurentPolynomial.T d, LaurentPolynomial.T (-d), h₁, h₂⟩ : (LaurentPolynomial ℤ)ˣ) ^ m :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (m * d) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih, ← LaurentPolynomial.T_add]
    congr 1
    ring
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show LaurentPolynomial.T (-(m : ℤ) * d) * LaurentPolynomial.T (-d) = _
    rw [← LaurentPolynomial.T_add]
    congr 1
    ring

/-- The relation `θ_s^n = [n]_s! θ_s^{(n)}` of the quantum divided powers holds for the classes
of the graded divided powers, for every `n`, with the quantum factorial
`QuantumGroup.qFactorial` at the unit `T^{d_s}` of the ring of Laurent polynomials, whose
inverse is `T^{-d_s}`: `[E_s^{(1)}]^n = [n]_s! [E_s^{(n)}]`. -/
theorem gradedDivClass_one_pow (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    gradedDivClass k Q C hQ s 1 ^ n =
      QuantumGroup.qFactorial
        (⟨LaurentPolynomial.T (C.d s : ℤ), LaurentPolynomial.T (-(C.d s : ℤ)),
          by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
          by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩ :
          (LaurentPolynomial ℤ)ˣ) n •
        gradedDivClass k Q C hQ s n := by
  rw [gradedDivClass_one, gradedK0_of_E_pow]
  congr 1
  refine (Finset.prod_congr rfl fun j _ => ?_).symm
  have hs : ((j : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by positivity)
  have hn : ((j : ℤ) + 1).natAbs = j + 1 := by
    rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  rw [QuantumGroup.qInt, hs, hn, Int.cast_one, one_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [val_unit_T_zpow]
  congr 1
  push_cast
  ring

/-- The quantum Serre relation `θ_s^{(2)} θ_t - θ_s θ_t θ_s + θ_t θ_s^{(2)} = 0` for `a_st = -1`
holds for the classes of the graded divided powers, for a symmetrizable Cartan matrix and `Q`
of the kind attached to it:
`[E_s^{(2)}] [E_t^{(1)}] - [E_s^{(1)}] [E_t^{(1)}] [E_s^{(1)}] + [E_t^{(1)}] [E_s^{(2)}] = 0` in
`B_{•i}^{≤1}`, with no power of the variable: `E_s E_t E_s ≃ E_t E_s^{(2)} ⊕ E_s^{(2)} E_t` by
2-morphisms whose degrees `∓d_s` are absorbed by the grading shift `d_s` of `E_s^{(2)}`. -/
theorem gradedDivClass_serre (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-C.cartan s t).toNat) (Q s t)))
    (hQm : ∀ s t, s ≠ t → ∀ m ∈ (Q s t).support,
      m = Finsupp.single 0 (-C.cartan s t).toNat ∨ m = Finsupp.single 1 (-C.cartan t s).toNat ∨
        (m 0 < (-C.cartan s t).toNat ∧ m 1 < (-C.cartan t s).toNat))
    {s t : I} (hst : s ≠ t) (h1 : C.cartan s t = -1) :
    gradedDivClass k Q C hQ s 2 * gradedDivClass k Q C hQ t 1 -
        gradedDivClass k Q C hQ s 1 * gradedDivClass k Q C hQ t 1 * gradedDivClass k Q C hQ s 1 +
      gradedDivClass k Q C hQ t 1 * gradedDivClass k Q C hQ s 2 = 0 := by
  have e : (-C.cartan s t).toNat = 1 := by rw [h1]; rfl
  have hu := hQu s t hst
  have hm := hQm s t hst
  rw [e] at hu hm
  rw [gradedDivClass_one, gradedDivClass_one,
    gradedK0.of_E_mul_of_E_mul_of_E k Q C hQ hst h1 (hQs s t) hu (forall_support_of_lt_one hm)]
  abel

/-- For one colour over `ℚ`, with symmetrizer `d`, the grading shift of the second divided
power is forced by the relation: `(T^d + T^{-d}) T^t [E^{(2)}] = [E] [E]` holds only for
`t = 0`. In particular it fails for `t = -2 d`, that is for `b_2 E E` with the opposite grading
shift `-d`. -/
theorem gradedDivClass_two_shift_iff (C : QuantumGroup.CartanDatum Unit)
    (hQ : ∀ i j : Unit, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
        (0 : MvPolynomial (Fin 2) ℚ) (-(2 * C.pairing i j))) (t : ℤ) :
    (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
        LaurentPolynomial ℤ) • ((LaurentPolynomial.T t : LaurentPolynomial ℤ) •
          gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2) =
      gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ (E ℚ (fun _ _ : Unit => 0) ()) 0 *
        gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ (E ℚ (fun _ _ : Unit => 0) ()) 0 ↔ t = 0 := by
  constructor
  · exact gradedDivClass_two_shift_eq_zero _ C hQ
  · rintro rfl
    rw [LaurentPolynomial.T_zero, one_smul]
    exact gradedDivClass_two ℚ _ C hQ ()


/-- For one colour over `ℚ`, the class of the graded second divided power is not the class of
`E E` with the same grading shift: the divided power is a proper summand. -/
theorem gradedDivClass_two_ne (C : QuantumGroup.CartanDatum Unit)
    (hQ : ∀ i j : Unit, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
        (0 : MvPolynomial (Fin 2) ℚ) (-(2 * C.pairing i j))) :
    gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2 ≠
      gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ
        (E ℚ (fun _ _ : Unit => 0) () ≫ E ℚ (fun _ _ : Unit => 0) ()) (divShift C () 2) := by
  intro h
  have hY : gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ (E ℚ (fun _ _ : Unit => 0) ()) 0 *
      gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ (E ℚ (fun _ _ : Unit => 0) ()) 0 =
      gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ
        (E ℚ (fun _ _ : Unit => 0) () ≫ E ℚ (fun _ _ : Unit => 0) ()) 0 := by
    rw [gradedK0.of_mul_of, add_zero]
  have h1 : gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2 =
      (LaurentPolynomial.T (divShift C () 2) : LaurentPolynomial ℤ) •
        (gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ (E ℚ (fun _ _ : Unit => 0) ()) 0 *
          gradedK0.of ℚ (fun _ _ : Unit => 0) C hQ (E ℚ (fun _ _ : Unit => 0) ()) 0) := by
    rw [hY, T_smul_of, zero_add]
    exact h
  have h2 := gradedDivClass_two ℚ (fun _ _ : Unit => 0) C hQ ()
  have h3 : (LaurentPolynomial.T (divShift C () 2) *
      (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ))) :
        LaurentPolynomial ℤ) = LaurentPolynomial.T (2 * (C.d () : ℤ)) + 1 := by
    rw [show divShift C () 2 = (C.d () : ℤ) by simp [divShift], mul_add,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, two_mul]
  have h4 : (LaurentPolynomial.T (2 * (C.d () : ℤ)) : LaurentPolynomial ℤ) •
      gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2 = 0 := by
    have h5 : gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2 =
        (LaurentPolynomial.T (2 * (C.d () : ℤ)) : LaurentPolynomial ℤ) •
          gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2 +
        gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2 := by
      conv_lhs => rw [h1, ← h2, smul_smul, h3, add_smul, one_smul]
    exact right_eq_add.1 h5
  have h6 : gradedDivClass ℚ (fun _ _ : Unit => 0) C hQ () 2 = 0 := by
    have h7 := congrArg (fun y : gradedK0 ℚ (fun _ _ : Unit => 0) C hQ =>
      (LaurentPolynomial.T (-(2 * (C.d () : ℤ))) : LaurentPolynomial ℤ) • y) h4
    simp only [smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul, smul_zero] at h7
    exact h7
  have h8 := (gradedDivClass_two_shift_iff C hQ 1).1 (by
    rw [h6, smul_zero, smul_zero, ← h2, h6, smul_zero])
  exact one_ne_zero h8

/-- The divided powers `E_s^{(0)}` and `E_s^{(1)}` carry no grading shift. -/
theorem divShift_zero_one (C : QuantumGroup.CartanDatum I) (s : I) :
    divShift C s 0 = 0 ∧ divShift C s 1 = 0 := by
  simp [divShift]

/-- The divided power `E_s^{(2)}` carries the grading shift `d_s`. -/
theorem divShift_two (C : QuantumGroup.CartanDatum I) (s : I) : divShift C s 2 = C.d s := by
  simp [divShift]

/-- The variable acts on the class of the graded divided power by the grading shift:
`T^t [E_s^{(n)}]` is the class of `b_n E_s^n` with the grading shift `n (n - 1) / 2 · d_s + t`. -/
theorem T_smul_gradedDivClass (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) (t : ℤ) :
    letI := grading k Q C hQ
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s n =
      SplitGrothendieck.classOfShiftedIdem (power k Q s n) (divShift C s n + t) (divIdem k Q s n)
        (divIdem_comp_divIdem k Q s n) (divIdem_mem_grading k Q C hQ s n) := by
  let _ := grading k Q C hQ
  exact SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q s n) (divShift C s n) t
    (divIdem k Q s n) (divIdem_comp_divIdem k Q s n) (divIdem_mem_grading k Q C hQ s n)

/-- The shift of the opposite sign. The class of `b_2 E_s E_s` with the grading shift `-d_s`
satisfies `[E_s]^2 = T^{2 d_s} (T^{d_s} + T^{-d_s}) [b_2 E_s E_s (-d_s)]`: the case `n = 2` of the
form `E_s^n ≃ v^{n (n - 1) d_s} [n]_s! E_s^{(n)}`, with the factor `v^{n (n - 1) d_s}`, that
p.33 prints. That class is not the graded divided power: for one colour over `ℚ` it does not
satisfy the relation `θ_s θ_s = (v_s + v_s⁻¹) θ_s^{(2)}` of the quantum divided powers, which a
morphism of algebras as on p.46 must respect (`gradedDivClass_two_shift_iff`), and
`gradedDivClass_eq_flip` shows that the shift of `KacMoody.B.gradedDivClass` is the self-dual
one. -/
theorem gradedDivClass_two_opposite_shift (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    letI := grading k Q C hQ
    (LaurentPolynomial.T (2 * (C.d s : ℤ)) *
        (LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ))) :
          LaurentPolynomial ℤ) •
      SplitGrothendieck.classOfShiftedIdem (power k Q s 2) (-(C.d s : ℤ)) (divIdem k Q s 2)
        (divIdem_comp_divIdem k Q s 2) (divIdem_mem_grading k Q C hQ s 2) =
      gradedK0.of k Q C hQ (E k Q s) 0 * gradedK0.of k Q C hQ (E k Q s) 0 := by
  let _ := grading k Q C hQ
  have h := T_smul_gradedDivClass k Q C hQ s 2 (-(2 * (C.d s : ℤ)))
  have hs : divShift C s 2 + -(2 * (C.d s : ℤ)) = -(C.d s : ℤ) := by
    rw [divShift_two]
    ring
  rw [hs] at h
  have h2 : (LaurentPolynomial.T (2 * (C.d s : ℤ)) *
      (LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ))) :
        LaurentPolynomial ℤ) • ((LaurentPolynomial.T (-(2 * (C.d s : ℤ))) : LaurentPolynomial ℤ) •
          gradedDivClass k Q C hQ s 2) =
      gradedK0.of k Q C hQ (E k Q s) 0 * gradedK0.of k Q C hQ (E k Q s) 0 := by
    rw [smul_smul, ← gradedDivClass_two k Q C hQ s]
    congr 1
    rw [mul_assoc, mul_comm _ (LaurentPolynomial.T (-(2 * (C.d s : ℤ)))), ← mul_assoc,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
  exact (congrArg (fun y : gradedK0 k Q C hQ => (LaurentPolynomial.T (2 * (C.d s : ℤ)) *
    (LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ))) :
      LaurentPolynomial ℤ) • y) h.symm).trans h2

/-- The endomorphism `b_n` of `E_s^n` turned upside down: first the crossing `T_{w[1,n]}` of
all the strands, then the staircase of dots `X_1^{n-1} X_2^{n-2} ⋯ X_{n-1}`. -/
def divIdemFlip (s : I) (n : ℕ) : power k Q s n ⟶ power k Q s n :=
  PresentedBicategory.cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
    (halfLong k s n * halfStair k s n)
    (id (PresentedBicategory.mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)))

/-- On two strands, `b_2` is the dot on the first strand followed by the crossing, and `b_2`
turned upside down is the crossing followed by the dot on the first strand. -/
theorem divIdemFlip_two (s : I) :
    divIdem k Q s 2 = (E k Q s ◁ dot k Q s) ≫ cross k Q s s ∧
      divIdemFlip k Q s 2 = cross k Q s s ≫ (E k Q s ◁ dot k Q s) :=
  ⟨halfDivCell_two s, halfLong_mul_halfStair_two s⟩

/-- The endomorphism `b_n` turned upside down is an idempotent. -/
theorem divIdemFlip_comp_self (s : I) (n : ℕ) :
    divIdemFlip k Q s n ≫ divIdemFlip k Q s n = divIdemFlip k Q s n :=
  long_stair_comp_self k Q s n

/-- The endomorphism `b_n` turned upside down has degree zero in the grading of `B`. -/
theorem divIdemFlip_mem_deg_zero (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    divIdemFlip k Q s n ∈ (grading k Q C hQ).deg (power k Q s n) (power k Q s n) 0 :=
  long_stair_mem_grading k Q C hQ s n

/-- The images of `b_n` and of `b_n` turned upside down on `E_s^n` differ by the grading shift
`n (n - 1) d_s`, the degree of the staircase of dots: the class of `b_n E_s^n` with the grading
shift `t + n (n - 1) d_s` is the class of the image of `b_n` turned upside down with the
grading shift `t`. -/
theorem classOfShiftedIdem_divIdem_eq_flip (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) (t : ℤ) :
    letI := grading k Q C hQ
    SplitGrothendieck.classOfShiftedIdem (power k Q s n)
        (t + (n : ℤ) * ((n : ℤ) - 1) * (C.d s : ℤ)) (divIdem k Q s n)
        (divIdem_comp_divIdem k Q s n) (divIdem_mem_grading k Q C hQ s n) =
      SplitGrothendieck.classOfShiftedIdem (power k Q s n) t (divIdemFlip k Q s n)
        (divIdemFlip_comp_self k Q s n) (divIdemFlip_mem_deg_zero k Q C hQ s n) := by
  let _ := grading k Q C hQ
  have h2 : (n : ℤ) * ((n : ℤ) - 1) = 2 * (n.choose 2 : ℤ) := by
    cases n with
    | zero => simp
    | succ m =>
      have h4 := Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
      rw [← Nat.choose_two_right] at h4
      have h5 : ((m + 1).choose 2 : ℤ) * 2 = ((m : ℤ) + 1) * m := by
        exact_mod_cast h4
      push_cast
      linear_combination -h5
  exact (classOfShiftedIdem_congr _ (by rw [divShift, h2]; ring) rfl _ _ _ _).trans
    (classOfShiftedIdem_divIdem_eq_long_stair k Q C hQ s n t)

/-- The graded divided power is invariant under turning the diagrams upside down, which
negates the grading shifts: the class of `E_s^{(n)}`, the image of `b_n` on `E_s^n` with the
grading shift `n (n - 1) / 2 · d_s`, is the class of the image of `b_n` turned upside down
with the grading shift `-n (n - 1) / 2 · d_s`. -/
theorem gradedDivClass_eq_flip (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    letI := grading k Q C hQ
    gradedDivClass k Q C hQ s n =
      SplitGrothendieck.classOfShiftedIdem (power k Q s n) (-(divShift C s n))
        (divIdemFlip k Q s n) (divIdemFlip_comp_self k Q s n)
        (divIdemFlip_mem_deg_zero k Q C hQ s n) := by
  let _ := grading k Q C hQ
  exact (classOfShiftedIdem_congr _ (by ring) rfl _ _ _ _).trans
    (classOfShiftedIdem_divIdem_eq_long_stair k Q C hQ s n (-(divShift C s n)))

/-- On three strands: the class of `E_s^{(3)}` is the class of `b_3 E_s^3` with the grading
shift `3 d_s`, and it is the class of the image of `b_3` turned upside down with the grading
shift `-3 d_s`. -/
theorem gradedDivClass_three_eq_flip (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    letI := grading k Q C hQ
    gradedDivClass k Q C hQ s 3 =
        SplitGrothendieck.classOfShiftedIdem (power k Q s 3) (3 * (C.d s : ℤ)) (divIdem k Q s 3)
          (divIdem_comp_divIdem k Q s 3) (divIdem_mem_grading k Q C hQ s 3) ∧
      gradedDivClass k Q C hQ s 3 =
        SplitGrothendieck.classOfShiftedIdem (power k Q s 3) (-(3 * (C.d s : ℤ)))
          (divIdemFlip k Q s 3) (divIdemFlip_comp_self k Q s 3)
          (divIdemFlip_mem_deg_zero k Q C hQ s 3) := by
  let _ := grading k Q C hQ
  have h3 : divShift C s 3 = 3 * (C.d s : ℤ) := by
    simp [divShift, Nat.choose]
    ring
  refine ⟨classOfShiftedIdem_congr _ h3 rfl _ _ _ _, ?_⟩
  exact (gradedDivClass_eq_flip k Q C hQ s 3).trans
    (classOfShiftedIdem_congr _ (by rw [h3]) rfl _ _ _ _)

/-- In type `B₂`, where the second symmetrizer is `2`, the third divided power of the second
generator carries the grading shift `6`. -/
theorem divShift_typeB2 : divShift QuantumGroup.CartanDatum.typeB2 1 3 = 6 := by
  simp [divShift, QuantumGroup.CartanDatum.typeB2, Nat.choose]

/-- The Serre relation of the enveloping algebra for every `a_st = -m` holds for the classes of
the divided powers: if `s ≠ t`, `Q_st(u, v)` is `c u^m` with `c` invertible plus terms of lower
degree in `u`, and `Q_ts(u, v) = Q_st(v, u)`, then
`∑_{i = 0}^{m + 1} (-1)^i [E_s^{(i)}] [E_t^{(1)}] [E_s^{(m + 1 - i)}] = 0` in `B_i^{≤1}`. -/
theorem divClass_serre_general {s t : I} (hst : s ≠ t) (m : ℕ)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) :
    ∑ i ∈ Finset.range (m + 2), ((-1 : ℤ) ^ i) •
      (divClass k Q s i * divClass k Q t 1 * divClass k Q s (m + 1 - i)) = 0 := by
  simp only [divClass_one]
  exact K0.sum_neg_one_pow_smul_divClass_mul_of_E_mul_divClass k Q hst m hQs hu hm

/-- In type `B₂`, with the matrix `Q` of Khovanov and Lauda, the Serre relation of the two
colours with `a_01 = -2` has four terms:
`[E_1] [E_0^{(3)}] - [E_0] [E_1] [E_0^{(2)}] + [E_0^{(2)}] [E_1] [E_0] - [E_0^{(3)}] [E_1] = 0`
among the classes of the divided powers. -/
theorem divClass_serre_typeB2 :
    divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 1 *
          divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 3 -
        divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 1 *
            divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 1 *
          divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 2 +
        divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 2 *
            divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 1 *
          divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 1 -
      divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 3 *
        divClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 1 = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have e : (-QuantumGroup.CartanDatum.typeB2.cartan 0 1).toNat = 2 := by decide
  have hu := isUnit_coeff_standardDatum k QuantumGroup.CartanDatum.typeB2 h01
  have hm := standardDatum_support k QuantumGroup.CartanDatum.typeB2 h01
  rw [e] at hu hm
  have key := divClass_serre_general k (standardDatum k QuantumGroup.CartanDatum.typeB2) h01 2
    (standardDatum_swap k _ 0 1) hu hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at key
  norm_num [divClass_zero] at key
  rw [← key]
  abel

/-- The quantum Serre relation for every `a_st = -m` holds for the classes of the graded divided
powers, with no power of the variable: for a Cartan datum with `a_st = -m`, if `s ≠ t`,
`Q_st(u, v)` is `c u^m` with `c` invertible plus terms of lower degree in `u`, and
`Q_ts(u, v) = Q_st(v, u)`, then
`∑_{i = 0}^{m + 1} (-1)^i [E_s^{(i)}] [E_t^{(1)}] [E_s^{(m + 1 - i)}] = 0` in `B_{•i}^{≤1}`. The
grading shifts `d_s n (n - 1) / 2` of the divided powers absorb the degrees of the maps between
the terms. -/
theorem gradedDivClass_serre_general (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    {s t : I} (hst : s ≠ t) (m : ℕ) (hcart : C.cartan s t = -(m : ℤ))
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) :
    ∑ i ∈ Finset.range (m + 2), ((-1 : ℤ) ^ i) •
      (gradedDivClass k Q C hQ s i * gradedDivClass k Q C hQ t 1 *
        gradedDivClass k Q C hQ s (m + 1 - i)) = 0 := by
  simp only [gradedDivClass_one]
  exact gradedK0.sum_neg_one_pow_smul_gradedDivClass_mul_of_E_mul_gradedDivClass k Q C hQ hst m
    hcart hQs hu hm

/-- In type `B₂`, with the matrix `Q` of Khovanov and Lauda, the quantum Serre relation of the
two colours with `a_01 = -2` has four terms and no power of the variable:
`[E_1] [E_0^{(3)}] - [E_0] [E_1] [E_0^{(2)}] + [E_0^{(2)}] [E_1] [E_0] - [E_0^{(3)}] [E_1] = 0`
among the classes of the graded divided powers. -/
theorem gradedDivClass_serre_typeB2 :
    gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
            (standardDatum_isWeightedHomogeneous k _) 1 1 *
          gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
            (standardDatum_isWeightedHomogeneous k _) 0 3 -
        gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
              (standardDatum_isWeightedHomogeneous k _) 0 1 *
            gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
              (standardDatum_isWeightedHomogeneous k _) 1 1 *
          gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
            (standardDatum_isWeightedHomogeneous k _) 0 2 +
        gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
              (standardDatum_isWeightedHomogeneous k _) 0 2 *
            gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
              (standardDatum_isWeightedHomogeneous k _) 1 1 *
          gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
            (standardDatum_isWeightedHomogeneous k _) 0 1 -
      gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
          (standardDatum_isWeightedHomogeneous k _) 0 3 *
        gradedDivClass k (standardDatum k QuantumGroup.CartanDatum.typeB2) _
          (standardDatum_isWeightedHomogeneous k _) 1 1 = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have e : (-QuantumGroup.CartanDatum.typeB2.cartan 0 1).toNat = 2 := by decide
  have hu := isUnit_coeff_standardDatum k QuantumGroup.CartanDatum.typeB2 h01
  have hm := standardDatum_support k QuantumGroup.CartanDatum.typeB2 h01
  rw [e] at hu hm
  have key := gradedDivClass_serre_general k (standardDatum k QuantumGroup.CartanDatum.typeB2)
    QuantumGroup.CartanDatum.typeB2 (standardDatum_isWeightedHomogeneous k _) h01 2
    (by decide) (standardDatum_swap k _ 0 1) hu hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at key
  norm_num [gradedDivClass_zero] at key
  rw [← key]
  abel

/-- The recursion of the divided powers holds exactly for their classes:
`[E_s^{(n)}] [E_s] = (n + 1) [E_s^{(n + 1)}]`. -/
theorem divClass_mul_divClass_one (s : I) (n : ℕ) :
    divClass k Q s n * divClass k Q s 1 = (n + 1) • divClass k Q s (n + 1) := by
  rw [divClass_one]
  exact K0.divClass_mul_of_E k Q s n

/-- The rule for multiplying divided powers holds for their classes, up to the factor `b!`:
`b! [E_s^{(a)}] [E_s^{(b)}] = (a + 1) ⋯ (a + b) [E_s^{(a + b)}]`, as
`e^{(a)} e^{(b)} = binom (a + b) a • e^{(a + b)}` in the enveloping algebra. -/
theorem divClass_mul_divClass (s : I) (a b : ℕ) :
    b.factorial • (divClass k Q s a * divClass k Q s b) =
      (a + 1).ascFactorial b • divClass k Q s (a + b) := by
  rw [← mul_smul_comm, ← K0_of_E_pow, ← divClass_one]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, divClass_mul_divClass_one, smul_smul,
      ← add_assoc, Nat.ascFactorial_succ, mul_comm, add_right_comm a 1 b]

/-- For one colour over `ℚ`, the class of `E^{(2)}` has infinite order: `B_i^{≤1}` is an
integral form, not its reduction modulo an integer. -/
theorem nsmul_divClass_two_ne_zero (n : ℕ) (hn : n ≠ 0) :
    n • divClass ℚ (fun _ _ : Unit => 0) () 2 ≠ 0 := by
  intro h
  obtain ⟨χ, h2, -⟩ := exists_addMonoidHom_divClass_two (k := ℚ) (fun _ _ : Unit => 0)
  have h3 := congrArg χ h
  rw [map_nsmul, h2, map_zero, nsmul_one] at h3
  exact hn (Nat.cast_eq_zero.1 h3)

/-- For one colour over `𝔽₂`, the class of `E^{(2)}` is not twice an element of `B_i^{≤1}`: the
ring is the integral form, and scalars are not extended to the rationals. -/
theorem add_self_ne_divClass_two :
    ∀ x : K0 (ZMod 2) (fun _ _ : Unit => 0),
      x + x ≠ divClass (ZMod 2) (fun _ _ : Unit => 0) () 2 := by
  intro x h
  obtain ⟨χ, h2, -⟩ := exists_addMonoidHom_divClass_two (k := ZMod 2) (fun _ _ : Unit => 0)
  have h3 := congrArg χ h
  rw [map_add, h2] at h3
  exact (by decide : ∀ a : ZMod 2, a + a ≠ 1) _ h3

/-- The ring `ℤ[t^{±1}, t'^{±1}]` with the matrix `Q_01 = t u + t' v`, `Q_10 = t' u + t v`: for
the Cartan matrix of type `A_2` this is the ring `k•` of the source with the image of its
matrix, the one other indeterminate `t_0100` being zero in `k•` as `0 ≠ 1`. -/
noncomputable def genericA2Datum : Fin 2 → Fin 2 →
    MvPolynomial (Fin 2) (AddMonoidAlgebra ℤ (ℤ × ℤ)) := fun i j =>
  if i = j then 0
  else if i = 0 then
    MvPolynomial.C (AddMonoidAlgebra.single (1, 0) 1) * MvPolynomial.X 0 +
      MvPolynomial.C (AddMonoidAlgebra.single (0, 1) 1) * MvPolynomial.X 1
  else
    MvPolynomial.C (AddMonoidAlgebra.single (0, 1) 1) * MvPolynomial.X 0 +
      MvPolynomial.C (AddMonoidAlgebra.single (1, 0) 1) * MvPolynomial.X 1

/-- The matrix of the source over its ring `k•`, in type `A_2`, has the homogeneity that the
grading asks for, the indeterminates being of degree zero. -/
theorem genericA2Datum_isWeightedHomogeneous (i j : Fin 2) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous
      ![(QuantumGroup.CartanDatum.typeA 2).pairing i i,
        (QuantumGroup.CartanDatum.typeA 2).pairing j j]
      (genericA2Datum i j) (-(2 * (QuantumGroup.CartanDatum.typeA 2).pairing i j)) := by
  have key : ∀ (a b : AddMonoidAlgebra ℤ (ℤ × ℤ)), MvPolynomial.IsWeightedHomogeneous
      ![(2 : ℤ), 2] (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1)
      2 := fun a b => by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · simpa using (MvPolynomial.isWeightedHomogeneous_C ![(2 : ℤ), 2] a).mul
        (MvPolynomial.isWeightedHomogeneous_X _ ![(2 : ℤ), 2] 0)
    · simpa using (MvPolynomial.isWeightedHomogeneous_C ![(2 : ℤ), 2] b).mul
        (MvPolynomial.isWeightedHomogeneous_X _ ![(2 : ℤ), 2] 1)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key _ _
  · exact key _ _
  · exact absurd rfl hij

/-- Over the ring `k•` of the source in type `A_2`, an indeterminate of `k•` times the dot has
still degree `2 d_s`, and an indeterminate times the crossing of the two colours degree
`-b_01 = 1`: the grading of `B_•` is linear over `k•`, which sits in degree zero. -/
theorem genericA2Datum_smul_mem_deg (x : ℤ × ℤ) :
    (AddMonoidAlgebra.single x 1 : AddMonoidAlgebra ℤ (ℤ × ℤ)) •
        dot _ genericA2Datum 0 ∈
      (grading _ genericA2Datum _ genericA2Datum_isWeightedHomogeneous).deg
        (E _ genericA2Datum 0) (E _ genericA2Datum 0) 2 ∧
    (AddMonoidAlgebra.single x 1 : AddMonoidAlgebra ℤ (ℤ × ℤ)) •
        cross _ genericA2Datum 0 1 ∈
      (grading _ genericA2Datum _ genericA2Datum_isWeightedHomogeneous).deg
        (E _ genericA2Datum 1 ≫ E _ genericA2Datum 0)
        (E _ genericA2Datum 0 ≫ E _ genericA2Datum 1) 1 :=
  ⟨Submodule.smul_mem (PresentedBicategory.Hom₂.degree (halfDeg _) _ _ _ _ _) _
      (dot_mem_deg _ _ _ genericA2Datum_isWeightedHomogeneous 0),
    Submodule.smul_mem (PresentedBicategory.Hom₂.degree (halfDeg _) _ _ _ _ _) _
      (cross_mem_deg _ _ _ genericA2Datum_isWeightedHomogeneous 0 1)⟩

/-- For `s ≠ t` the relation `τ_ts τ_st = Q_st` is homogeneous: the double crossing has the
degree `-2 b_st` of every monomial left in `Q_st`. -/
theorem cross_comp_cross_mem_deg (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s t : I) :
    cross k Q s t ≫ cross k Q t s ∈ (grading k Q C hQ).deg (E k Q t ≫ E k Q s)
      (E k Q t ≫ E k Q s) (-(2 * C.pairing s t)) := by
  let _ := grading k Q C hQ
  refine Grading.mem_of_eq ?_
    (Grading.comp_mem (cross_mem_deg k Q C hQ s t) (cross_mem_deg k Q C hQ t s))
  have h := C.symm s t
  simp only [QuantumGroup.CartanDatum.pairing]
  omega

/-- The grading shifts act freely on the unit of `B_{•i}^{≤1}` for one colour over `ℚ`: the
classes of the unit object with different shifts are different, as `v` is not a root of unity
in `ℤ[v, v⁻¹]`. -/
theorem T_smul_one_injective :
    Function.Injective fun n : ℤ => (LaurentPolynomial.T n : LaurentPolynomial ℤ) •
      (1 : gradedK0 ℚ (fun _ _ : Unit => 0)
        ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ => Nat.one_pos, fun _ _ => rfl⟩
        fun i j h => absurd (Subsingleton.elim i j) h) := by
  intro m n h
  simp only [gradedK0.one_eq, gradedK0.T_smul_of, zero_add] at h
  by_contra hmn
  exact gradedK0.of_one_ne _ _ _ hmn h

end KacMoody.B
