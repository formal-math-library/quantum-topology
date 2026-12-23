/-
Tests for the parameters of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.StandardDatum
import Canon.KacMoody.TwoCategory.Sanity
import Canon.KLR.GraphCartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for the parameters of Khovanov and Lauda

The matrix `KacMoody.standardDatum` vanishes on the diagonal, is `1` for orthogonal labels and
`u ^ (-a i j) + v ^ (-a j i)` otherwise; it is symmetric under exchanging the labels together
with the variables, homogeneous for the degrees of the dots, and its coefficient of
`u ^ (-a i j)` is `1`. For the Cartan datum of a graph it is the matrix of the graph that
Khovanov and Lauda use for their rings `R(ν)`, and in type `B₂` it is `u ^ 2 + v` and
`u + v ^ 2`. Its divided difference, the correction term of the braid relation, vanishes for
orthogonal labels and is the sum of the `d_ij` ways to distribute `d_ij - 1` dots otherwise.
In the 2-category `KacMoody.U` with this matrix the double crossing of two strands with the
same label vanishes, and that of two strands with different labels is the identity for
orthogonal labels and otherwise the sum of `-a i j` dots on the strand labelled `i` and
`-a j i` dots on the strand labelled `j`.
-/

namespace KacMoody.StandardDatumTest

universe u v w

open QuantumGroup CategoryTheory PresentedBicategory Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Values

variable (k : Type w) [CommSemiring k] (C : CartanDatum I)

/-- A double crossing of two strands with the same label vanishes: `Q i i = 0`. -/
theorem standardDatum_self (i : I) : standardDatum k C i i = 0 := by
  simp [standardDatum]

/-- For orthogonal labels, `a i j = 0`, a double crossing is the identity: `Q i j = 1`. -/
theorem standardDatum_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0) :
    standardDatum k C i j = 1 := by
  simp [standardDatum, hij, h]

/-- For labels that are not orthogonal, `Q i j = u ^ (-a i j) + v ^ (-a j i)`. -/
theorem standardDatum_of_cartan_ne_zero {i j : I} (hij : i ≠ j) (h : C.cartan i j ≠ 0) :
    standardDatum k C i j =
      MvPolynomial.X 0 ^ (-C.cartan i j).toNat + MvPolynomial.X 1 ^ (-C.cartan j i).toNat := by
  simp [standardDatum, hij, h]

omit k [CommSemiring k] in
/-- The exponents are the numbers `d_ij = -a i j` themselves: for `i ≠ j` the entry `a i j` is
not positive, so nothing is cut off. -/
theorem toNat_neg_cartan {i j : I} (hij : i ≠ j) :
    ((-C.cartan i j).toNat : ℤ) = -C.cartan i j := by
  have h := C.cartan_nonpos i j hij
  omega

/-- Two labels are orthogonal in one order if and only if they are in the other. -/
theorem cartan_eq_zero_comm (i j : I) : C.cartan i j = 0 ↔ C.cartan j i = 0 := by
  have hs := C.symm i j
  have hi := C.d_pos i
  have hj := C.d_pos j
  constructor
  · intro h
    rw [h, mul_zero] at hs
    rcases mul_eq_zero.mp hs.symm with h1 | h1
    · omega
    · exact h1
  · intro h
    rw [h, mul_zero] at hs
    rcases mul_eq_zero.mp hs with h1 | h1
    · omega
    · exact h1

/-- The symmetry of the matrix: `Q i j (u, v) = Q j i (v, u)`. -/
theorem standardDatum_swap (i j : I) :
    standardDatum k C i j =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (standardDatum k C j i) := by
  by_cases hij : i = j
  · subst hij
    simp [standardDatum]
  · have hji : ¬ j = i := fun h => hij h.symm
    by_cases h : C.cartan i j = 0
    · have h' := (cartan_eq_zero_comm C i j).mp h
      simp [standardDatum, hij, hji, h, h']
    · have h' : ¬ C.cartan j i = 0 := fun h1 => h ((cartan_eq_zero_comm C i j).mpr h1)
      simp [standardDatum, hij, hji, h, h', add_comm]

/-- For `i ≠ j` the polynomial `Q i j` is homogeneous of degree `-2 (i · j)` when `u` has the
degree `i · i` of a dot on a strand labelled `i` and `v` the degree `j · j`. -/
theorem standardDatum_homogeneous (i j : I) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (standardDatum k C i j)
      (-(2 * C.pairing i j)) :=
  standardDatum_isWeightedHomogeneous k C i j hij

/-- For `i ≠ j` the coefficient of `u ^ (-a i j)` in `Q i j` is `1`. -/
theorem coeff_standardDatum (i j : I) (hij : i ≠ j) :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (standardDatum k C i j)
      = 1 := by
  classical
  by_cases h : C.cartan i j = 0
  · simp [standardDatum, hij, h]
  · have hi : C.cartan i j ≤ 0 := C.cartan_nonpos i j hij
    have hn : (-C.cartan i j).toNat ≠ 0 := by omega
    have hne : ¬ Finsupp.single (1 : Fin 2) (-C.cartan j i).toNat =
        Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat := by
      intro he
      have := congrArg (fun f => f 0) he
      simp at this
      exact hn this.symm
    simp [standardDatum, hij, h, MvPolynomial.coeff_X_pow, hne]

/-- Over a nontrivial ring no `Q i j` with `i ≠ j` vanishes. -/
theorem standardDatum_ne_zero [Nontrivial k] (i j : I) (hij : i ≠ j) :
    standardDatum k C i j ≠ 0 := by
  intro h
  have h1 := coeff_standardDatum k C i j hij
  rw [h, MvPolynomial.coeff_zero] at h1
  exact zero_ne_one h1

/-- In type `B₂`, with the short root first: `Q 0 1 = u ^ 2 + v` and `Q 1 0 = u + v ^ 2`. -/
theorem standardDatum_typeB2 :
    standardDatum k CartanDatum.typeB2 0 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ∧
      standardDatum k CartanDatum.typeB2 1 0 = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 := by
  constructor
  · simp [standardDatum, CartanDatum.typeB2, CartanMatrix.B]
  · simp [standardDatum, CartanDatum.typeB2, CartanMatrix.B]

/-- In type `B₂` the two polynomials `Q 0 1` and `Q 1 0` differ: the matrix is symmetric only
together with the exchange of the variables. -/
theorem standardDatum_typeB2_ne [Nontrivial k] :
    standardDatum k CartanDatum.typeB2 0 1 ≠ standardDatum k CartanDatum.typeB2 1 0 := by
  intro h
  rw [(standardDatum_typeB2 k).1, (standardDatum_typeB2 k).2] at h
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 2)) h
  simp [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at h1

end Values

section Graph

/-- For the Cartan datum of a graph the matrix is the one of the graph: `u + v` on an edge and
`1` for two distinct vertices that are not joined. -/
theorem standardDatum_graphCartanDatum (R : Type w) [CommRing R] (G : SimpleGraph I) :
    standardDatum R (KLRAlgebra.graphCartanDatum G) = KLRAlgebra.graphDatum G := by
  classical
  funext i j
  by_cases hij : i = j
  · simp [standardDatum, KLRAlgebra.graphDatum, hij]
  · have hji : ¬ j = i := fun h => hij h.symm
    by_cases hadj : G.Adj i j
    · simp [standardDatum, KLRAlgebra.graphDatum, KLRAlgebra.graphCartanDatum,
        KLRAlgebra.graphForm, hij, hji, hadj, hadj.symm]
    · simp [standardDatum, KLRAlgebra.graphDatum, KLRAlgebra.graphCartanDatum,
        KLRAlgebra.graphForm, hij, hadj]

end Graph

section Sums

variable (k : Type w) [CommSemiring k] {M : Type*} [AddCommMonoid M] [Module k M]

/-- A sum over the monomials of the polynomial `1` is the term of the monomial `1`. -/
theorem sum_support_one (f : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ (1 : MvPolynomial (Fin 2) k).support, (1 : MvPolynomial (Fin 2) k).coeff m • f m =
      f 0 := by
  have h := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := 0) (r := 1)
    (b := fun m a => a • f m) (by simp)
  rw [MvPolynomial.sum_def] at h
  simpa using h

/-- A sum over the monomials of `u ^ a + v ^ b` has the two terms of `u ^ a` and `v ^ b`. -/
theorem sum_support_pow_add_pow (a b : ℕ) (f : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k).support,
      (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k).coeff m • f m =
      f (Finsupp.single 0 a) + f (Finsupp.single 1 b) := by
  rw [← MvPolynomial.sum_def (b := fun m r => r • f m)]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  have h1 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 0 a)
    (r := 1) (b := fun m a => a • f m) (by simp)
  have h2 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 1 b)
    (r := 1) (b := fun m a => a • f m) (by simp)
  simp only [one_smul] at h1 h2
  rw [← h1, ← h2]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])

end Sums

section Braid

variable (k : Type w) [CommRing k] (C : CartanDatum I) {A : Type*} [Semiring A] [Algebra k A]

/-- Relation (3.16) of Khovanov and Lauda: for orthogonal labels the correction term of the
braid relation, the divided difference of `Q i j` in its first variable, vanishes. -/
theorem divDiff_standardDatum_of_cartan_eq_zero {i j : I} (hij : i ≠ j)
    (h0 : C.cartan i j = 0) (e x y z : A) :
    KLRAlgebra.divDiff (standardDatum k C i j) e x y z = 0 := by
  rw [standardDatum_of_cartan_eq_zero k C hij h0]
  unfold KLRAlgebra.divDiff
  rw [sum_support_one]
  simp

/-- Relation (3.17) of Khovanov and Lauda: for labels that are not orthogonal the correction
term of the braid relation, the divided difference of `Q i j` in its first variable, is the sum
over `a < d_ij` of `a` dots on the first strand and `d_ij - 1 - a` dots on the third. -/
theorem divDiff_standardDatum_of_cartan_ne_zero {i j : I} (hij : i ≠ j)
    (h0 : C.cartan i j ≠ 0) (e x y z : A) :
    KLRAlgebra.divDiff (standardDatum k C i j) e x y z =
      ∑ a ∈ Finset.range (-C.cartan i j).toNat,
        e * x ^ a * z ^ ((-C.cartan i j).toNat - 1 - a) := by
  rw [standardDatum_of_cartan_ne_zero k C hij h0]
  unfold KLRAlgebra.divDiff
  rw [sum_support_pow_add_pow]
  simp

end Braid

section Crossings

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ) (c : X → I → kˣ)
  (C : CartanDatum I)

variable [Fact (IsBubbleCompatible α h (standardDatum k C) c)]

/-- The nil Hecke relation (3.8) of Khovanov and Lauda: in their 2-category the double crossing
of two strands with the same label vanishes. -/
theorem U_cross_comp_cross_self (i : I) (lam : X) :
    U.cross k α h (standardDatum k C) c i i lam ≫ (ρ_ _).hom ≫
      U.cross k α h (standardDatum k C) c i i lam = 0 :=
  KacMoody.Sanity.U_cross_comp_cross_self k α h (standardDatum k C) c i
    (standardDatum_self k C i) lam

/-- Relation (3.14) of Khovanov and Lauda for orthogonal labels: in their 2-category the double
crossing of strands labelled `i ≠ j` with `a i j = 0` is the identity of `E_i E_j 1_λ`. -/
theorem U_cross_comp_cross_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (lam : X) :
    U.cross k α h (standardDatum k C) c i j lam ≫
        (U.cross k α h (standardDatum k C) c j i lam ▷ eqToHom _) ≫
        eqToHom (show ((U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl) ≫ eqToHom _) ≫
                eqToHom _ =
          U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl from Subtype.ext (by
                simp)) =
      𝟙 _ := by
  rw [KacMoody.Sanity.U_cross_comp_cross_of_symm k α h (standardDatum k C) c
      (hQ := standardDatum_swap k C),
    standardDatum_of_cartan_eq_zero k C hij h0, sum_support_one]
  simp [End.one_def]

/-- Relation (3.14) of Khovanov and Lauda for labels that are not orthogonal: in their
2-category the double crossing of strands labelled `i ≠ j` is the sum of `-a i j` dots on the
strand labelled `i` and `-a j i` dots on the strand labelled `j`. -/
theorem U_cross_comp_cross_of_cartan_ne_zero {i j : I} (hij : i ≠ j) (h0 : C.cartan i j ≠ 0)
    (lam : X) :
    U.cross k α h (standardDatum k C) c i j lam ≫
        (U.cross k α h (standardDatum k C) c j i lam ▷ eqToHom _) ≫
        eqToHom (show ((U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl) ≫ eqToHom _) ≫
                eqToHom _ =
          U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl from Subtype.ext (by
                simp)) =
      End.of (U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ◁
          U.dot k α h (standardDatum k C) c i (lam + α j)) ^ (-C.cartan i j).toNat +
        End.of (U.dot k α h (standardDatum k C) c j lam ▷
          U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl) ^ (-C.cartan j
              i).toNat := by
  rw [KacMoody.Sanity.U_cross_comp_cross_of_symm k α h (standardDatum k C) c
      (hQ := standardDatum_swap k C),
    standardDatum_of_cartan_ne_zero k C hij h0, sum_support_pow_add_pow]
  simp

end Crossings

end KacMoody.StandardDatumTest
