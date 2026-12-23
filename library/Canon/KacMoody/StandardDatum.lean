/-
The parameters of the 2-category of Khovanov and Lauda attached to a Cartan datum.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The parameters of Khovanov and Lauda for a Cartan datum

Khovanov and Lauda define their 2-category for a Cartan datum with one fixed choice of the
double-crossing relation: two strands with different labels `i ≠ j` that cross twice are the
identity if `i · j = 0`, and otherwise the sum of `d_ij` dots on the strand labelled `i` and
`d_ji` dots on the strand labelled `j`, where `d_ij = -a_ij`. In the language of the matrix `Q`
of polynomials that parametrises the 2-categories of `Canon/KacMoody/TwoCategory.lean`, this is
the matrix `KacMoody.standardDatum`. It is homogeneous for the degrees of the dots, which is
what the gradings of the 2-categories ask of `Q`.
-/

universe u w

namespace KacMoody

variable {I : Type u}

/-- The matrix `Q` of Khovanov and Lauda for a Cartan datum with Cartan matrix `a`: polynomials
`Q i j` in `u = X 0` (the dot on the strand labelled `i`) and `v = X 1` (the dot on the strand
labelled `j`) with `Q i i = 0` and, for `i ≠ j`, `Q i j = 1` if `a i j = 0` and
`Q i j = u ^ (-a i j) + v ^ (-a j i)` otherwise.

See more: khovanov-lauda-iii p.24
See more: khovanov-lauda-iii p.6
Convention: relation (3.14) for the double crossing of strands labelled `i ≠ j` is recorded by its right side, a polynomial in the dots `u` on the strand `i` and `v` on the strand `j`, with `d_ij = -a i j`; `Q i i = 0` records that the double crossing of equal labels vanishes. -/
noncomputable def standardDatum (k : Type w) [CommSemiring k] (C : QuantumGroup.CartanDatum I) :
    I → I → MvPolynomial (Fin 2) k :=
  open Classical in
  fun i j => if i = j then 0 else if C.cartan i j = 0 then 1 else
    MvPolynomial.X 0 ^ (-C.cartan i j).toNat + MvPolynomial.X 1 ^ (-C.cartan j i).toNat

variable (k : Type w) [CommSemiring k] (C : QuantumGroup.CartanDatum I)

/-- For `i ≠ j` the polynomial `Q i j` of Khovanov and Lauda is homogeneous of degree
`-2 (i · j)` when the dot `u` has degree `i · i` and the dot `v` has degree `j · j`. -/
theorem standardDatum_isWeightedHomogeneous (i j : I) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (standardDatum k C i j)
      (-(2 * C.pairing i j)) := by
  have hi : C.cartan i j ≤ 0 := C.cartan_nonpos i j hij
  have hj : C.cartan j i ≤ 0 := C.cartan_nonpos j i (Ne.symm hij)
  have hs := C.symm i j
  have hu : MvPolynomial.IsWeightedHomogeneous ![(C.d i : ℤ) * 2, (C.d j : ℤ) * 2]
      (MvPolynomial.X 0 ^ (-C.cartan i j).toNat : MvPolynomial (Fin 2) k)
      (-(2 * ((C.d i : ℤ) * C.cartan i j))) := by
    have h1 := (MvPolynomial.isWeightedHomogeneous_X k
      ![(C.d i : ℤ) * 2, (C.d j : ℤ) * 2] (0 : Fin 2)).pow (-C.cartan i j).toNat
    convert h1 using 1
    simp only [Matrix.cons_val_zero, nsmul_eq_mul]
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have hv : MvPolynomial.IsWeightedHomogeneous ![(C.d i : ℤ) * 2, (C.d j : ℤ) * 2]
      (MvPolynomial.X 1 ^ (-C.cartan j i).toNat : MvPolynomial (Fin 2) k)
      (-(2 * ((C.d i : ℤ) * C.cartan i j))) := by
    have h1 := (MvPolynomial.isWeightedHomogeneous_X k
      ![(C.d i : ℤ) * 2, (C.d j : ℤ) * 2] (1 : Fin 2)).pow (-C.cartan j i).toNat
    convert h1 using 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, nsmul_eq_mul]
    rw [Int.toNat_of_nonneg (by omega), hs]
    ring
  simp only [standardDatum, if_neg hij, QuantumGroup.CartanDatum.pairing, C.cartan_diag]
  split_ifs with h0
  · rw [h0, mul_zero, mul_zero, neg_zero]
    exact MvPolynomial.isWeightedHomogeneous_one _ _
  · exact hu.add hv

/-- For `i ≠ j` the coefficient of `u ^ (-a_ij)` in the entry `Q_ij` of the matrix of Khovanov
and Lauda is `1`. -/
theorem coeff_single_standardDatum (C : QuantumGroup.CartanDatum I) (k : Type w) [CommSemiring k]
    {i j : I} (hij : i ≠ j) :
    (standardDatum k C i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat) = 1 := by
  classical
  by_cases h0 : C.cartan i j = 0
  · simp [standardDatum, hij, h0]
  · have hpos : (-C.cartan i j).toNat ≠ 0 := by
      have := C.cartan_nonpos i j hij
      omega
    have hne : Finsupp.single (1 : Fin 2) (-C.cartan j i).toNat ≠
        Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat := fun e => by
      have h1 := DFunLike.congr_fun e (0 : Fin 2)
      simp at h1
      exact hpos h1.symm
    simp [standardDatum, hij, h0, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      hne]

/-- The homogeneity of the matrix `Q` of Khovanov and Lauda, in the form in which the gradings
of the 2-categories ask for it. -/
instance instFactStandardDatum : Fact (∀ i j, i ≠ j →
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (standardDatum k C i j)
      (-(2 * C.pairing i j))) :=
  ⟨standardDatum_isWeightedHomogeneous k C⟩

end KacMoody
