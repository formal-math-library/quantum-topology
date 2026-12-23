/-
Tests for the minus version of grid homology as a module over the variables of chosen `O`s.
-/
import Canon.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.HopfFourVariables
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.SignedVariableHomotopy
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.VariableHomotopy
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `Grid.Diagram.markedMinusHomology`

The module over the chosen variables has the elements of the minus homology; the variable number
`i` acts as the variable of the column `marked i`, lowering the Maslov grading by two and the
Alexander grading of the component of that column by one.  With all columns chosen the module is
the minus homology itself.  For a sign assignment the module does not depend on the sign
assignment, nor on which column of each component is chosen.

Values.  For the diagram of the unknot of grid number two and one chosen column, the module is
free of rank one over the polynomial ring in one variable, so the variable acts injectively.
With both columns chosen the two variables act alike and the module is not free.  For the
diagram of the Hopf link of grid number four over the field with two elements, the variables of
two columns of one component act alike, and those of two columns of different components do not.
-/

namespace Grid

namespace Diagram

namespace MarkedMinusHomologySanity

variable {n l : ℕ} (G : Diagram n)

/-- A polynomial in the chosen variables acts as its image under the homomorphism of polynomial
rings that sends the variable number `i` to the variable of the column `marked i`. -/
theorem smul_eq_rename_smul (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (marked : Fin l → Fin n) (p : MvPolynomial (Fin l) k) (ξ : G.minusHomology k S) :
    (p • (show G.markedMinusHomology k S marked from ξ) : G.markedMinusHomology k S marked) =
      (MvPolynomial.rename marked p • ξ : G.minusHomology k S) :=
  markedMinusHomology_smul G S marked p ξ

/-- The variable number `i` of the chosen ones acts as the variable of the column `marked i`. -/
theorem X_smul_eq_X_smul (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (marked : Fin l → Fin n) (i : Fin l) (ξ : G.minusHomology k S) :
    ((MvPolynomial.X i : MvPolynomial (Fin l) k) •
        (show G.markedMinusHomology k S marked from ξ) : G.markedMinusHomology k S marked) =
      ((MvPolynomial.X (marked i) : MvPolynomial (Fin n) k) • ξ : G.minusHomology k S) :=
  markedMinusHomology_X_smul G S marked i ξ

/-- With every column chosen, in the order of the columns, the module over the chosen variables
is the minus homology module over the polynomial ring with one variable for every `O`. -/
theorem nonempty_linearEquiv_minusHomology (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) :
    Nonempty (G.markedMinusHomology k S id ≃ₗ[MvPolynomial (Fin n) k] G.minusHomology k S) :=
  nonempty_markedMinusHomology_id_linearEquiv G S

/-- The variable number `i` lowers the Maslov grading by two and the Alexander grading of the
component of the column `marked i` by one: it maps the summand of bidegree `(d, s)` of the minus
homology into the summand of bidegree `(d - 2, s - e)`, with `e` the basis vector of that
component. -/
theorem X_smul_mem_minusHomologyPiece (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (marked : Fin l → Fin n) (i : Fin l) (d : ℤ) (s : G.Component → ℚ)
    (ξ : G.markedMinusHomology k S marked) (hξ : ξ ∈ G.minusHomologyPiece k S d s) :
    (MvPolynomial.X i : MvPolynomial (Fin l) k) • ξ ∈
      G.minusHomologyPiece k S (d - 2) (s - Pi.single (G.comp (marked i)) 1) := by
  have h := G.X_smul_mem_minusHomologyPiece k S (marked i) hξ
  rwa [← markedMinusHomology_X_smul G S marked i ξ] at h

/-- The module over the chosen variables does not depend on the sign assignment: for two sign
assignments the modules are isomorphic over the polynomial ring in the chosen variables, by an
isomorphism under which the summands of each bidegree correspond. -/
theorem exists_linearEquiv_of_signAssignment (k : Type*) [CommRing k] (S₁ S₂ : SignAssignment n)
    (marked : Fin l → Fin n) :
    ∃ ε : G.markedMinusHomology k S₁.sign marked ≃ₗ[MvPolynomial (Fin l) k]
        G.markedMinusHomology k S₂.sign marked,
      ∀ (d : ℤ) (s : G.Component → ℚ) (ξ : G.markedMinusHomology k S₁.sign marked),
        ε ξ ∈ G.minusHomologyPiece k S₂.sign d s ↔ ξ ∈ G.minusHomologyPiece k S₁.sign d s := by
  obtain ⟨ε, hε⟩ := G.exists_minusHomology_linearEquiv_of_signAssignment (k := k) S₁ S₂
  exact ⟨restrictScalarsLinearEquiv (MvPolynomial.rename (R := k) marked).toRingHom ε, hε⟩

/-- The choice of a column on each component is harmless.  For a sign assignment, if the columns
`marked i` and `marked' i` lie on the same component of the link for every `i`, the identity of
the minus homology is an isomorphism of the modules over the variables chosen in the two ways. -/
theorem exists_linearEquiv_of_comp_eq (k : Type*) [CommRing k] (S : SignAssignment n)
    (marked marked' : Fin l → Fin n) (h : ∀ i, G.comp (marked i) = G.comp (marked' i)) :
    ∃ ε : G.markedMinusHomology k S.sign marked ≃ₗ[MvPolynomial (Fin l) k]
        G.markedMinusHomology k S.sign marked',
      ∀ ξ : G.minusHomology k S.sign, ε ξ = ξ :=
  G.exists_markedMinusHomology_linearEquiv_of_comp_eq (S.isSignFunction k) marked marked' h

/-- The same over the field with two elements, for any signs. -/
theorem exists_linearEquiv_of_comp_eq_zmod_two (S : EmptyRectB n → ℤˣ)
    (marked marked' : Fin l → Fin n) (h : ∀ i, G.comp (marked i) = G.comp (marked' i)) :
    ∃ ε : G.markedMinusHomology (ZMod 2) S marked ≃ₗ[MvPolynomial (Fin l) (ZMod 2)]
        G.markedMinusHomology (ZMod 2) S marked',
      ∀ ξ : G.minusHomology (ZMod 2) S, ε ξ = ξ :=
  G.exists_markedMinusHomology_linearEquiv_of_comp_eq
    (isSignFunction_of_two_eq_zero (by decide) S) marked marked' h

/-- The unknot.  For the grid diagram of the unknot of grid number two, a sign assignment and a
domain of coefficients, the minus homology over the variable of either column is a free module
of rank one: the polynomial ring in one variable. -/
theorem unknotTwo_linearEquiv (k : Type*) [CommRing k] [IsDomain k] (S : SignAssignment 2)
    (c : Fin 2) :
    Nonempty (unknotTwo.markedMinusHomology k S.sign ![c] ≃ₗ[MvPolynomial (Fin 1) k]
      MvPolynomial (Fin 1) k) :=
  unknotTwo_nonempty_markedMinusHomology_linearEquiv S c

/-- Sign assignments exist, so the value over the integers is not an empty statement: for some
sign assignment the minus homology of the unknot diagram of grid number two over the variable of
the first column is the polynomial ring in one variable over the integers. -/
theorem unknotTwo_linearEquiv_int :
    ∃ S : SignAssignment 2,
      Nonempty (unknotTwo.markedMinusHomology ℤ S.sign ![0] ≃ₗ[MvPolynomial (Fin 1) ℤ]
        MvPolynomial (Fin 1) ℤ) := by
  obtain ⟨S⟩ := nonempty_signAssignment 2
  exact ⟨S, unknotTwo_linearEquiv ℤ S 0⟩

/-- The chosen variable is not set to zero: on the minus homology of the unknot diagram of grid
number two over the variable of one column, over a domain and for a sign assignment, the
variable acts injectively. -/
theorem unknotTwo_X_smul_eq_zero (k : Type*) [CommRing k] [IsDomain k] (S : SignAssignment 2)
    (c : Fin 2) (ξ : unknotTwo.markedMinusHomology k S.sign ![c])
    (h : (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • ξ = 0) : ξ = 0 := by
  obtain ⟨e⟩ := unknotTwo_linearEquiv k S c
  have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) * e ξ = 0 := by
    rw [← smul_eq_mul, ← map_smul, h, map_zero]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (MvPolynomial.X_ne_zero 0)
  · exact e.map_eq_zero_iff.1 h2

/-- With both columns of the unknot diagram of grid number two chosen, the two variables act in
the same way, for a sign assignment over any ring: the two columns lie on one component. -/
theorem unknotTwo_X_smul_eq (k : Type*) [CommRing k] (S : SignAssignment 2)
    (ξ : unknotTwo.markedMinusHomology k S.sign ![0, 1]) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) • ξ =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • ξ := by
  have h0 := markedMinusHomology_X_smul (k := k) unknotTwo S.sign ![0, 1] 0 ξ
  have h1 := markedMinusHomology_X_smul (k := k) unknotTwo S.sign ![0, 1] 1 ξ
  exact h0.trans ((unknotTwo.X_smul_eq_X_smul_of_isSignFunction k (S.isSignFunction k)
    (unknotTwo_comp_eq _ _) ξ).trans h1.symm)

/-- Something that is not free.  With both columns of the unknot diagram of grid number two
chosen, the minus homology is not a free module of rank one over the polynomial ring in the two
variables, for a sign assignment over a non-zero ring: the difference of the variables kills
it. -/
theorem unknotTwo_not_linearEquiv (k : Type*) [CommRing k] [Nontrivial k] (S : SignAssignment 2) :
    ¬ Nonempty (unknotTwo.markedMinusHomology k S.sign ![0, 1] ≃ₗ[MvPolynomial (Fin 2) k]
      MvPolynomial (Fin 2) k) := by
  rintro ⟨e⟩
  have h1 := unknotTwo_X_smul_eq k S (e.symm 1)
  have h2 := congrArg e h1
  rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h2
  exact absurd (MvPolynomial.X_injective h2) (by decide)

/-- A link with two components.  For the grid diagram of the Hopf link of grid number four over
the field with two elements, the columns `0` and `2` lie on one component, and their variables
act in the same way on the minus homology over these two variables. -/
theorem hopfFour_X_smul_eq (S : EmptyRectB 4 → ℤˣ)
    (ξ : hopfFour.markedMinusHomology (ZMod 2) S ![0, 2]) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) • ξ =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) • ξ := by
  have h0 := markedMinusHomology_X_smul (k := ZMod 2) hopfFour S ![0, 2] 0 ξ
  have h1 := markedMinusHomology_X_smul (k := ZMod 2) hopfFour S ![0, 2] 1 ξ
  exact h0.trans ((hopfFour.X_smul_eq_X_smul_of_comp_eq (ZMod 2) S
    hopfFour_comp_zero_eq_comp_two ξ).trans h1.symm)

/-- The variables of different components are different.  For the grid diagram of the Hopf link
of grid number four over the field with two elements, the columns `0` and `1` lie on the two
components, and on the class of the top state their variables act differently. -/
theorem hopfFour_exists_X_smul_ne (S : EmptyRectB 4 → ℤˣ) :
    ∃ ξ : hopfFour.markedMinusHomology (ZMod 2) S ![0, 1],
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) • ξ ≠
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) • ξ :=
  hopfFour_exists_markedMinusHomology_X_smul_ne S

end MarkedMinusHomologySanity

end Diagram

end Grid
