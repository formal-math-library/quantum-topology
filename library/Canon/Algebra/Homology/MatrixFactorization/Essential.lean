import Canon.Algebra.Homology.MatrixFactorization.Category

universe v u

open CategoryTheory

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

/-- A factorization `M` is contractible when the identity of `M` is null-homotopic, i.e. `M` is
a zero object up to homotopy, in the homotopy category of MF^all_w (condition (4) of
Proposition 7; over `R = ℚ⟦x₁, …, x_k⟧` equivalent to `H(M) = 0` and to `M` being a direct sum
of copies of `R --1--> R --w--> R` and `R --w--> R --1--> R`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 24, prose).
Catalogue: qt-def-contractible-matrix-factorization. -/
def IsContractible (M : MatrixFactorization.{v} R w) : Prop :=
  homotopic (𝟙 M) 0

/-- A factorization `E` has no contractible summands when every contractible direct summand of
`E` in MF^all_w is the zero factorization: whenever `E ≅ A ⊕ B` with `A` contractible, `A⁰` and
`A¹` are zero.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 25, prose).
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
def HasNoContractibleSummand (E : MatrixFactorization.{v} R w) : Prop :=
  ∀ A B : MatrixFactorization.{v} R w, Nonempty (E ≅ directSum A B) → IsContractible A →
    Subsingleton A.obj.X₀ ∧ Subsingleton A.obj.X₁

/-- An essential decomposition `M ≅ M_es ⊕ M_c` of a factorization `M`: an isomorphism in
MF^all_w onto the direct sum of a factorization `M_es` without contractible summands (the
essential summand) and a contractible factorization `M_c`. By Corollary 3 the summands are
unique up to isomorphism when `R = ℚ⟦x₁, …, x_k⟧`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 25, prose).
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
structure EssentialDecomposition (M : MatrixFactorization.{v} R w) where
  /-- The essential summand `M_es`. -/
  essentialSummand : MatrixFactorization.{v} R w
  /-- The contractible summand `M_c`. -/
  contractibleSummand : MatrixFactorization.{v} R w
  /-- The decomposition `M ≅ M_es ⊕ M_c` in MF^all_w. -/
  iso : M ≅ directSum essentialSummand contractibleSummand
  /-- `M_es` has no contractible summands. -/
  hasNoContractibleSummand : HasNoContractibleSummand essentialSummand
  /-- `M_c` is contractible. -/
  isContractible : IsContractible contractibleSummand

end MatrixFactorization
