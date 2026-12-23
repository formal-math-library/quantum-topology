/-
Functionals on fields: distributions on the powers of the manifold, their products and their
contractions with smooth kernels.
-/
import Canon.FieldTheory.BV.Fields
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Functionals on fields

A functional of polynomial degree `k` on the fields of a bundle `E` over `M` is a distribution on
`M^k` with values in the dual of `E^{⊠ k}`: a linear form on smooth sections.  It is evaluated on
a smooth section whose support meets the support of the distribution in a compact set; on other
arrays its value is zero.  So the functionals on the fields over an open `U` are those with
compact support in `U^k`, and extension to a larger open is the inclusion.

A functional given by Taylor coefficients is a sequence, one functional for each `k`; a series in
`ħ` is a sequence of these.

## Main definitions

* `BVTheory.distSupport`, `BVTheory.IsDistribution`: distributions on `M^k`.
* `BVTheory.reindex`, `BVTheory.IsSymmetric`: Koszul signs of permutations.
* `BVTheory.shuffleProduct`, `BVTheory.jetMul`: the product of functionals.
* `BVTheory.contract`, `BVTheory.bvLaplacian`, `BVTheory.crossContract`: the second order
  operator of a smooth kernel and the bracket by which it fails to be a derivation.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- A function on the arrays on `M^k`; the functionals on fields are the distributions among
them (`BVTheory.IsDistribution`). The distributions correspond to the continuous linear forms on the
smooth sections with compact support: `BVTheory.exists_equiv_testSection_dual`.

See more: standard notion (the real functions on a set of sections, the space in which distributions lie)
Convention: linearity, continuity and support are conditions on an element, asked by `BVTheory.IsDistribution`. -/
abbrev Functional (E : FieldBundle n M) (k : ℕ) : Type u :=
  Kernel E k → ℝ

/-- The product over `k` of the spaces of functions on `k`-point arrays: an ambient space, whose
elements are arbitrary sequences.  The formal functionals on fields are those sequences whose
terms are symmetric distributions.  The sequences that are classical observables of degree `d` on an
open set `U` correspond to the sequences of continuous linear forms on the smooth sections of
`E^{⊠ k}` over `U^k` that are graded symmetric and of degree `d`
(`BVTheory.exists_equiv_isClassicalObservable`).

See more: standard notion (the product of a sequence of vector spaces, here of the ambient spaces of functions on `k`-point arrays)
Convention: a plain ambient family with no condition on its terms; where an element of the completed symmetric algebra is meant, `BVTheory.IsDistribution` and `BVTheory.IsSymmetric` are asked of each term. -/
abbrev Jet (E : FieldBundle n M) : Type u :=
  (k : ℕ) → Functional E k

/-- A series in `ħ` with coefficients in Taylor sequences. -/
abbrev Series (E : FieldBundle n M) : Type u :=
  ℕ → Jet E

/-- The **support** of a functional: the points of `M^k` each neighbourhood of which contains the
support of a test kernel with nonzero value. For functionals of real functions on Euclidean space it
is Mathlib's `Distribution.dsupport` of the corresponding distribution
(`BVTheory.FunctionalTests.exists_bijective_distribution`). It is closed
(`BVTheory.isClosed_distSupport`), and a distribution vanishes on the test kernels supported away
from it (`BVTheory.IsTestFunctional.apply_of_disjoint`). It is the complement of the largest open
set on which a distribution vanishes (`BVTheory.IsDistribution.disjoint_distSupport_iff`).

See more: standard notion (support of a distribution) -/
def distSupport {k : ℕ} (F : Functional E k) : Set (Fin k → M) :=
  {x | ∀ W : Set (Fin k → M), IsOpen W → x ∈ W →
    ∃ s : Kernel E k, IsTestKernel s ∧ tsupport s ⊆ W ∧ F s ≠ 0}

/-- The smooth arrays whose support meets the support of `F` in a compact set. -/
def IsAdmissible {k : ℕ} (F : Functional E k) (s : Kernel E k) : Prop :=
  IsSmoothKernel s ∧ IsCompact (tsupport s ∩ distSupport F)

/-- `F` is a **functional of polynomial degree `k` on the fields**: a continuous linear form on
sections of `E^{⊠ k}`, that is a distribution on `M^k`.  Restriction to the smooth sections of
`E^{⊠ k}` over `M^k` with compact support is a bijection from these functionals onto the continuous
linear forms, over every manifold and for every bundle (`BVTheory.exists_equiv_testSection_dual`).
The functional is linear on the smooth arrays whose support meets its own in a compact set, zero on
the other arrays, local, dependent on the projection to `E^{⊠ k}` alone, and it takes smooth
families with locally uniform such supports to smooth functions of the parameter.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, Appendix B; Kriegl and Michor, The convenient setting of global analysis, 2.11)
Convention: continuity is asked as smoothness on smooth families, which for a linear form on test sections is the same; a functional is extended by zero to the arrays outside its domain, those not smooth or with support meeting its own in a set that is not compact. -/
structure IsDistribution {k : ℕ} (F : Functional E k) : Prop where
  /-- It is additive. -/
  map_add : ∀ s t, IsAdmissible F s → IsAdmissible F t → F (s + t) = F s + F t
  /-- It commutes with scalars. -/
  map_smul : ∀ (c : ℝ) s, IsAdmissible F s → F (c • s) = c * F s
  /-- Outside its domain its value is zero. -/
  apply_of_not_isAdmissible : ∀ s, ¬IsAdmissible F s → F s = 0
  /-- It is local. -/
  apply_of_disjoint : ∀ s, IsAdmissible F s → Disjoint (tsupport s) (distSupport F) → F s = 0
  /-- It sees only the projection to the sections of `E^{⊠ k}`. -/
  apply_projectKernel : ∀ s, IsAdmissible F s → F (E.projectKernel s) = F s
  /-- It is continuous, in the form that smooth families give smooth functions. -/
  contDiff_family : ∀ (m : ℕ) (σ : EuclideanSpace ℝ (Fin m) → Kernel E k),
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2) →
      (∀ t₀, ∃ V ∈ 𝓝 t₀, ∃ C, IsCompact C ∧ ∀ t ∈ V, tsupport (σ t) ∩ distSupport F ⊆ C) →
        ContDiff ℝ ∞ fun t => F (σ t)

/-- The support lies in the `k`-th power of a compact subset of `U`: then `F` is a functional on the
fields over `U`. These functionals are exactly the continuous linear forms on the smooth sections of
`E^{⊠ k}` over `U^k`: `BVTheory.exists_equiv_openSection_dual`. Equivalently the support itself is
compact and consists of arrays of points of `U`: `BVTheory.hasCompactSupportIn_iff`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 3.5: compactly supported distributional sections are the dual of the smooth ones) -/
def HasCompactSupportIn {k : ℕ} (F : Functional E k) (U : Set M) : Prop :=
  ∃ C ⊆ U, IsCompact C ∧ distSupport F ⊆ Set.univ.pi fun _ => C

/-- The support is **proper**: each of its `k` projections to `M` is a proper map
(`BVTheory.hasProperSupport_iff_isProperMap`).  Parametrices, quantisations and their observables
are the same if, for two and more fields, the projections to `M^(k-1)` that forget one of the points
are taken instead: theorems `BVTheory.hasProperSupport_two_iff`,
`BVTheory.isQuantisationWith_forget_iff` and `BVTheory.isObservableFlowWith_iff`.  Local functionals
have proper support (`BVTheory.hasProperSupport_of_isLocalFunctional`).  A functional of three or
more fields with proper support accepts every propagator in the place of two of them
(`BVTheory.isAdmissible_insertKernel`).

Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Rabinovich, Factorization algebras for bulk-boundary systems, arXiv:2111.01757,
Definition 4.4.1).
Convention: proper over each single point; for three and more points it is weaker to ask for compactness over compact sets of values of all the points but one, which does not always allow propagators, but gives the same quantisations. -/
def HasProperSupport {k : ℕ} (F : Functional E k) : Prop :=
  ∀ (j : Fin k) (C : Set M), IsCompact C → IsCompact (distSupport F ∩ {x | x j ∈ C})

/-- The Koszul sign of the permutation that puts the `j`-th letter of a word at place `π j`,
where `α` is the word that results. -/
def koszulSign {k : ℕ} (π : Equiv.Perm (Fin k)) (α : Fin k → Fin E.size) : ℝ :=
  ∏ i : Fin k, ∏ j : Fin k,
    if i < j ∧ π j < π i then (-1 : ℝ) ^ (E.degree (α (π i)) * E.degree (α (π j))) else 1

/-- The permutation of the factors of an array: the `j`-th factor goes to place `π j`, with the
Koszul sign. The exchange of two blocks of factors has the sign of the product of their degrees
(`BVTheory.reindex_flipPerm_apply`). This is an action of the symmetric group
(`BVTheory.reindex_one`, `BVTheory.reindex_reindex`).

See more: standard notion (symmetric monoidal structure of graded vector spaces) -/
def reindex {k : ℕ} (π : Equiv.Perm (Fin k)) (s : Kernel E k) : Kernel E k :=
  fun x α => koszulSign π α * s (x ∘ π) (α ∘ π)

/-- A functional is **graded symmetric**. For a distribution this says that the exchange of two
neighbouring homogeneous fields changes its value on products of fields by the sign of the product
of their degrees (`BVTheory.isSymmetric_iff_exchange`). For a functional with compact support in an
open set it is the symmetry of the continuous linear form that it defines on smooth sections
(`BVTheory.isSymmetric_iff_isSymmetricForm`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (completed symmetric algebra) -/
def IsSymmetric {k : ℕ} (F : Functional E k) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (s : Kernel E k), IsTestKernel s → F (reindex π s) = F s

/-- A functional has cohomological degree `d`: it vanishes on the arrays without components in
total degree `-d`. For a functional with compact support in an open set it is the degree of the
continuous linear form that it defines on smooth sections
(`BVTheory.isOfDegree_iff_isFormOfDegree`). The degrees grade the functionals with compact support:
each is in exactly one way a finite sum of functionals of one degree
(`BVTheory.existsUnique_sum_isOfDegree`).

See more: standard notion (degree in the graded dual) -/
def IsOfDegree {k : ℕ} (F : Functional E k) (d : ℤ) : Prop :=
  ∀ s : Kernel E k, IsTestKernel s → (∀ x α, E.wordDegree α + d = 0 → s x α = 0) → F s = 0

/-- Multiplication of each component by the parity of its total degree. -/
def parity {k : ℕ} (s : Kernel E k) : Kernel E k :=
  fun x α => (-1 : ℝ) ^ E.wordDegree α * s x α

/-- An array on `M^k` as one on `M^l`, for `k = l`. -/
def castKernel {k l : ℕ} (h : k = l) (s : Kernel E k) : Kernel E l :=
  fun x α => s (x ∘ Fin.cast h) (α ∘ Fin.cast h)

/-- A functional of degree `k` as one of degree `l`, for `k = l`. -/
def castFunctional {k l : ℕ} (h : k = l) (F : Functional E k) : Functional E l :=
  fun s => F (castKernel h.symm s)

/-- The tensor product of functionals, with the Koszul sign of passing the second functional
past the arguments of the first. -/
def tensor {k l : ℕ} (F : Functional E k) (G : Functional E l) : Functional E (k + l) :=
  fun s => F fun x α => G fun y β =>
    (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) * s (Fin.append x y) (Fin.append α β)

open scoped Classical in
/-- The permutations under which the first `k` and the last `l` places keep their order. -/
def shuffles (k l : ℕ) : Finset (Equiv.Perm (Fin (k + l))) :=
  Finset.univ.filter fun π =>
    StrictMono (π.symm ∘ Fin.castAdd l) ∧ StrictMono (π.symm ∘ Fin.natAdd k)

/-- The product of two functionals on the fields: the sum over shuffles of their tensor product. At
the fields without components of odd degree the value of the product of two distributions with
compact support is the product of their values (`BVTheory.shuffleProduct_pow`). For symmetric
distributions with compact support it is the product of the symmetric algebra, the sum of the tensor
product over all permutations divided by `k! l!` (`BVTheory.shuffleProduct_eq_sum_perm`). For
distributions with compact support it is graded commutative (`BVTheory.shuffleProduct_comm`) and, if
they are symmetric, associative (`BVTheory.shuffleProduct_assoc`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (product of the symmetric algebra, in Taylor coefficients) -/
def shuffleProduct {k l : ℕ} (F : Functional E k) (G : Functional E l) :
    Functional E (k + l) :=
  fun s => ∑ π ∈ shuffles k l, tensor F G (reindex π s)

/-- The product of Taylor sequences. For fields of all degrees it is the product of formal functions
on the graded space of the smooth fields (`BVTheory.fieldFunction_jetMul`). For distributions with
compact support it is the product of functions: at the multiples `t φ` of a field without components
of odd degree the Taylor series are multiplied (`BVTheory.jetMul_pow`). Each factor is
differentiated by the Leibniz rule (`BVTheory.opDerivation_jetMul`); for distributions with compact
support the product of two terms is graded commutative and, if they are symmetric, associative
(`BVTheory.shuffleProduct_comm`, `BVTheory.shuffleProduct_assoc`).

See more: standard notion (product of formal power series on a graded vector space) -/
def jetMul (A B : Jet E) : Jet E :=
  fun m => ∑ p : antidiagonal m,
    castFunctional (Finset.mem_antidiagonal.mp p.2) (shuffleProduct (A p.1.1) (B p.1.2))

/-- The product of series in `ħ`. -/
def seriesMul (A B : Series E) : Series E :=
  fun i => ∑ q ∈ antidiagonal i, jetMul (A q.1) (B q.2)

/-- The multiplication of a series of functionals by a formal series in `ħ`. -/
def seriesSMul (c : PowerSeries ℝ) (A : Series E) : Series E :=
  fun i => ∑ q ∈ antidiagonal i, PowerSeries.coeff q.1 c • A q.2

/-- An array with a two point kernel in the two places in front. -/
def insertKernel (K : Kernel E 2) {m : ℕ} (w : Kernel E m) : Kernel E (2 + m) :=
  fun x α => K (x ∘ Fin.castAdd m) (α ∘ Fin.castAdd m) * w (x ∘ Fin.natAdd 2) (α ∘ Fin.natAdd 2)

/-- The contraction `∂_P` with a smooth kernel `P` of even degree, half the sum of second
derivatives weighted by `P` (`BVTheory.contract_pow`). It is a differential operator of order two:
on a product it acts on each factor, and the other terms are the cross contractions
(`BVTheory.contract_jetMul`).

Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Costello, Renormalisation and the Batalin-Vilkovisky formalism, arXiv:0706.1533,
§6.4) -/
def contract (P : Kernel E 2) {m : ℕ} (F : Functional E (2 + m)) : Functional E m :=
  fun w => (1 / 2 : ℝ) * F (insertKernel P w)

/-- The BV Laplacian `-∂_K` of a smooth kernel `K` of odd degree. For `K` of degree one the bracket
of the kernel is what the Laplacian of a product leaves over
(`FurtherTheory.BV.regularisedBracket_eq_bvLaplacian`), and its square is zero
(`FurtherTheory.bvLaplacian_bvLaplacian`). In dimension zero it gives the antibracket
(`Checks.bracketId_eq_bvLaplacian`).

Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Costello, Renormalisation and the Batalin-Vilkovisky formalism, arXiv:0706.1533,
§10.1 and §6.4; Elliott, Williams and Yoo, Asymptotic freedom in the BV formalism, arXiv:1702.05973)
Convention: on `w` of total degree `j` the value is `-(-1)^j / 2 * F (K ⊗ w)`: minus the graded transpose `∂_K` of putting the odd `K` in front, whose sign `(-1)^j = -(-1)^|F|` is that of `BVTheory.opDerivation`. -/
def bvLaplacian (K : Kernel E 2) {m : ℕ} (F : Functional E (2 + m)) : Functional E m :=
  fun w => -contract K F (parity w)

open scoped Classical in
/-- The terms of `∂_K (F G)` in which one derivative falls on each factor, for `K` of even
degree; for `K` of odd degree the argument is to be twisted by `BVTheory.parity`. They are what the
contraction of a product has beside its action on each factor (`BVTheory.contract_jetMul`). The
contraction of a product of observables is a derivation up to these terms:
`BVTheory.observableContract_observableMul`.

Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Rabinovich, Factorization algebras for bulk-boundary systems, arXiv:2111.01757,
4.4.28). -/
def crossContract (K : Kernel E 2) {k l : ℕ} (F : Functional E (1 + k))
    (G : Functional E (1 + l)) : Functional E (k + l) :=
  fun w => (1 / 2 : ℝ) * ∑ π ∈ (shuffles (1 + k) (1 + l)).filter fun π : Equiv.Perm (Fin (1 + k + (1 + l))) =>
      ¬((π ⟨0, by omega⟩ : ℕ) < 1 + k ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + k),
    tensor F G (reindex π (castKernel (by omega) (insertKernel K w)))

/-- The cross terms of two Taylor sequences. -/
def jetCross (K : Kernel E 2) (A B : Jet E) : Jet E :=
  fun m => ∑ p : antidiagonal m, castFunctional (Finset.mem_antidiagonal.mp p.2)
    (crossContract K (A (1 + p.1.1)) (B (1 + p.1.2)))

/-- The cross terms of two series in `ħ`. -/
def seriesCross (K : Kernel E 2) (A B : Series E) : Series E :=
  fun i => ∑ q ∈ antidiagonal i, jetCross K (A q.1) (B q.2)

/-- An operator applied in the `i`-th argument of an array, with the Koszul sign of an operator
of degree `d` passing the earlier factors. -/
def applyAt (d : ℤ) (A : FieldOp E) {k : ℕ} (i : Fin k) (s : Kernel E k) : Kernel E k :=
  fun x α => (-1 : ℝ) ^ (d * ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j)) *
    A (fun y c => s (Function.update x i y) (Function.update α i c)) (x i) (α i)

/-- The derivation of functionals induced by an operator `A` of odd degree on the fields. On a
functional of degree `f` and for an operator of degree one it is `-(-1)^f` times the sum of the
applications of `A` to each argument (`BVTheory.opDerivation_apply_eq`). For an operator of degree
one it obeys the Leibniz rule (`BVTheory.opDerivation_jetMul`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (differential of the graded dual, (A F)(e) = -(-1)^|F| F(A e)) -/
def opDerivation (A : FieldOp E) {k : ℕ} (F : Functional E k) : Functional E k :=
  fun w => ∑ i, F (applyAt 1 A i (parity w))

end BVTheory
