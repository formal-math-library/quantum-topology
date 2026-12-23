/-
The Heegaard Floer complex of a Heegaard diagram with several pairs of basepoints, over the
field with two elements, its Maslov grading and its Alexander filtration.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The link Floer complex

Let `S` be a Riemann surface with its `d`-fold symmetric product `Sym^d(S)`, and let `a`, `b` be
two families of `d` curves on `S` and `w`, `z` two families of `l` basepoints, as in a Heegaard
diagram of a link with `l` components; `J` is a path of almost complex structures on `Sym^d(S)`.
The generators are the points of `T_α ∩ T_β`.  The complex `CF⁻` is the free module on the
generators over the polynomial ring `F₂[U_1, …, U_l]`; its differential counts the holomorphic
disks of Maslov index one, a disk `φ` from `x` to `y` contributing `U_1^{n_{w_1}(φ)} ⋯
U_l^{n_{w_l}(φ)} y` to the differential of `x`.

Every notion is the instance, at the quotient map of the symmetric product, of a notion for a
model `q : S^d → X` of the symmetric product, named by the suffix `model`.

## Main definitions

* `HeegaardFloer.IsMaslovIndex a b φ μ`: the class `φ` of Whitney disks has Maslov index `μ`.
* `HeegaardFloer.minusDifferential a b w J`: the differential `∂⁻`.
* `HeegaardFloer.maslovPiece M e`, `HeegaardFloer.alexanderLevel comp A s`: the part of Maslov
  grading `e` and the level `s` of the Alexander filtration of a free module over
  `F₂[U_1, …, U_l]`, for gradings `M` and `A` of its generators, the variable `U_i` belonging to
  the component `comp i`.
* `HeegaardFloer.IsGrading a b w z J comp M A`: `M` is the Maslov grading and `A` the Alexander
  multi-grading of the generators, the pair `(w_i, z_i)` lying on the component `comp i`.
* `HeegaardFloer.hatLinkHomology a b w z J h e s`: the part of bidegree `(e, s)` of the homology
  of the hat complex, bigraded by the Maslov and Alexander gradings of `h`.
* `HeegaardFloer.vSpacePower m e s`: the part of bidegree `(e, s)` of the tensor product of
  `m i` copies of the two-dimensional bigraded space `V_i`, for every component `i`.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

section Classes

variable (q : (Fin d → S) → X) (a b : Fin d → Set S) {x y : X}

/-- The class `φ` of Whitney disks has Maslov index `μ`: it has a representative of Maslov
index `μ`. -/
def HasClassMaslovIndex (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (μ : ℤ) : Prop :=
  ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (h : IsWhitneyDisk (torus.model q a) (torus.model q b) x y u),
    Quot.mk _ ⟨u, h⟩ = φ ∧ HasMaslovIndex q a b x y u μ

/-- The class `φ` of Whitney disks has multiplicity `n` at the point `p` of the surface: it has
a representative transverse to the divisor of `p` whose intersection number with this divisor
is `n`. -/
def HasClassMultiplicity (p : S) (φ : WhitneyClass (torus.model q a) (torus.model q b) x y)
    (n : ℤ) : Prop :=
  ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (h : IsWhitneyDisk (torus.model q a) (torus.model q b) x y u),
    Quot.mk _ ⟨u, h⟩ = φ ∧ HasMultiplicity q p u n

/-- The number modulo two of the unparametrised holomorphic disks from `x` to `y` in the
classes of Maslov index one that satisfy `P`: the sum, over these classes `φ`, of the number of
points of `M_J(φ) / ℝ` modulo two.  An infinite moduli space counts as zero, and the sum is zero
when infinitely many classes contribute. -/
noncomputable def diskCount [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : X) (P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop) : ZMod 2 :=
  open Classical in
  ∑ᶠ φ : WhitneyClass (torus.model q a) (torus.model q b) x y,
    if HasClassMaslovIndex q a b φ 1 ∧ P φ then
      ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y
        φ).ncard : ZMod 2)
    else 0

end Classes

/-- The integer `μ` is the *Maslov index* `μ(φ)` of the class `φ` of Whitney disks from `x` to
`y` in the symmetric product `Sym^d(S)` of the Riemann surface `S`, for the tori `T_α`, `T_β` of
the families `a`, `b` of curves on `S`: the class has a representative `u` of Maslov index `μ`.

The Maslov index of a Whitney disk `u` is that of its totally real boundary conditions.
Trivialise the tangent bundle of `Sym^d(S)` along `u`.  The tangent spaces of `T_α` along the
boundary arc of non-negative real part, and those of `T_β` along the arc of non-positive real
part, become paths of totally real subspaces of `ℂ^d`; at the corners `±i`, where the tori are
transverse, the path is closed by turning, in every factor, the tangent line of the curve of
`a` into the tangent line of the curve of `b` clockwise.  The Maslov index is the number of
half turns of this loop of subspaces: with `ϑ_α`, `ϑ_β` twice the argument of the determinant
of a real basis along the two arcs, and `Θ_x`, `Θ_y` the sums of the counterclockwise angles in
`(0, π)` from the lines of `a` to the lines of `b` at `x` and `y`, it is given by
`2π μ = Δϑ_α + Δϑ_β + 2 (Θ_y - Θ_x)`.

See more: manolescu-ozsvath-sarkar-combinatorial p.7
See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: a relation between a class and an integer: it holds for the Maslov index of each representative of the class, and the index does not depend on the representative for the transverse curves of the page; the curves may be any subsets of any Riemann surface. -/
def IsMaslovIndex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) (μ : ℤ) : Prop :=
  HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ

section Model

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S)
  (w z : Fin l → S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The differential `∂⁻` of the Heegaard Floer complex `CF⁻` in a model `X` of the symmetric
product of the Riemann surface `S`, with quotient map `q`, for the curves `a`, `b`, the
basepoints `w` and the path `J` of almost complex structures on `X`, over the field with two
elements: the endomorphism of the free module over `F₂[U_1, …, U_l]` on the points of
`T_α ∩ T_β`, linear over the polynomial ring, that sends a generator `x` to the sum, over the
generators `y` and the classes `φ ∈ π₂(x, y)` of Whitney disks of Maslov index one, of
`#(M_J(φ) / ℝ) · U_1^{n_{w_1}(φ)} ⋯ U_l^{n_{w_l}(φ)} · y`.  A class enters the sum only when
one is its only Maslov index and at every `w_i` it has exactly one multiplicity. -/
noncomputable def minusDifferential.model :
    (↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial
      (Fin l) (ZMod 2)] (↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  Finsupp.linearCombination (MvPolynomial (Fin l) (ZMod 2)) fun x =>
    ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
      (∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
        (diskCount q a b J (x : X) (y : X) fun φ =>
          (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i))

/-- The part of Maslov grading `e` of the free module over `F₂[U_1, …, U_l]` on a set `G` of
generators with the grading `M`: the additive subgroup generated by the elements
`U_1^{m_1} ⋯ U_l^{m_l} · x` with `M(x) - 2 (m_1 + ⋯ + m_l) = e`.  So a generator `x` lies in
grading `M(x)` and every variable has grading `-2`.

See more: manolescu-ozsvath-sarkar-combinatorial p.8 ; most-combinatorial-link-floer p.3
Convention: stated for any set of generators with an integer grading; for the Heegaard Floer complex the generators are the points of `T_α ∩ T_β`. -/
noncomputable def maslovPiece {G : Type*} {l : ℕ} (M : G → ℤ) (e : ℤ) :
    AddSubgroup (G →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  AddSubgroup.closure
    {c | ∃ (x : G) (m : Fin l →₀ ℕ), M x - 2 * ∑ i, (m i : ℤ) = e ∧
      c = Finsupp.single x (MvPolynomial.monomial m 1)}

/-- The level `s` of the Alexander filtration of the free module over `F₂[U_1, …, U_l]` on a
set `G` of generators with the multi-grading `A`, when the variable `U_i` belongs to the
component `comp i` of a link and `s` is a family of rational numbers indexed by the components:
the submodule over the polynomial ring generated by the elements `U_1^{m_1} ⋯ U_l^{m_l} · x`
such that, for every component `j`, the number `A_j(x)` minus the sum of the exponents `m_i` of
the variables of `j` is at most `s_j`.  So a generator `x` has filtration level `A(x)` and the
variable `U_i` lowers the level of its component by one.

See more: manolescu-ozsvath-sarkar-combinatorial p.8 ; manolescu-ozsvath-sarkar-combinatorial p.13
Convention: stated for any set of generators with a rational multi-grading indexed by any set of components; for a knot there is one component and every variable lowers the level by one; with one variable on every component, `comp` is the identity. -/
noncomputable def alexanderLevel {G : Type*} {l : ℕ} {ι : Type*} [DecidableEq ι]
    (comp : Fin l → ι) (A : G → ι → ℚ) (s : ι → ℚ) :
    Submodule (MvPolynomial (Fin l) (ZMod 2)) (G →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  Submodule.span (MvPolynomial (Fin l) (ZMod 2))
    {c | ∃ (x : G) (m : Fin l →₀ ℕ),
      (∀ j, A x j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ s j) ∧
      c = Finsupp.single x (MvPolynomial.monomial m 1)}

/-- The differential of the hat complex: the linear map on the vector space over the field with
two elements spanned by the points of `T_α ∩ T_β` that sends a generator `x` to the sum, over
the generators `y` and the classes `φ ∈ π₂(x, y)` of Maslov index one with multiplicity zero at
every basepoint `w_i` and `z_i`, of `#(M_J(φ) / ℝ) · y`.  As for `∂⁻`, a class enters the sum
only when one is its only Maslov index and zero its only multiplicity at every basepoint. -/
noncomputable def hatFloerDifferential :
    (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
      (diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧ ∀ i,
          (∀ n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) ∧
            ∀ n, HasClassMultiplicity q a b (z i) φ n ↔ n = 0)

/-- The chains of bidegree `(e, s)` of a complex spanned over the field with two elements by a
set `G` of generators with a grading `M` and a multi-grading `A`: the span of the generators of
grading `e` and multi-grading `s`. -/
def bigradedPiece {G : Type*} {l : ℕ} (M : G → ℤ) (A : G → Fin l → ℚ) (e : ℤ) (s : Fin l → ℚ) :
    Submodule (ZMod 2) (G →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e ∧ A x = s}

/-- The homology in bidegree `(e, s)` of an endomorphism `δ` of the vector space spanned over
the field with two elements by bigraded generators: the cycles of bidegree `(e, s)` modulo the
boundaries of the chains of bidegree `(e + 1, s)`.  For a differential that lowers the grading by
one and keeps the multi-grading this is the homology of the complex in that bidegree. -/
def bigradedHomology {G : Type*} {l : ℕ} (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (M : G → ℤ) (A : G → Fin l → ℚ) (e : ℤ) (s : Fin l → ℚ) : Type _ :=
  ↥(bigradedPiece M A e s ⊓ LinearMap.ker δ) ⧸
    (((bigradedPiece M A (e + 1) s).map δ).comap (bigradedPiece M A e s ⊓ LinearMap.ker δ).subtype :
      Submodule (ZMod 2) ↥(bigradedPiece M A e s ⊓ LinearMap.ker δ))

noncomputable instance {G : Type*} {l : ℕ} (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (M : G → ℤ) (A : G → Fin l → ℚ) (e : ℤ) (s : Fin l → ℚ) :
    AddCommGroup (bigradedHomology δ M A e s) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance {G : Type*} {l : ℕ} (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (M : G → ℤ) (A : G → Fin l → ℚ) (e : ℤ) (s : Fin l → ℚ) :
    Module (ZMod 2) (bigradedHomology δ M A e s) :=
  Submodule.Quotient.module _

/-- The difference `M(x) - M(y)` of the Maslov gradings of two generators joined by a class of
Whitney disks of Maslov index `μ` with multiplicities `nw` at the basepoints `w_1, …, w_l`: the
integer `μ - 2 ∑ᵢ n_{w_i}`.  A class of Maslov index one contributes the term
`U_1^{n_{w_1}} ⋯ U_l^{n_{w_l}} · y` to the differential of `x`; as every variable has grading
`-2`, this term has Maslov grading `M(x) - 1`. -/
def maslovDifference {l : ℕ} (μ : ℤ) (nw : Fin l → ℤ) : ℤ :=
  μ - 2 * ∑ i, nw i

/-- The difference `A_j(x) - A_j(y)` of the Alexander gradings, for the component `j` of a link,
of two generators joined by a class of Whitney disks with multiplicities `nw i`, `nz i` at the
basepoints `w_i`, `z_i`, when the pair `(w_i, z_i)` lies on the component `comp i`: the sum of
the `n_{z_i} - n_{w_i}` over the pairs `i` on the component `j`. -/
def alexanderDifference {l r : ℕ} (comp : Fin l → Fin r) (nw nz : Fin l → ℤ) (j : Fin r) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i => comp i = j), ((nz i : ℚ) - nw i)

/-- The Alexander multi-grading symmetric to `s`, when `k_j` pairs of basepoints lie on the
component `j` of a link: the multi-grading `-s - (k_1 - 1, …, k_r - 1)`.  With one pair on every
component it is `-s`. -/
def alexanderReflection {l r : ℕ} (comp : Fin l → Fin r) (s : Fin r → ℚ) : Fin r → ℚ :=
  fun j => -s j - (((Finset.univ.filter fun i => comp i = j).card : ℚ) - 1)

/-- The functions `M` and `A` are the Maslov grading and the Alexander multi-grading of the
generators of the Heegaard Floer complex in a model `X` of the symmetric product, with quotient
map `q`, for the curves `a`, `b`, the basepoints `w`, `z` and the path `J`, when the pair
`(w_i, z_i)` lies on the component `comp i` of a link with `r` components: the differences of
the gradings of two generators are given by the Maslov index and the multiplicities of the
classes of Whitney disks between them; the homology of `CF⁻` has its top class in Maslov grading
`0`; and the hat homology has the same total dimension in the Alexander multi-gradings `s` and
`-s - (k_1 - 1, …, k_r - 1)`, where `k_j` pairs of basepoints lie on the component `j`. -/
def IsGrading.model {r : ℕ} (comp : Fin l → Fin r) (M : ↥(torus.model q a ∩ torus.model q b) → ℤ)
    (A : ↥(torus.model q a ∩ torus.model q b) → Fin r → ℚ) : Prop :=
  (∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (μ : ℤ)
      (nw : Fin l → ℤ),
      HasClassMaslovIndex q a b φ μ → (∀ i, HasClassMultiplicity q a b (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw) ∧
    (∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (j : Fin r)
      (nw nz : Fin l → ℤ),
      (∀ i, comp i = j → HasClassMultiplicity q a b (w i) φ (nw i)) →
      (∀ i, comp i = j → HasClassMultiplicity q a b (z i) φ (nz i)) →
      A x j - A y j = alexanderDifference comp nw nz j) ∧
    (∃ c ∈ maslovPiece M 0, minusDifferential.model q a b w J c = 0 ∧
      c ∉ LinearMap.range (minusDifferential.model q a b w J)) ∧
    (∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, minusDifferential.model q a b w J c = 0 →
      c ∈ LinearMap.range (minusDifferential.model q a b w J)) ∧
    ∀ s : Fin r → ℚ,
      ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
          (bigradedHomology (hatFloerDifferential q a b w z J) M A e s) =
        ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
          (bigradedHomology (hatFloerDifferential q a b w z J) M A e
            (alexanderReflection comp s))

/-- The part of bidegree `(e, s)` of the homology of the hat complex in a model `X` of the
symmetric product, with quotient map `q`, bigraded by the gradings `M` and `A` of the generators:
the cycles of that bidegree modulo the boundaries of the chains of bidegree `(e + 1, s)`. -/
noncomputable def hatLinkHomology.model {r : ℕ}
    (M : ↥(torus.model q a ∩ torus.model q b) → ℤ)
    (A : ↥(torus.model q a ∩ torus.model q b) → Fin r → ℚ) (e : ℤ) (s : Fin r → ℚ) :
    ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2) (bigradedHomology (hatFloerDifferential q a b w z J) M A e s)

end Model

section SymmetricProduct

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b : Fin d → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The differential `∂⁻` of the Heegaard Floer complex `CF⁻` of the curves `a`, `b` and the
basepoints `w` on the Riemann surface `S`, for the path `J` of almost complex structures on the
symmetric product `Sym^d(S)`, over the field with two elements.

The complex is the free module over the polynomial ring `F₂[U_1, …, U_l]` on the points of
`T_α ∩ T_β`.  The differential is linear over the polynomial ring and sends a generator `x` to
the sum, over the generators `y` and the classes `φ ∈ π₂(x, y)` of Whitney disks of Maslov
index one, of `#(M_J(φ) / ℝ) · U_1^{n_{w_1}(φ)} ⋯ U_l^{n_{w_l}(φ)} · y`, where `#` is the number
of points modulo two of the unparametrised moduli space of `J`-holomorphic disks in the class
`φ` and `n_{w_i}(φ)` is the multiplicity of `φ` at `w_i`: its algebraic intersection number
with the divisor of the unordered tuples that contain `w_i`.

The Maslov index and the multiplicities of a class are those of its representatives, and a class
enters the sum only when they do not depend on the representative: one is its only Maslov index,
and at every `w_i` it has exactly one multiplicity.  So a class contributes to one monomial at
most.  A class with a negative multiplicity at some `w_i` gives no monomial; it has no
holomorphic disk when `J` is the complex structure near the divisors of the `w_i`.  The
basepoints `z_i` of the diagram do not enter the differential: they give the Alexander filtration
of the complex.  The moduli spaces are empty unless `J` is a smooth path of almost complex
structures.

See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; manolescu-ozsvath-sarkar-combinatorial p.8
See more: ozsvath-szabo-holomorphic-disks p.12
Convention: `z_i` do not enter ((4) and after (8)); a class gives no term if its index or a multiplicity depends on the representative or a multiplicity is negative (none has disks for the source's `J`); infinite moduli spaces and sums are zero (excluded by admissibility, generic paths). -/
noncomputable def minusDifferential :
    (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  minusDifferential.model SymmetricProductSpace.mk a b w J

/-- The functions `M` and `A` are the *Maslov grading* and the *Alexander multi-grading* of the
generators of the Heegaard Floer complex of the curves `a`, `b` with the basepoints `w`, `z` on
the Riemann surface `S`, for the path `J` of almost complex structures on the symmetric product
`Sym^d(S)`, when the pair of basepoints `(w_i, z_i)` lies on the component `comp i` of a link
with `r` components.

* For every class `φ` of Whitney disks from a generator `x` to a generator `y`, with Maslov
  index `μ(φ)` and multiplicities `n_{w_i}(φ)`, `n_{z_i}(φ)` at the basepoints,
  `M(x) - M(y) = μ(φ) - 2 ∑ᵢ n_{w_i}(φ)`, and for every component `j` the difference
  `A_j(x) - A_j(y)` is the sum of the `n_{z_i}(φ) - n_{w_i}(φ)` over the pairs `i` on `j`.
* The Maslov grading is normalised so that the homology of `CF⁻`, with every variable in
  grading `-2`, has its top class in grading `0`: some cycle of grading `0` is not a boundary,
  and every cycle of positive grading is a boundary.  For a diagram of the three-sphere this
  homology is `F₂[U]`, and its constants are then in grading `0`.
* The Alexander multi-grading is normalised by symmetry: for every `s`, the hat homology in
  Alexander multi-grading `s` and in the multi-grading `-s - (k_1 - 1, …, k_r - 1)` have the
  same total dimension, where `k_j` is the number of pairs of basepoints on the component `j`.
  Here an infinite dimension, and a total over infinitely many Maslov gradings, count as zero.

See more: manolescu-ozsvath-sarkar-combinatorial p.13 ; manolescu-ozsvath-sarkar-combinatorial p.8
See more: most-combinatorial-link-floer p.3 ; ozsvath-szabo-holomorphic-disks p.12
Convention: constants for links too: `A` by symmetry of hat homology (for knots (6)), `M` by the top class of `CF⁻` homology in 0 (for S³ (8)); `A` rational, as a link's normalised grading may be half-integral (MOST p.3; p.13: integers up to a constant); infinite counts count as zero (excluded by admissibility) -/
def IsGrading {r : ℕ} (comp : Fin l → Fin r) (M : ↥(torus a ∩ torus b) → ℤ)
    (A : ↥(torus a ∩ torus b) → Fin r → ℚ) : Prop :=
  IsGrading.model SymmetricProductSpace.mk a b w z J comp M A

/-- The part `H_e(C(Σ, α, β, w, z), s)` of Maslov grading `e` and Alexander multi-grading `s`
of the homology of the hat complex `C` of the curves `a`, `b` and the basepoints `w`, `z` on the
Riemann surface `S`, for the path `J` of almost complex structures on the symmetric product
`Sym^d(S)` and for the Maslov grading `M` and the Alexander multi-grading `A` of the generators,
the pair `(w_i, z_i)` lying on the component `comp i` of a link with `r` components.

The complex `C` is spanned over the field with two elements by the points of `T_α ∩ T_β`; its
differential sends a generator `x` to the sum, over the generators `y` and the classes
`φ ∈ π₂(x, y)` of Maslov index one with `n_{w_i}(φ) = n_{z_i}(φ) = 0` for every `i`, of
`#(M_J(φ) / ℝ) · y`, where `#` is the number of points modulo two.  It lowers the Maslov grading
by one and keeps the Alexander multi-grading, so its homology is bigraded: the summand is the
space of the cycles of bidegree `(e, s)` modulo the boundaries of the chains of bidegree
`(e + 1, s)`.

See more: manolescu-ozsvath-sarkar-combinatorial p.13 ; manolescu-ozsvath-sarkar-combinatorial p.9
Convention: `M`, `A` are any gradings that `IsGrading` allows; for an admissible pointed diagram of a link and generic `J` this is the source's group; a class with two indices or multiplicities is not counted (none exists there), infinite counts are zero. -/
noncomputable def hatLinkHomology {r : ℕ} {comp : Fin l → Fin r} {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin r → ℚ} (_h : IsGrading a b w z J comp M A) (e : ℤ)
    (s : Fin r → ℚ) : ModuleCat (ZMod 2) :=
  hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e s

end SymmetricProduct

/-- The part of bidegree `(e, s)` of the bigraded vector space `⊗ᵢ V_i^{⊗ m_i}` over the field
with two elements, where `i` runs over the components of a link and `V_i` is two-dimensional,
spanned by one vector of Maslov grading `0` and Alexander multi-grading `0` and one of Maslov
grading `-1` and Alexander multi-grading minus the `i`-th basis vector.

A product of basis vectors is given by the set `T` of the factors in which the vector of Maslov
grading `-1` is taken, a factor being a pair of a component `i` and a number below `m_i`; its
gradings are the sums of those of its factors, `-|T|` and minus the sum of the basis vectors of
the components of the factors in `T`.  The space has these products as a basis.

See more: manolescu-ozsvath-sarkar-combinatorial p.14 ; manolescu-ozsvath-sarkar-combinatorial p.5
See more: most-combinatorial-link-floer p.11 -/
noncomputable def vSpacePower {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (e : ℤ) (s : ι → ℚ) :
    ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2)
    ({T : Finset (Σ i, Fin (m i)) // -(T.card : ℤ) = e ∧ -(∑ x ∈ T, Pi.single x.1 1) = s} →₀
      ZMod 2)

end HeegaardFloer
