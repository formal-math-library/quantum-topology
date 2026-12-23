import Canon.AlgebraicGeometry.Variety.BaseChange
import Canon.AlgebraicGeometry.Divisor.LinearSystem
import Canon.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe u
open CategoryTheory MvPolynomial Module
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X] {n : ℕ}

/-- The rational map `X ⇢ ℙⁿ`, `P ↦ (f₀(P) : … : fₙ(P))`, of a basis `f₀, …, fₙ` of `L(D₀)`,
read as the point `(f₀ : … : fₙ)` of `ℙⁿ(k(X))`. Replacing `D₀` by `D₀ + div f` replaces `fᵢ` by
`fᵢ / f`, and a change of basis acts by a projective linear transformation.
Original citation: Milne, Abelian Varieties, §6.
See more: Looijenga, Riemann Surfaces, Example 5.9; Poonen, Lectures on rational points on curves,
(2.4.10) in §2.4.4 and Definition 1.5.8; Debarre, Introduction to Mori theory, 2.4.
Catalogue: nt-con-rational-map-associated-to-a-linear-system. -/
noncomputable def linearSystemMap (f : Fin (n + 1) → X.functionField) (hf : f ≠ 0) :
    ℙ X.functionField (Fin (n + 1) → X.functionField) :=
  Projectivization.mk _ f hf

/-- A rational map `φ : X ⇢ ℙⁿ` is defined at `P` if it has a representative `(g₀ : … : gₙ)` with
no `gᵢ` having a pole at `P` (`gᵢ ∈ 𝒪_{X,P}`) and some `gᵢ` nonzero at `P` (a unit of `𝒪_{X,P}`).
Original citation: Milne, Abelian Varieties, §6.
See more: Poonen, Lectures on rational points on curves, §2.4.4, (2.4.10) and Definition 1.5.8;
Ranganathan, Eight Weeks of Algebraic Geometry, Definition 8.2; Stacks Project, Tag 01RR.
Catalogue: nt-con-rational-map-associated-to-a-linear-system. -/
def IsDefinedAt (φ : ℙ X.functionField (Fin (n + 1) → X.functionField)) (P : X) : Prop :=
  ∃ g : Fin (n + 1) → X.presheaf.stalk P, (∃ i, IsUnit (g i)) ∧
    ∃ hg : (fun i ↦ algebraMap _ X.functionField (g i)) ≠ 0, Projectivization.mk _ _ hg = φ
end AlgebraicGeometry.Scheme

namespace Projectivization

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The hyperplane `{x | H(x) = 0}` of `ℙ(V)` of a point `H` of the dual projective space
`ℙ(V^*)`, a linear form up to a nonzero scalar.
Original citation: Milne, Lectures on Étale Cohomology, §31.
See more: Looijenga, Riemann Surfaces.
See more: Deligne, La conjecture de Weil I, (5.1).
Catalogue: nt-def-pencil-of-hyperplanes. -/
def hyperplane (H : ℙ k (Dual k V)) : Set (ℙ k V) :=
  {x | H.rep x.rep = 0}

/-- A pencil of hyperplanes of `ℙ(V)`: a line of the dual projective space `ℙ(V^*)`, i.e. a
two-dimensional space of linear forms `⟨H₀, H₁⟩`. Its members are the `αH₀ + βH₁`.
Original citation: Milne, Lectures on Étale Cohomology, §31.
See more: Looijenga, Riemann Surfaces.
See more: Deligne, La conjecture de Weil I, (5.1).
Catalogue: nt-def-pencil-of-hyperplanes. -/
structure Pencil (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- The plane of linear forms spanned by the members. -/
  forms : Submodule k (Dual k V)
  /-- It is a line of `ℙ(V^*)`. -/
  finrank_forms : finrank k forms = 2

/-- The axis `A = H₀ ∩ H₁ = ⋂_t H_t` of a pencil, as the subspace of `V` on which every form of
the pencil vanishes (a linear subvariety of codimension 2).
Original citation: Milne, Lectures on Étale Cohomology, §31.
See more: Looijenga, Riemann Surfaces.
See more: Deligne, La conjecture de Weil I, (5.1).
Catalogue: nt-def-pencil-of-hyperplanes. -/
def Pencil.axis (D : Pencil k V) : Submodule k V :=
  D.forms.dualCoannihilator

/-- The Veronese map `i_r : ℙ(k^σ) → ℙ(k^{monomials of degree r})`, `x ↦ (x^s)_{|s| = r}`, whose
coordinates are the degree-`r` monomials. Its hyperplane sections are the degree-`r` hypersurfaces.
See more: Deligne, La conjecture de Weil I, (5.7), unnumbered prose.
Catalogue: nt-con-veronese-embedding. -/
noncomputable def veronese {σ : Type*} (r : ℕ) (x : ℙ k (σ → k)) :
    ℙ k ({s : σ →₀ ℕ // s.degree = r} → k) :=
  Projectivization.mk k (fun s ↦ eval x.rep (monomial s.1 1)) fun h ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp x.rep_nonzero
    have := congrFun h ⟨Finsupp.single i r, Finsupp.degree_single i r⟩
    simp only [Pi.zero_apply, ← X_pow_eq_monomial, map_pow, eval_X] at this
    exact pow_ne_zero r hi this
end Projectivization

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*} {N : ℕ}

/-- `f` defines a nonsingular hypersurface `V₊(f)` of `ℙ(k^σ)` (`σ = Fin (m + 2)` for `ℙ^{m+1}`):
`f` is homogeneous of positive degree and `f, ∂f/∂T₀, …` have no common zero `v ≠ 0`.
Original citation: Milne, Lectures on Étale Cohomology, Example 16.4.
See more: Ranganathan, Eight Weeks of Algebraic Geometry, Definition 9.4.
Catalogue: nt-def-smooth-hypersurface. -/
def IsSmoothHypersurface [IsAlgClosed k] (f : MvPolynomial σ k) : Prop :=
  (∃ d, 0 < d ∧ f.IsHomogeneous d) ∧
    ∀ v : σ → k, v ≠ 0 → ¬ (eval v f = 0 ∧ ∀ i, eval v (pderiv i f) = 0)

/-- `V₊(𝔞) ⊆ ℙᴺ` is a complete intersection: `𝔞` is generated by `r` forms of positive degree
(hypersurfaces `H₁, …, H_r`), where `r = N − dim X`, i.e. the affine cone has dimension `N + 1 − r`.
Original citation: Milne, Lectures on Étale Cohomology, §16.
See more: Wikipedia, Complete intersection.
Original citation: Poonen, Rational Points on Varieties, Definition 8.6.11.
See more: Wikipedia, Complete intersection.
Catalogue: nt-def-complete-intersection-2. -/
def IsCompleteIntersection (𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)) : Prop :=
  ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin (N + 1)) k),
    (∀ i, ∃ d, 0 < d ∧ (f i).IsHomogeneous d) ∧ 𝔞 = Ideal.span (Set.range f) ∧
      ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ 𝔞) + r = N + 1

/-- `V₊(𝔞) ⊆ ℙᴺ` is a smooth complete intersection: a complete intersection by forms `f₁, …, f_r`
such that every `X_j = V₊(f₁, …, f_j)` is nonsingular (Jacobian criterion: at every `v ≠ 0` of
`X_j` the gradients of `f₁, …, f_j` are linearly independent).
Original citation: Milne, Lectures on Étale Cohomology, §16.
See more: Wikipedia, Complete intersection.
Original citation: Poonen, Rational Points on Varieties, Definition 8.6.11.
See more: Wikipedia, Complete intersection, lead paragraph.
Catalogue: nt-def-complete-intersection-2. -/
def IsSmoothCompleteIntersection [IsAlgClosed k] (𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    Prop :=
  ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin (N + 1)) k),
    ((∀ i, ∃ d, 0 < d ∧ (f i).IsHomogeneous d) ∧ 𝔞 = Ideal.span (Set.range f) ∧
      ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ 𝔞) + r = N + 1) ∧
    ∀ j ≤ r, ∀ v : Fin (N + 1) → k, v ≠ 0 → (∀ i : Fin r, i.1 < j → eval v (f i) = 0) →
      LinearIndependent k fun i : {i : Fin r // i.1 < j} ↦ fun l ↦ eval v (pderiv l (f i.1))

/-- The tangent space at `v` of the affine cone over `V₊(𝔞) ⊆ ℙ(k^σ)`: the `w` with
`Σᵢ ∂f/∂Tᵢ(v) wᵢ = 0` for all `f ∈ 𝔞`. For `[v] ∈ V₊(𝔞)` it is `Tgt_{[v]}(X)` in `k^σ`.
Original citation: Milne, Lectures on Étale Cohomology, Theorem 31.2.
See more: Ranganathan, Eight Weeks of Algebraic Geometry.
See more: Deligne, La conjecture de Weil I, proof of (5.4), unnumbered.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
noncomputable def coneTangentSpace [Fintype σ] (𝔞 : Ideal (MvPolynomial σ k)) (v : σ → k) :
    Submodule k (σ → k) :=
  ⨅ f ∈ 𝔞, LinearMap.ker (∑ i, eval v (pderiv i f) • (LinearMap.proj i : (σ → k) →ₗ[k] k))

/-- `X = V₊(𝔞) ⊆ ℙᴺ` is a nonsingular projective variety, all of whose components have the same
dimension, and `𝔞` is its homogeneous ideal: `𝔞` is radical and homogeneous, `X` has a point, and at
every point `x` of `X` the tangent space has the dimension of `X` (the tangent space of the affine
cone over `X` has the dimension of the cone).
Original citation: Milne, Lectures on Étale Cohomology, §31.
See more: Looijenga, Riemann Surfaces.
Catalogue: nt-def-lefschetz-pencil. -/
def _root_.ComplementaryLemmas.IsNonsingularVariety [IsAlgClosed k]
    (𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)) : Prop :=
  𝔞.IsRadical ∧ (∀ f ∈ 𝔞, ∀ d, homogeneousComponent d f ∈ 𝔞) ∧
    (∃ x : ℙ k (Fin (N + 1) → k), ∀ f ∈ 𝔞, eval x.rep f = 0) ∧
    ∀ x : ℙ k (Fin (N + 1) → k), (∀ f ∈ 𝔞, eval x.rep f = 0) →
      (finrank k (coneTangentSpace 𝔞 x.rep) : WithBot ℕ∞) =
        ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ 𝔞)

/-- The incidence variety `Y ⊆ X × ℙ(V^*)` of `X = V₊(𝔞)`: the pairs `(x, H)` with `x ∈ X` and
`H ⊇ Tgt_x(X)`, i.e. `x ∈ H` and `H` does not cut `X` transversally at `x`.
Original citation: Milne, Lectures on Étale Cohomology, Theorem 31.2.
See more: Tevelev, Projectively Dual Varieties, arXiv:math/0112028, §1.1, Definitions 1.1 and 1.2.
See more: Deligne, La conjecture de Weil I, proof of (5.4), unnumbered.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
def incidenceVariety [IsAlgClosed k] [Fintype σ] (𝔞 : Ideal (MvPolynomial σ k)) :
    Set (ℙ k (σ → k) × ℙ k (Dual k (σ → k))) :=
  {p | (∀ f ∈ 𝔞, eval p.1.rep f = 0) ∧ coneTangentSpace 𝔞 p.1.rep ≤ LinearMap.ker p.2.rep}

/-- The dual variety `X^ ⊆ ℙ(V^*)` of `X = V₊(𝔞)`: the image of the incidence variety under the
projection to `ℙ(V^*)`, i.e. the hyperplanes tangent to `X` somewhere.
Original citation: Milne, Lectures on Étale Cohomology, Theorem 31.2.
See more: Tevelev, Projectively Dual Varieties, arXiv:math/0112028, §1.1, Definitions 1.1 and 1.2.
See more: Deligne, La conjecture de Weil I, proof of (5.4), unnumbered.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
def dualVariety [IsAlgClosed k] [Fintype σ] (𝔞 : Ideal (MvPolynomial σ k)) :
    Set (ℙ k (Dual k (σ → k))) :=
  Prod.snd '' incidenceVariety 𝔞

end MvPolynomial

/-- The point `𝔪` of a `k`-algebra `R` is an ordinary double point: the completion `R̂_𝔪` is
`k⟦T₀, …, T_d⟧/(Q)` as a `k`-algebra for a nondegenerate quadratic form `Q` (a form of degree 2
with nonsingular projective quadric), `d ≥ 0`; for `P ∈ X` take `𝔪 ⊆ 𝒪_{X,P}` maximal.
Original citation: Milne, Lectures on Étale Cohomology, §31.
See more: Looijenga, Riemann Surfaces.
Catalogue: nt-def-ordinary-double-point. -/
def Ideal.IsOrdinaryDoublePoint (k : Type*) [Field k] [IsAlgClosed k] {R : Type*} [CommRing R]
    [Algebra k R] (𝔪 : Ideal R) : Prop :=
  ∃ (d : ℕ) (Q : MvPolynomial (Fin (d + 1)) k), Q.IsHomogeneous 2 ∧ Q.IsSmoothHypersurface ∧
    Nonempty (AdicCompletion 𝔪 R ≃ₐ[k]
      MvPowerSeries (Fin (d + 1)) k ⧸ Ideal.span {(Q : MvPowerSeries (Fin (d + 1)) k)})

/-- A Lefschetz pencil `D` for a nonsingular projective variety `X = V₊(𝔞) ⊆ ℙᴺ`: (a) the axis `A`
cuts `X` transversally (`Tgt_x(A) ∩ Tgt_x(X)` has codimension 2 in `Tgt_x(X)` at each
`x ∈ A ∩ X`); (b) all but finitely many `X_t = X ∩ H_t` are nonsingular; (c) every `X_t` has at most
one singular point, and it is an ordinary double point of the scheme `V₊(𝔞 + (H_t))`, read in the
chart `T_i = 1`. As `X` is nonsingular, `X_t` is singular at `x` exactly when `H_t` contains
`Tgt_x(X)`. Milne takes `dim X ≥ 2`; here `X` may also be a curve.
Original citation: Milne, Lectures on Étale Cohomology, Definition 31.1.
See more: Cannas da Silva, Symplectic Geometry, arXiv:math/0505366.
See more: Deligne, La conjecture de Weil II, §3.1.1, formula (3.1.1.1).
See more: Deligne, La conjecture de Weil II, §6.2.10.
Catalogue: nt-def-lefschetz-pencil. -/
def Projectivization.Pencil.IsLefschetz {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    (𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)) (D : Pencil k (Fin (N + 1) → k)) : Prop :=
  ComplementaryLemmas.IsNonsingularVariety 𝔞 ∧
  (∀ x : ℙ k (Fin (N + 1) → k), (∀ f ∈ 𝔞, eval x.rep f = 0) → x.rep ∈ D.axis →
    finrank k ↥(coneTangentSpace 𝔞 x.rep ⊓ D.axis) + 2 = finrank k (coneTangentSpace 𝔞 x.rep)) ∧
  {H | H.rep ∈ D.forms ∧ H ∈ dualVariety 𝔞}.Finite ∧
  ∀ H : ℙ k (Dual k (Fin (N + 1) → k)), H.rep ∈ D.forms → ∀ x y,
    (x, H) ∈ incidenceVariety 𝔞 → (y, H) ∈ incidenceVariety 𝔞 → x = y ∧ ∃ i, x.rep i ≠ 0 ∧
      ((RingHom.ker (eval ((x.rep i)⁻¹ • x.rep))).map (Ideal.Quotient.mk
        (𝔞 ⊔ Ideal.span {∑ j, C (H.rep (Pi.single j 1)) * X j, X i - 1}))).IsOrdinaryDoublePoint k
