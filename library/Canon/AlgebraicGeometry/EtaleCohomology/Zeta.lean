import Canon.AlgebraicGeometry.Variety.BaseChange
import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct
import Canon.AlgebraicGeometry.EtaleCohomology.LFunction
import Canon.NumberTheory.EllipticCurve.LFunction
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

universe u v

open CategoryTheory Limits Polynomial
open scoped TensorProduct Manifold

noncomputable section

namespace PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- `exp(Σ_{m ≥ 1} N_m t^m / m) ∈ K⟦t⟧` for a sequence `N` (`N 0` is ignored, `N 0 / 0 = 0`);
for `K = ℚ` it is the library's `PowerSeries.zetaOfCounts`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 166.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, equation (2.2).
Original citation: Milne (2013), Lectures on Étale Cohomology, §26.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, equation (2.2).
Original citation: Milne (2008), Abelian Varieties, §1.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, equation (2.2).
Original citation: Poonen (2017), Rational points on varieties, Definition 7.3.6.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, (2.2); Robbin and Salamon,
Introduction to Differential Topology, (6.4.16).
See more: fontaine-ouyang, §1.2.2, eq. (1.7), p. 7.
Catalogue: nt-def-hasse-weil-zeta-function-of-a-variety-over-a-finite-field. -/
def zetaExp (N : ℕ → K) : PowerSeries K :=
  (exp K).subst (mk fun m => N m / m)

/-- A factorization `Z(t) = P₁P₃⋯/(P₀P₂⋯)` of `Z ∈ ℚ⟦t⟧` as in the Weil conjectures: `P_r(0) = 1`,
every complex root of `P_r` has absolute value `q^{-r/2}`, `P_r = 1` for `r > bound`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §26.
See more: Mustaţă, Zeta functions in algebraic geometry, Conjectures 2.17 and 2.18 (quoted from Weil
1949); Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291; Edixhoven, van der
Geer and Moonen, Abelian Varieties, (16.8).
Catalogue: nt-def-betti-numbers. -/
structure WeilFactorization (q : ℕ) (Z : PowerSeries ℚ) where
  /-- The factors `P_r`. -/
  P : ℕ → ℚ[X]
  /-- All `P_r` with `r > bound` are `1`. -/
  bound : ℕ
  eq_one : ∀ r, bound < r → P r = 1
  coeff_zero : ∀ r, (P r).coeff 0 = 1
  norm_root : ∀ r, ∀ α ∈ (P r).aroots ℂ, ‖α‖ = (q : ℝ) ^ (-(r : ℝ) / 2)
  mul_prod_even : Z * ∏ r ∈ Finset.range (bound + 1) with Even r, (P r : PowerSeries ℚ) =
    ∏ r ∈ Finset.range (bound + 1) with Odd r, (P r : PowerSeries ℚ)

/-- The `r`-th Betti number `β_r = deg P_r`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §26.
See more: Mustaţă, Zeta functions in algebraic geometry, Conjectures 2.17 and 2.18 (quoted from Weil
1949); Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291; Edixhoven, van der
Geer and Moonen, Abelian Varieties, (16.8).
Catalogue: nt-def-betti-numbers. -/
def WeilFactorization.bettiNumber {q : ℕ} {Z : PowerSeries ℚ} (F : WeilFactorization q Z)
    (r : ℕ) : ℕ :=
  (F.P r).natDegree

end PowerSeries

namespace AlgebraicGeometry.Scheme

variable {k : Type} [Field k] [Finite k] {X₀ : Scheme.{0}}

/-- `N_m = #X₀(𝔽_{q^m})`, the `k`-morphisms `Spec 𝔽_{q^m} ⟶ X₀`, `m ≥ 1`; `0` for `m = 0`: the
library's `finiteFieldPointCount` at `Over.mk f`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §26.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, equation (2.2).
Catalogue: nt-def-hasse-weil-zeta-function-of-a-variety-over-a-finite-field. -/
def Hom.pointCountOver (f : X₀ ⟶ Spec (.of k)) (m : ℕ) : ℕ :=
  finiteFieldPointCount (Over.mk f) m

/-- The zeta function `Z(X₀, t) = exp(Σ_{m ≥ 1} N_m t^m / m) ∈ ℚ⟦t⟧` of `f : X₀ ⟶ Spec 𝔽_q`: the
library's `zetaSeries` at `Over.mk f`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 166.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, equation (2.2).
Original citation: Milne (2013), Lectures on Étale Cohomology, §26.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, equation (2.2).
Original citation: Milne (2008), Abelian Varieties, §1.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, equation (2.2).
Original citation: Poonen (2017), Rational points on varieties, Definition 7.3.6.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.3.2, (2.2); Robbin and Salamon,
Introduction to Differential Topology, (6.4.16).
See more: fontaine-ouyang, §1.2.2, eq. (1.7), p. 7.
Catalogue: nt-def-hasse-weil-zeta-function-of-a-variety-over-a-finite-field. -/
def Hom.weilZeta (f : X₀ ⟶ Spec (.of k)) : PowerSeries ℚ :=
  zetaSeries (Over.mk f)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ClosedPointFrobenius

variable {K : Type v} [Field K] [CharZero K] {k : Type u} [Field k] [Fintype k]
  {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k)}

/-- `Z(U₀, E₀, t) = exp(Σ_m (Σ_{x ∈ U^{F^m}} Tr(F_x^m | E_x)) t^m / m)`, the inner sum read as
`Σ_{deg x₀ ∣ m} deg x₀ · Tr(F_{x₀}^{m / deg x₀})` over closed points `x₀` of `U₀`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 165.
See more: Katz, L-functions and monodromy: four lectures on Weil II (Arizona Winter School 2000),
opening review, definition of the L-function.
Catalogue: nt-def-zeta-function-of-a-locally-constant-sheaf-on-a-curve. -/
def zetaFunction (D : ClosedPointFrobenius K f₀) : PowerSeries K :=
  PowerSeries.zetaExp fun m => ∑ x ∈ (D.finite_deg_le m).toFinset.filter
      (fun x : closedPoints X₀ => f₀.residueDegree x ∣ m),
    (f₀.residueDegree x : K) * LinearMap.trace K (D.Stalk x) (D.frob x ^ (m / f₀.residueDegree x))

end AlgebraicGeometry.ClosedPointFrobenius

namespace AlgHom

variable {K A B : Type*} [CommRing K] [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- The Künneth map `H^•(X) ⊗ H^•(X) → H^•(X × X)`, `a ⊗ b ↦ p^*(a) ∪ q^*(b)`, from `p^*, q^*`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 147.
See more: Stacks Project, Weil Cohomology Theories, Section 7, axiom (B); Friedl, Algebraic topology
I-VI.
Catalogue: nt-con-k-nneth-formula. -/
def kunnethMap (p q : A →ₐ[K] B) : A ⊗[K] A →ₗ[K] B :=
  TensorProduct.lift ((LinearMap.mul K B).compl₁₂ p.toLinearMap q.toLinearMap)

end AlgHom

namespace Manifold

variable {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] (R : Type) [CommRing R]

/-- An orientation of `M` with coefficients `R` (Milne: `R = ℤ/n`): an iso `R → o` from the
constant sheaf to the orientation sheaf `o = orientationSheaf (𝓡 n) M R`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 144.
See more: Miller, Lectures on Algebraic Topology, Definition 31.12.
Catalogue: nt-def-orientation-sheaf. -/
def SheafOrientationWith : Type :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} R)).obj (.of R R) ≅
    orientationSheaf (𝓡 n) M R

/-- `M` is orientable with coefficients `R`: there is an isomorphism `R → o`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 144.
See more: Miller, Lectures on Algebraic Topology, Definition 31.12.
Catalogue: nt-def-orientation-sheaf. -/
def IsSheafOrientableWith : Prop :=
  Nonempty (SheafOrientationWith (n := n) M R)

end Manifold

namespace Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `x` is a nondegenerate fixed point of `f`: `f x = x`, `f` is differentiable at `x` and
`1 - df_x` is invertible on `T_x M`.
Original citation: Poonen (2017), Rational points on varieties, §7.5.2.
See more: Heitsch, The Lefschetz principle, fixed point theory, and index theory, §1, after Corollary
1.6.
Catalogue: nt-def-nondegenerate-fixed-point-lefschetz. -/
def IsNondegenerateFixedPt (f : M → M) (x : M) : Prop :=
  IsFixedPt f x ∧ MDifferentiableAt I I f x ∧
    IsUnit (ContinuousLinearMap.id ℝ E - show E →L[ℝ] E from mfderiv I I f x)

end Function

namespace Module.End

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Condition ⟨n⟩ (relative to `q`): `φ` acts rationally (`charpoly φ ∈ ℚ[t]`) and every complex
conjugate `β` of every eigenvalue satisfies `q^{(n-1)/2} < |β| < q^{(n+1)/2}`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 193.
See more: Stacks Project, chapter Brauer Groups; Mustaţă, Zeta functions in algebraic geometry.
Catalogue: nt-def-purity-condition-n-on-an-endomorphism. -/
def SatisfiesWeightBound (q : ℕ) (n : ℤ) (φ : Module.End K V) : Prop :=
  (∀ i, φ.charpoly.coeff i ∈ (algebraMap ℚ K).range) ∧
    ∀ α ∈ φ.charpoly.aroots (AlgebraicClosure K), ∀ β : ℂ, aeval β (minpoly ℚ α) = 0 →
      (q : ℝ) ^ (((n : ℝ) - 1) / 2) < ‖β‖ ∧ ‖β‖ < (q : ℝ) ^ (((n : ℝ) + 1) / 2)

end Module.End
