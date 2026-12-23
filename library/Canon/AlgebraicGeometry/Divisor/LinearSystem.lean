import Canon.AlgebraicGeometry.Variety.Quotient
import Canon.AlgebraicGeometry.Curve.Basic
import Canon.AlgebraicGeometry.Stack.Fpqc
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

universe u

open CategoryTheory Order IsLocalRing

namespace AlgebraicGeometry

namespace Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The complete linear system `|D₀|` of a divisor `D₀`: the effective divisors linearly equivalent
to `D₀`. A complete linear system is a nonempty set of this form; `D ∈ |D₀|` iff `D = D₀ + div g`
with `g ∈ L(D₀)`, `g ≠ 0`.

Original citation: Milne, Abelian Varieties, §6.
See more: McKernan, Linear systems (Math 203C, Spring 2014, lecture 8), Definitions 8.3, 8.4, 8.5;
McMullen, Riemann Surfaces; Stacks Project, chapter curves.
Catalogue: nt-def-complete-linear-system. -/
def completeLinearSystem [IsIntegral X] [IsLocallyNoetherian X] (D₀ : AlgebraicCycle X ℤ) :
    Set (AlgebraicCycle X ℤ) :=
  {D | D ∈ X.divisors ∧ 0 ≤ D ∧ X.LinearlyEquivalent D D₀}

/-- A set `d` of divisors on a `k`-scheme `f : X ⟶ Spec k` is a linear system if
`d = {D₀ + div g : g ∈ W, g ≠ 0}` for an effective divisor `D₀` and a `k`-subspace `W` of the
Riemann–Roch space `L(D₀) = {g : D₀ + div g ≥ 0}`.

Original citation: Milne, Abelian Varieties, §6.
See more: McKernan, Linear systems (Math 203C, Spring 2014, lecture 8), Definitions 8.3, 8.4, 8.5;
McMullen, Riemann Surfaces; Stacks Project, chapter curves.
Catalogue: nt-def-linear-system. -/
def IsLinearSystem [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (d : Set (AlgebraicCycle X ℤ)) : Prop :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  letI : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  ∃ D₀ ∈ X.divisors, 0 ≤ D₀ ∧ ∃ W : Submodule k X.functionField,
    (∀ g ∈ W, g ≠ 0 → ∀ x, 0 ≤ D₀ x + ord g x) ∧
    d = {D | ∃ g ∈ W, g ≠ 0 ∧ ∀ x, D x = D₀ x + ord g x}

/-- An effective divisor `E` is a fixed divisor of a set `d` of divisors if `E ≤ D` for every
`D ∈ d`.

Original citation: Milne, Abelian Varieties, §6.
See more: Reid, Chapters on algebraic surfaces, arXiv:alg-geom/9602006, §3.8.
Catalogue: nt-def-fixed-divisor. -/
def IsFixedDivisor (d : Set (AlgebraicCycle X ℤ)) (E : AlgebraicCycle X ℤ) : Prop :=
  E ∈ X.divisors ∧ 0 ≤ E ∧ ∀ D ∈ d, E ≤ D

/-- A point `P` is a base point of a set `d` of divisors if `P ∈ Supp D` for every `D ∈ d`, i.e.
some component `x` of `D` (`D x ≠ 0`) specialises to `P`.

Original citation: Milne, Abelian Varieties, §6.
See more: McKernan, Linear systems (Math 203C, Spring 2014, lecture 8), Definitions 8.3, 8.4, 8.5;
McMullen, Riemann Surfaces; Stacks Project, chapter curves.
Catalogue: nt-def-base-point. -/
def IsBasePoint (d : Set (AlgebraicCycle X ℤ)) (P : X) : Prop :=
  ∀ D ∈ d, ∃ x, D x ≠ 0 ∧ x ⤳ P

/-- The tangent space `Tgt_P(D) ⊆ Tgt_P(X) = (𝔪_P/𝔪_P²)^∨` of a divisor `D` at `P`: the tangent
vectors `t` with `t((dφ)_P) = 0`, `(dφ)_P` the class of `φ` in `𝔪_P/𝔪_P²`, for every local equation
`φ ∈ 𝔪_P` of `D` at `P` (`φ ≠ 0`, `div φ = D` at every generalisation of `P`).

Original citation: Milne, Abelian Varieties, Definition 6.2(b).
See more: Stacks Project, Tag 0B28.
Catalogue: nt-con-tangent-space-to-a-divisor-at-a-point. -/
noncomputable def divisorTangentSpace [IsIntegral X] [IsLocallyNoetherian X]
    (D : AlgebraicCycle X ℤ) (P : X) :
    Submodule (ResidueField (X.presheaf.stalk P))
      (Module.Dual (ResidueField (X.presheaf.stalk P)) (CotangentSpace (X.presheaf.stalk P))) :=
  ⨅ (φ : maximalIdeal (X.presheaf.stalk P))
    (_ : (φ : X.presheaf.stalk P) ≠ 0 ∧
      ∀ x, x ⤳ P → D x = ord (algebraMap (X.presheaf.stalk P) X.functionField φ) x),
    LinearMap.ker (Module.Dual.eval _ _ ((maximalIdeal (X.presheaf.stalk P)).toCotangent φ))

/-- A set `d` of divisors separates points if for all distinct closed points `P, Q` some `D ∈ d`
has `P ∈ Supp D` and `Q ∉ Supp D`.

Original citation: Milne, Abelian Varieties, Definition 6.2(a).
See more: Stacks Project, Lemma 33.23.1, condition (1).
Catalogue: nt-def-linear-system-separating-points. -/
def SeparatesPoints (d : Set (AlgebraicCycle X ℤ)) : Prop :=
  ∀ P Q : X, IsClosed {P} → IsClosed {Q} → P ≠ Q →
    ∃ D ∈ d, (∃ x, D x ≠ 0 ∧ x ⤳ P) ∧ ∀ x, D x ≠ 0 → ¬ x ⤳ Q

/-- A set `d` of divisors separates tangent directions if for every closed point `P` and every
nonzero `t ∈ Tgt_P(X)` some `D ∈ d` has `P ∈ Supp D` and `t ∉ Tgt_P(D)`.

Original citation: Milne, Abelian Varieties, Definition 6.2(b).
See more: Stacks Project, Lemma 33.23.1, condition (2).
Catalogue: nt-def-linear-system-separating-tangent-directions. -/
def SeparatesTangentDirections [IsIntegral X] [IsLocallyNoetherian X]
    (d : Set (AlgebraicCycle X ℤ)) : Prop :=
  ∀ P : X, IsClosed {P} → ∀ t : Module.Dual (ResidueField (X.presheaf.stalk P))
      (CotangentSpace (X.presheaf.stalk P)), t ≠ 0 →
    ∃ D ∈ d, (∃ x, D x ≠ 0 ∧ x ⤳ P) ∧ t ∉ divisorTangentSpace D P

/-- A divisor `D` on `f : X ⟶ Spec k` is very ample if `|D|` gives a closed immersion
`X → ℙⁿ`: there is a `k`-basis `s₀, …, sₙ` of `L(D)` such that the opens
`U_j = X ∖ Supp(D + div s_j)` (the preimages of `{x_j ≠ 0}`) cover `X`, and each `U_j` is affine
with `Γ(U_j)` generated over `k` by the regular functions `s_i / s_j`.

Original citation: Milne, Abelian Varieties, §6.
See more: Tevelev, Projectively Dual Varieties, arXiv:math/0112028, §1.4.B, Definition 1.27 and the
sentence after; Debarre, Introduction to Mori theory, Definition 2.30.
Catalogue: nt-def-very-ample-divisor. -/
def IsVeryAmple [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (D : AlgebraicCycle X ℤ) : Prop :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  letI : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  D ∈ X.divisors ∧ ∃ (n : ℕ) (s : Fin (n + 1) → X.functionField) (U : Fin (n + 1) → X.Opens),
    LinearIndependent k s ∧ (∀ i x, 0 ≤ D x + ord (s i) x) ∧
    (∀ g : X.functionField, g ≠ 0 → (∀ x, 0 ≤ D x + ord g x) →
      g ∈ Submodule.span k (Set.range s)) ∧
    (∀ j P, P ∈ U j ↔ ∀ x, x ⤳ P → D x + ord (s j) x = 0) ∧ (∀ P, ∃ j, P ∈ U j) ∧
    ∀ j, IsAffineOpen (U j) ∧
      (∀ i, ∃ r : Γ(X, U j), ∀ P (hP : P ∈ U j),
        algebraMap _ X.functionField (X.presheaf.germ (U j) P hP r) = s i / s j) ∧
      ∀ (r : Γ(X, U j)) (P : X) (hP : P ∈ U j),
        algebraMap _ X.functionField (X.presheaf.germ (U j) P hP r) ∈
          Algebra.adjoin k (Set.range fun i ↦ s i / s j)

/-- A divisor `D` is ample if `n • D` is very ample for some integer `n > 0`.

Original citation: Milne, Abelian Varieties, §6.
See more: Tevelev, Projectively Dual Varieties, arXiv:math/0112028, §1.4.B, Definition 1.27 and the
sentence after; Debarre, Introduction to Mori theory, Definition 2.30.
Catalogue: nt-def-ample-divisor. -/
def IsAmple [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (D : AlgebraicCycle X ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsVeryAmple f (n • D)

/-- The line bundle `L(D)` with its canonical section `s_D` of the effective Cartier divisor `D`
with ideal sheaf `I = I(D)`: near every point there are an affine open `U`, a local equation `g` of
`D` (a non-zero-divisor with `I(U) = (g)`) and a generator `e` (`= g⁻¹`) of `L(D)|_U`, free on
every `V ⊆ U`, with `s_D|_U = g • e` (`= 1` in `g⁻¹ Γ(U)`).

Original citation: Milne, Abelian Varieties, Remark 3.6.
See more: Stacks Project, Tag 01WX; Debarre, Introduction to Mori theory; Bauer, Characteristic
classes in topology, geometry, and algebra.
Catalogue: nt-con-line-bundle-and-canonical-section-of-an-effective-divisor. -/
structure IdealSheafData.LineBundleWithSection (I : X.IdealSheafData) where
  /-- The invertible sheaf `L(D)`. -/
  L : X.Modules
  /-- The canonical section `s_D`. -/
  s : Γ(L, ⊤)
  /-- The local description `L(D)|_U = g⁻¹ 𝒪_U`, `s_D|_U = 1`. -/
  locally (x : X) : ∃ (U : X.affineOpens) (_ : x ∈ U.1) (e : Γ(L, U.1)) (g : Γ(X, U.1)),
    I.ideal U = Ideal.span {g} ∧ g ∈ nonZeroDivisors Γ(X, U.1) ∧
    L.presheaf.map (homOfLE le_top).op s = g • e ∧
    ∀ (V : X.Opens) (hV : V ≤ U.1),
      Function.Bijective fun r : Γ(X, V) ↦ r • L.presheaf.map (homOfLE hV).op e

end Scheme

end AlgebraicGeometry
