/-
The theorems of Seifert and Levine on the Alexander polynomials and Alexander modules of knots:
statements.
-/
import Canon.Alexander.HermitianLinkingForm
import Canon.Alexander.GroupRing
import Canon.Alexander.Module
import Canon.Knot.Complement
import Canon.Knot.TameKnot
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Which polynomials and modules are those of knots

The Alexander module of a knot in the 3-sphere is the first homology of the infinite cyclic
covering of its complement, here in the group-theoretic form `Alexander.Module`: the abelianised
kernel of an abelianisation map `φ` of the knot group, with `T` acting as conjugation by an
element that `φ` sends to the generator.  The two abelianisation maps correspond to the two
generators of the deck transformations.
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- The Alexander polynomial of a tame knot `K` in the 3-sphere is symmetric up to units and
takes the value `± 1` at `T = 1`.  The knot group has an abelianisation map onto the infinite
cyclic group; for each of them the Alexander module is finitely generated and has a square
presentation matrix `P`, and the Alexander polynomials of `K` are then the generators of the
ideal `(det P)`.

Catalogue: qt-thm-w-symmetry-and-normalisation-of-the-alexander-poly

First proved or stated (we believe): Alexander (1928), Topological invariants of knots and links; Seifert (1934), Über das Geschlecht von Knoten.
See more: ohtsuki-problems-invariants p.170

Convention: the knot is a tame subset of the unit sphere of `ℝ⁴` and its exterior is replaced by its complement; the Alexander module is the abelianised kernel of the abelianisation map, and both choices of that map are allowed. -/
theorem invert_alexanderPolynomial_and_eval_one
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.IsTameKnot K)
    (x : ↥Kᶜ) :
    (∃ φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ, IsAbelianizationMap φ) ∧
      (∀ (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ) (hφ : IsAbelianizationMap φ),
        _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ.1) ∧
          ∃ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]),
            Nonempty (((Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) ≃ₗ[ℤ[T;T⁻¹]]
              Alexander.Module φ hφ.1) ∧
            ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥Kᶜ Δ ↔ Associated P.det Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥Kᶜ Δ →
        (∃ k : ℤ, LaurentPolynomial.invert Δ = LaurentPolynomial.T k * Δ ∨
          LaurentPolynomial.invert Δ = -(LaurentPolynomial.T k * Δ)) ∧
        (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨
          LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = -1) :=
  sorry

/-- Seifert's realisation theorem: an integral Laurent polynomial `Δ` with
`Δ(T⁻¹) = ± T ^ k Δ(T)` for some integer `k` and `Δ(1) = ± 1` is, up to a unit `± T ^ k`, an
Alexander polynomial of some smooth knot in the 3-sphere.

Catalogue: qt-thm-w-seifert-s-realisation-theorem-for-alexander-poly

First proved or stated (we believe): Seifert (1934), Über das Geschlecht von Knoten.
See more: ohtsuki-problems-invariants p.170

Convention: the knot is a parametrized smooth knot in the unit sphere of `ℝ⁴`, its Alexander polynomials those of its complement. -/
theorem exists_knot_alexanderPolynomial (Δ : ℤ[T;T⁻¹])
    (hsym : ∃ k : ℤ, LaurentPolynomial.invert Δ = LaurentPolynomial.T k * Δ ∨
      LaurentPolynomial.invert Δ = -(LaurentPolynomial.T k * Δ))
    (hone : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = -1) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ ΔK : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement ΔK ∧
        ∃ k : ℤ, ΔK = LaurentPolynomial.T k * Δ ∨ ΔK = -(LaurentPolynomial.T k * Δ) :=
  sorry

/-- The Alexander module of a tame knot in the 3-sphere is of type K in the sense of Levine:
the knot group has infinite cyclic abelianisation, and for each identification `φ` of it with
`⟨T⟩` the Alexander module is finitely generated over `ℤ[T;T⁻¹]` and multiplication by `1 - T`
is a bijection of it.

Catalogue: qt-thm-w-knot-alexander-modules-are-of-levine-s-type-k

First proved or stated (we believe): Kervaire (1965), Les nœuds de dimensions supérieures [1−t bijective, credited by Kearton (1975)]; Levine (1977), Knot modules. I [formulation as type K].
See more: moussard-alexander-modules-blanchfield p.2

Convention: integral coefficients and tame knots of the 3-sphere; the first homology of the infinite cyclic covering is taken as the abelianised kernel of an abelianisation map, either generator of the deck transformations being allowed. -/
theorem finite_and_bijective_one_sub_T_smul
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.IsTameKnot K)
    (x : ↥Kᶜ) :
    (∃ φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ, IsAbelianizationMap φ) ∧
      ∀ (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ) (hφ : IsAbelianizationMap φ),
        _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ.1) ∧
          Function.Bijective fun m : Alexander.Module φ hφ.1 =>
            (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • m :=
  sorry

/-- Levine's characterisation of the Alexander modules of classical knots: a finitely generated
`ℤ[T;T⁻¹]`-module `A` is isomorphic to the Alexander module of a tame knot in the 3-sphere,
for some choice of the generator of the deck transformations, if and only if multiplication by
`1 - T` is a bijection of `A`, no nonzero element of `A` has finite additive order, and `A`
carries a nonsingular hermitian pairing with values in the rational functions modulo
`ℤ[T;T⁻¹]`.

Catalogue: qt-thm-w-levine-s-characterisation-of-alexander-modules-o

First proved or stated (we believe): Kearton (1975), Blanchfield duality and simple knots; Levine (1977), Knot modules. I [reformulation and extension].
See more: moussard-alexander-modules-blanchfield p.1

Convention: integral coefficients; the Alexander module is the abelianised kernel of an abelianisation map of the knot group. -/
theorem exists_knot_alexanderModule_iff (A : Type) [AddCommGroup A]
    [_root_.Module ℤ[T;T⁻¹] A] [_root_.Module.Finite ℤ[T;T⁻¹] A] :
    (∃ (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_ : Knot.IsTameKnot K)
        (x : ↥Kᶜ) (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ)
        (hφ : IsAbelianizationMap φ),
        Nonempty (A ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ.1)) ↔
      Function.Bijective (fun a : A => (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • a) ∧
        (∀ a : A, IsOfFinAddOrder a → a = 0) ∧
        ∃ β : A →ₗ[ℤ[T;T⁻¹]] A → BlanchfieldTarget, IsHermitianLinkingForm β :=
  sorry

end Alexander
