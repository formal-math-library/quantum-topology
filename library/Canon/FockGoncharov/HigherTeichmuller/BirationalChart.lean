/-
Birational charts over the rationals on the moduli space of framed local systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic

/-!
# Birational charts defined over `ℚ`

The moduli space of framed local systems is met through its points over the fields of
characteristic zero, which are isomorphism classes of framed local systems.  A chart gives
coordinates to the generic points; it is a birational isomorphism with a split torus defined
over `ℚ` when over every such field they give the points of a non-empty open part of the torus,
defined over `ℚ`, exactly once, by formulas with rational coefficients, and every complex system
is a limit of systems met there.

## Main definitions

* `FockGoncharov.IsBirationalChartOverRat ψ`: birational isomorphisms with a torus over `ℚ`.
-/

open scoped MatrixGroups
open MvPolynomial

namespace FockGoncharov

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {I : Type}

/-- The relation `ψ`, where `ψ K L x` says that `L` is generic with coordinates `x`, is a
**birational isomorphism over `ℚ`** between the split torus `G_m^I` and the moduli stack of framed
`PGL_m`-local systems.  By `FockGoncharov.isBirationalChartOverRat_iff_openImmersion` this says, on
a surface with punctures, that above an open part of the torus `ψ` is the graph of an isomorphism
over `ℚ` of this part with a dense open part of the stack; the graph of every such isomorphism is
one, by `FockGoncharov.isBirationalChartOverRat_of_graph`.  In terms of field-valued points:

* over every field of characteristic zero the coordinates map the isomorphism classes of the
  generic systems, which have no automorphisms, injectively into the torus, and their values
  contain an open part `Δ ≠ 0` of it, for one nonzero polynomial `Δ` with rational coefficients;
* there the systems with coordinates `x` are given by matrices of polynomials in `x` with rational
  coefficients, and the coordinates commute with homomorphisms of fields;
* over `ℂ` every framed local system is a limit, framing included, of systems with coordinates in
  that open part, by `FramedLocalSystem.IsLimit`, and there are finitely many coordinates.

See more: fock-goncharov-moduli-local-systems p.77
Convention: the stack is met through field-valued points: birational means a polynomial map on an open `Δ ≠ 0`, injective with trivial automorphisms over fields of char 0, with dense image there, classical density standing for density in the stack; the chart may hold more points. -/
structure IsBirationalChartOverRat
    (ψ : ∀ (K : Type) [Field K], FramedLocalSystem K m P → (I → K) → Prop) : Prop where
  /-- The coordinates map the classes of the generic systems injectively into the torus. -/
  injective_classes : ∀ (K : Type) [Field K] [CharZero K],
    (∀ (L : FramedLocalSystem K m P) (x : I → K), ψ K L x → ∀ i, x i ≠ 0) ∧
    (∀ (L L' : FramedLocalSystem K m P) (x x' : I → K), ψ K L x → ψ K L' x' →
      (L.IsIsomorphic L' ↔ x = x')) ∧
    ∀ (L L' : FramedLocalSystem K m P) (x : I → K), ψ K L x → L.IsIsomorphic L' → ψ K L' x
  /-- Generic systems have no automorphisms. -/
  eq_one : ∀ (K : Type) [Field K] [CharZero K] (L : FramedLocalSystem K m P) (x : I → K),
    ψ K L x → ∀ η, L.IsIsomorphism L η → η = 1
  /-- The general point of the torus has a system given by polynomials with rational
  coefficients, and every complex system is a limit of systems at general points; the torus has
  finitely many coordinates. -/
  exists_matrices : Finite I ∧ ∃ (A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄,
        Path a b → Matrix (Fin m) (Fin m) (MvPolynomial I ℚ))
      (B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) (MvPolynomial I ℚ))
      (Δ : MvPolynomial I ℚ), Δ ≠ 0 ∧
    (∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → aeval x Δ ≠ 0 →
      ∃ L : FramedLocalSystem K m P, ψ K L x ∧
        L.IsGivenByMatrices (fun _ _ γ => (A γ).map (aeval x))
          fun p z => (B p z).map (aeval x)) ∧
    ∀ L : FramedLocalSystem ℂ m P, ∃ Lseq : ℕ → FramedLocalSystem ℂ m P,
      FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, ∃ x, ψ ℂ (Lseq k) x ∧ aeval x Δ ≠ 0
  /-- The coordinates commute with homomorphisms of fields. -/
  map : ∀ (K K' : Type) [Field K] [CharZero K] [Field K'] [CharZero K'] (φ : K →+* K')
    (L : FramedLocalSystem K m P) (L' : FramedLocalSystem K' m P)
    (A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) K)
    (B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) K) (x : I → K),
    L.IsGivenByMatrices A B →
    L'.IsGivenByMatrices (fun _ _ γ => (A γ).map φ) (fun p z => (B p z).map φ) →
    ψ K L x → ψ K' L' (φ ∘ x)

end FockGoncharov
