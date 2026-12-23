/-
Turaev's theorem on the positive part of the skein of the annulus.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Homfly.AnnulusSkein
import Canon.Homfly.CoefficientRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Turaev's theorem

* `Homfly.Annulus.exists_polynomialAlgebra_closureSpan`: the closed braids span a polynomial
  algebra on the closures of the cycles.
-/

noncomputable section

namespace Homfly.Annulus

open MvPolynomial

/-- Turaev's theorem. Let `R` be the coefficient ring `Λ` in `x`, `v`, `s` (`IsCoefficientRing`),
let `z = s - s⁻¹`, let `C^(n)` be the span of the closures of `n`-string braids in
the skein of the annulus and `A_m` the closure of `σ₁σ₂⋯σ_(m-1)`. The skein is an algebra, for any
value of `z`, with unit the empty diagram, which is the closure of the braid on no strands, and
the linear map `f` from
`R[h₁, h₂, …] = R ⊗ Sym` with `f 1 = ∅`, `f (p q) = f p · f q` and `f h_m = A_m` is injective, its
image is the span `C⁺` of all closed braids, it carries the part of degree `n` onto `C^(n)`, and
the submodules `C^(n)` are independent.

The variable with index `m` stands for `h_(m+1)`, of degree `m + 1`.

Catalogue: qt-thm-w-turaev-s-theorem-the-positive-annulus-skein-is-a
First proved or stated (we believe): Turaev (1988), The Conway and Kauffman modules of a solid torus. -/
theorem exists_polynomialAlgebra_closureSpan (R : Type*) [CommRing R] (x v s : Rˣ)
    (hR : IsCoefficientRing x v s) :
    (∀ (z : R) (a b c : ClosedSkein region x v z),
      mul x v z (mul x v z a b) c = mul x v z a (mul x v z b c)) ∧
    (∀ (z : R) (a : ClosedSkein region x v z),
      mul x v z (ClosedSkein.mk x v z (ClosedLink.empty region)) a = a ∧
        mul x v z a (ClosedSkein.mk x v z (ClosedLink.empty region)) = a) ∧
    (∀ (z : R) (β : Braid.BraidGroup 0),
      braidClosure x v z β = ClosedSkein.mk x v z (ClosedLink.empty region)) ∧
    ∃ f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v ((s : R) - ↑s⁻¹),
      f 1 = ClosedSkein.mk x v _ (ClosedLink.empty region) ∧
      (∀ p q, f (p * q) = mul x v _ (f p) (f q)) ∧
      (∀ m : ℕ, f (X m) = braidClosure x v _
        ((List.finRange (m + 1 - 1)).map (Braid.BraidGroup.σ (n := m + 1))).prod) ∧
      Function.Injective f ∧
      LinearMap.range f = ⨆ n : ℕ, closureSpan x v _ n ∧
      (∀ n : ℕ, (weightedHomogeneousSubmodule R (fun i : ℕ => i + 1) n).map f =
        closureSpan x v _ n) ∧
      iSupIndep fun n : ℕ => closureSpan x v ((s : R) - ↑s⁻¹) n := sorry

end Homfly.Annulus
