/-
The isomorphism of Morton and Samuelson.
-/
import Canon.Lemmas.FurtherTheory.MortonSamuelson.Existence

/-!
# The isomorphism of Morton and Samuelson

The skein algebra of the thickened torus and the elliptic Hall algebra at `q = t = s⁻²` are
isomorphic over every field which contains the polynomials in `s` and `v`, the decorated curve `P_x`
going to the renormalised generator `w_x`.

## Main definitions

* `Homfly.TorusAlgebra.mortonSamuelsonIso s v hs hv`: this isomorphism.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open EllipticHall Matrix

/-- **The isomorphism of Morton and Samuelson** from the skein algebra of the thickened torus to the
elliptic Hall algebra at `q = t = s⁻²`: the one isomorphism of algebras which sends `P_x` to `w_x`
for every `x ≠ 0`, commutes with the actions of `SL₂(ℤ)`, and takes the combinations of links of
class `n` onto the elements of degree `n`.  It exists for every `v`, and only `s` must not be a root
of unity.

See more: morton-samuelson-homflypt-skein-algebra p.26
Convention: K is any field which contains the polynomials over ℚ in s and v, the images of X₀ and X₁, in place of the source's ring of Laurent polynomials with every s^k - s^(-k) inverted; the isomorphism over that ring is the restriction of this one; q^(1/2) = s⁻¹, so that w_x = (s^(-d) - s^d) u_x. -/
def mortonSamuelsonIso {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [FaithfulSMul (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (_hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s :=
  have := SkeinStructure.charZero_of_algebra_mvPolynomial K
  have h : ∃! Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), (∃ P, IsSlopePowerSum v s x P) ∧
        ∀ P, IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) ∧
      (∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (P : TorusAlgebra v s),
        Φ (mappingClassMap _ _ _ γ P) = DiagonalAlgebra.slAction s γ (Φ P)) ∧
      ∀ n : ℤ × ℤ, (gradedPiece v s n).map Φ.toLinearMap = DiagonalAlgebra.gradedPiece s n :=
    FurtherTheory.existsUnique_algEquiv_w_of_pow_ne_one
      (SkeinStructure.pow_two_mul_ne_one fun _ => SkeinStructure.zpow_parameter_ne_one hs)
  h.choose

end Homfly.TorusAlgebra

end
