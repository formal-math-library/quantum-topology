/-
The skein algebra of the torus acting on the skein of the solid torus.
-/
import Canon.EllipticHall.Basic
import Canon.Homfly.MortonSamuelson.Isomorphism
import Canon.Homfly.SolidTorusSkein
import Canon.Homfly.TorusSkein
import Canon.SymmetricFunction.Ring
import Canon.SymmetricFunction.Schur
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The skein of the solid torus as a module over the skein algebra of the torus

The field `K` is `ℚ(s, v)`, given as a field of fractions of `ℚ[X₀, X₁]` with `s = X₀`, `v = X₁`.
The solid torus is the thickened annulus.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped TensorProduct

/-- Gluing onto the boundary of the solid torus makes the skein `C` of the
solid torus a left module over the skein algebra of the torus, hence over the elliptic Hall
algebra at `q = t = s⁻²` along the isomorphism `Ψ` of Morton and Samuelson, which takes every
`w_x` to `P_x`; `Q_λ ↦ s_λ` is an
isomorphism of `C⁺` with the symmetric functions; and `C` is the polynomial algebra on the curves
`A_m`, `m ≠ 0`, hence the tensor product of `C⁺` and `C⁻`, each a copy of the symmetric
functions.

Catalogue: qt-thm-w-torus-skein-algebra-acting-on-the-solid-torus-sk
Convention: the specialisation σ = σ̄ = s is that of q = t = s⁻², the algebra of Homfly.TorusAlgebra.exists_algEquiv_diagonalAlgebra; the collar is the standard one of Homfly.FramedAnnulus.boundaryAction, the boundary identified with the torus so that (1,0) runs along the core, as on p.30.
First proved or stated (we believe): Turaev (1988), The Conway and Kauffman modules of a solid torus (polynomial structure); Aiston (1996), Skein theoretic idempotents of Hecke algebras and quantum group invariants (Schur functions); Morton, Samuelson (2014), The HOMFLYPT skein algebra of the torus and the elliptic Hall algebra (action of the elliptic Hall algebra). -/
theorem torusAlgebra_action {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    (∃ ρ : TorusAlgebra v s →ₐ[K] Module.End K (AnnulusAlgebra v s),
      ρ.toLinearMap = boundaryAction v s) ∧
    (∃ (Ψ : EllipticHall.DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s)
      (ρ' : EllipticHall.DiagonalAlgebra s →ₐ[K] Module.End K (AnnulusAlgebra v s)),
      Ψ = (TorusAlgebra.mortonSamuelsonIso s v hs hv).symm ∧
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s),
        TorusAlgebra.IsSlopePowerSum v s x P →
          Ψ (((s : K)⁻¹ ^ Int.gcd x.1 x.2 - (s : K) ^ Int.gcd x.1 x.2) •
            EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) = P) ∧
      ∀ (y : EllipticHall.DiagonalAlgebra s) (c : AnnulusAlgebra v s),
        ρ' y c = boundaryAction v s (Ψ y) c) ∧
    (∃ Φ : positiveSubalgebra v s ≃ₐ[K] SymmetricFunctionRing K,
      ∀ μ : YoungDiagram, (∃ Q, IsIdempotentClosure v s μ Q) ∧
        ∀ Q, IsIdempotentClosure v s μ Q → ∃ hQ : Q ∈ positiveSubalgebra v s,
          Φ ⟨Q, hQ⟩ = SymmetricFunctionRing.ofComplete K (SymmetricFunction.schur K μ)) ∧
    (∀ a b : AnnulusAlgebra v s, a * b = b * a) ∧
    (∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} K ≃ₐ[K] AnnulusAlgebra v s,
      ∀ m, Θ (MvPolynomial.X m) = windingClosure v s m) ∧
    Function.Bijective (TensorProduct.lift
      (((Algebra.lmul K (AnnulusAlgebra v s)).toLinearMap.comp
        (positiveSubalgebra v s).val.toLinearMap).compl₂
          (negativeSubalgebra v s).val.toLinearMap)) ∧
    Nonempty (negativeSubalgebra v s ≃ₐ[K] SymmetricFunctionRing K) ∧
    Nonempty (AnnulusAlgebra v s ≃ₐ[K] SymmetricFunctionRing K ⊗[K] SymmetricFunctionRing K) :=
  sorry

end Homfly.FramedAnnulus
