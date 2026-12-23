/-
Specialised Specht modules of the Hecke algebra.
-/
import Canon.Braid.Perm
import Canon.Hecke.Algebra
import Canon.Hopf.FDRep
import Canon.Hopf.Irreducible
import Canon.RepresentationTheory.Modular.SymmetricGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RepresentationTheory.Character

/-!
# Specialised Specht modules of the Hecke algebra

`HeckeAlgebraB.IsSpechtSpecialization q μ hμ S` says that the module `S` of the Hecke algebra
`H_n(q)`, with `(T_i - q)(T_i + q⁻¹) = 0`, is the simple module labelled by the Young diagram `μ`.
The label is fixed through characters: those of the generic Hecke algebra over `ℚ(v)` are Laurent
polynomials, which specialise to the characters of `S` at `v = q` and to those of the Specht
module of the symmetric group at `v = 1`.
-/

namespace HeckeAlgebraB

/-- `S` is the simple module of `H_n(q) = HeckeAlgebraB ℂ (q - q⁻¹) 1 n` labelled by the Young
diagram `μ` with `n` cells: it is irreducible, and the generic Hecke algebra, that is, the
algebra `H_n(v)` over `ℚ(v)` with the same relations at the indeterminate `v`, has an irreducible
module `M` such that, for every product `T_w` of generators, the trace of `T_w` on `M` is a
Laurent polynomial in `v` whose value at `1` is the character of the Specht module of `μ` at the
product of the same adjacent transpositions, and whose value at `q` is the trace of `T_w` on `S`.
So the diagram with one row labels the module on which every generator acts as `q`.

See more: standard textbooks
Convention: all products of generators are used, not only reduced words, the condition being the same, as each is a combination of reduced ones over Laurent polynomials in `v` becoming the permutation at `v = 1`; meant for `q` not a root of unity, where the condition determines `S` up to isomorphism. -/
def IsSpechtSpecialization {n : ℕ} (q : ℂˣ) (μ : YoungDiagram) (hμ : μ.card = n)
    (S : Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n)) : Prop :=
  Hopf.IsIrreducibleRep S.ρ ∧
    ∃ M : Hopf.FDRep (RatFunc ℚ)
        (HeckeAlgebraB (RatFunc ℚ) (RatFunc.X - (RatFunc.X)⁻¹) 1 n),
      Hopf.IsIrreducibleRep M.ρ ∧
        ∀ w : List (Fin (n - 1)), ∃ P : LaurentPolynomial ℤ,
          LinearMap.trace (RatFunc ℚ) M.V (M.ρ (w.map (T _ _)).prod) =
              LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
                (Units.mk0 RatFunc.X RatFunc.X_ne_zero) P ∧
            LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1 P =
              (μ.spechtSubrep ℚ).toRepresentation.character
                ((finCongr hμ.symm).permCongr (w.map (Braid.BraidGroup.adjSwap n)).prod) ∧
            LinearMap.trace ℂ S.V (S.ρ (w.map (T _ _)).prod) =
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ) q P

end HeckeAlgebraB
