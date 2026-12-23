/-
The idempotent-completed framed HOMFLY-PT skein category is ribbon: statement.
-/
import Canon.BraidRep.Basic
import Canon.Hecke.BraidHom
import Canon.Homfly.SkeinCategory
import Canon.TensorCat.IdempotentCompletion
import Mathlib.Analysis.Complex.Basic

/-!
# The Hecke category of Andersen–Ueno is a ribbon category

* `Homfly.isRibbon_skeinCategory_and_end_eq_hecke`: for `N ≥ 2` and `v ≠ 0`, the idempotent
  completion of the `sl_N` specialisation of the framed HOMFLY-PT skein category is ribbon, and
  the endomorphisms of `n` upward points form the Hecke algebra.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Homfly

/-- **The idempotent-completed framed HOMFLY-PT skein category is ribbon.**

Let `N ≥ 2`, let `v` be a non-zero complex number, `s = v ^ N` and
`[N] = s^(N-1) + s^(N-3) + ⋯ + s^(1-N)`.  Let `H` be the idempotent completion of the framed
HOMFLY-PT skein category with `v L₊ - v⁻¹ L₋ = (s - s⁻¹) L₀`, a positive kink equal to
`v^(N²-1)` and a trivial circle equal to `[N]`; its objects are the pairs of a row of signed
framed points and an idempotent `f`, its tensor product, braiding, duals and twist being those
of tangles cut down by the idempotents.  Then `H` is a ribbon category: the twist is balanced
with the braiding and commutes with duals.  For `n` positively signed points on a line the
endomorphisms are the Hecke algebra `H_n`, with generators `T_i = v σ_i` satisfying
`T_i² = (s - s⁻¹) T_i + 1`.

Catalogue: qt-thm-w-the-idempotent-completed-framed-homfly-pt-skein
Convention: the parameters `(x, v, z, δ)` of `Homfly.SkeinCategory` are `(v⁻¹, s^(-N), s - s⁻¹, [N])`.
First proved or stated (we believe): Turaev (1989), Operator invariants of tangles, and R-matrices [endomorphisms as Hecke algebras]; Morton, Traczyk (1990), Knots and algebras [endomorphisms as Hecke algebras]; Blanchet (2000), Hecke algebras, modular categories and 3-manifolds quantum invariants [ribbon category with idempotents adjoined]. -/
theorem isRibbon_skeinCategory_and_end_eq_hecke (N : ℕ) (hN : 2 ≤ N) (v : ℂˣ) :
    let s : ℂˣ := v ^ N
    let z : ℂ := (s : ℂ) - (↑s⁻¹ : ℂ)
    letI : Invertible (1 : ℂ) := invertibleOne
    let δ : ℂ := ∑ i ∈ Finset.range N, ((s ^ ((N : ℤ) - 1 - 2 * i) : ℂˣ) : ℂ)
    TensorCat.IsRibbon (TensorCat.karoubiTwist (SkeinCategory.twist v⁻¹ (s ^ N)⁻¹ z δ)) ∧
      ∀ n : ℕ,
        ∃ φ : HeckeAlgebraB ℂ z 1 n ≃ₐ[ℂ]
            End (BraidRep.tensorPow (SkeinCategory.obj v⁻¹ (s ^ N)⁻¹ z δ [false]) n),
          ∀ i : Fin (n - 1), φ (HeckeAlgebraB.braidHom z 1 n (Braid.BraidGroup.σ i)) =
            (v : ℂ) • (BraidRep.rep (SkeinCategory.obj v⁻¹ (s ^ N)⁻¹ z δ [false]) n
              (Braid.BraidGroup.σ i)).hom :=
  sorry

end Homfly

end
