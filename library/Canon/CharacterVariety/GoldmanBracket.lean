/-
The Goldman bracket on the ring of SL₂(ℂ) characters of a surface.
-/
import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.TraceAlgebra
import Canon.FundamentalGroup.FreeLoop
import Canon.Goldman.LoopBracket
import Canon.RingTheory.Poisson.DeformationQuantization

/-!
# The Goldman bracket on the character ring

For an invariant form on `sl₂` the bracket of the trace functions of two curves in general
position is a sum over their crossings, scaled by the inverse of the form.  A Poisson bracket on
the ring of characters is Goldman's when it takes these values.

## Main definitions

* `CharacterVariety.IsGoldmanBracket o x c P`.
-/

open scoped Manifold ContDiff
open Goldman

noncomputable section

namespace CharacterVariety

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]

/-- The Poisson structure `P` on the invariant ring of the `SL₂(ℂ)` representations of `π₁(F, x)`
is the Goldman bracket of the oriented surface `F` for the invariant form `(X, Y) ↦ c tr (X Y)` on
`sl₂(ℂ)`: for closed curves `α`, `β` in general position,
`{tr_α, tr_β} = c⁻¹ ∑_p ε(p) (tr_{α_p β_p} - ½ tr_α tr_β)`, a sum over their crossings.  So `c = 1`
is Goldman's trace form and `c = -1` the form of Bullock, Frohman and Kania-Bartoszyńska, for
which a summand becomes `½ ε(p) (tr_{α_p β_p⁻¹} - tr_{α_p β_p})` by the trace identity.

On a compact surface these are the values of the Poisson bracket of the symplectic form that the
cup product gives on the first cohomology with coefficients in `sl₂(ℂ)`, and no other structure has
them: `Supplements.isGoldmanBracket_iff_isBracketAt` on closed surfaces of genus at least two,
`Supplements.isGoldmanBracket_iff_of_torus` on tori and
`Supplements.isGoldmanBracket_iff_of_boundary` on surfaces with boundary.  On a sphere every
bracket is zero.

See more: goldman-invariant-functions p.21
See more: bullock-frohman-kania-bartoszynska-understanding p.6
Convention: an invariant form on `sl₂(ℂ)` is a multiple of the trace form, here any `c ≠ 0`; for `c = 0`, no form, the bracket of two trace functions is `0`; forms are complex bilinear; the trace of a loop is taken at any element of the fundamental group that represents it. -/
def IsGoldmanBracket (o : Manifold.Orientation J F) (x : F) (c : ℂ)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x))) : Prop :=
  let ι : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.SpecialLinearGroup.coeMonoidHom
  ∀ α β : C^∞⟮𝓡 1, Circle; J, F⟯, MeetsInGeneralPosition α β →
    ∀ γα γβ : FundamentalGroup F x,
      FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
      FundamentalGroup.RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ →
      ∀ g : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup F x,
        (∀ st, FundamentalGroup.RepresentsLoop (g st) (productLoop α β st.1.1 st.1.2 st.2)) →
        ∀ a b : invariantRing (FundamentalGroup F x),
          (∀ ρ, a.1 ρ = traceFun ι γα ρ) → (∀ ρ, b.1 ρ = traceFun ι γβ ρ) →
          ∀ ρ, (P.bracket a b).1 ρ = c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
            (traceFun ι (g st) ρ - 1 / 2 * (traceFun ι γα ρ * traceFun ι γβ ρ))

end CharacterVariety
