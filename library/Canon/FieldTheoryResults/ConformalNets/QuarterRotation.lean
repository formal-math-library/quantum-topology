/-
Quarter turns of the vacuum circle of a conformal net.
-/
import Canon.FieldTheoryResults.ConformalNets.Composition
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation.Moebius

/-!
# The quarter turn of the vacuum circle

Vacuum sectors of a net are standard spaces of the upper half of the circle, and horizontal fusions
are taken over standard spaces of the half in which two sectors are glued. The Möbius representation
on the vacuum sector identifies the two, a quarter turn carrying one half into the other.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsQuarterRotation`: the identification of the two standard spaces.
-/

open ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- `W` is the quarter turn of the vacuum circle of the net `B`: the canonical unitary from the
standard space `S` of the gluing interval to the standard space `T` of the upper half circle, to
which `t ↦ 3t/2` scales the interval, followed by the rotation `t ↦ t - 1`. So the white half circle
acts on `S` from the left and the black one from the right. -/
def IsQuarterRotation {B : Net} (S : StandardForm (B.alg gluingInterval).alg)
    (T : StandardForm ((BicolouredNet.identity B).alg BiInterval.standard).alg)
    (W : S.space ≃ₗᵢ[ℂ] T.space) : Prop :=
  ∃ (U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)) (q : moebiusCover)
    (e : Interval.Emb gluingInterval upperHalf)
    (σ : NormalStarAlgHom (B.alg gluingInterval).alg (B.alg upperHalf).alg)
    (Z : S.space ≃ₗᵢ[ℂ] T.space),
    (IsMoebiusRepresentation T U ∧ ∀ t, q.1 t = t - 1) ∧
      ((∀ t, (e t : ℝ) = 3 / 2 * t) ∧ ∀ x, σ x = B.map e x) ∧
        IsCanonicalUnitary S T σ Z ∧ ∀ v, W v = U q (Z v)

end FieldTheoryResults.ConformalNets
