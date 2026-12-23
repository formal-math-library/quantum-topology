/-
The saddle relation beside a born annulus.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Operators

/-!
# The saddle relation

Cutting the neck between a strand and the new strand of the other direction, and straightening the
zigzag, gives `(1 - τ) (x_A + x_R) u = 0`: here `u` is a bare annulus, `A` its new strand directed
like an old strand `R` of the same component and `τ` the exchange of `R` and `A`.

## Main definitions

* `Lasagna.HasSaddleRelation`: the relation, for all cables.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The saddle relation** of a dot `x` beside born annuli. -/
def HasSaddleRelation (A : Theory.{0} F 2) (T : Knot.Tube L)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (R : Strand k) (s : Bool)
    (b : CableBraid (addPair k R.1))
    (E : Diagram (fun _ : Unit => cable T (addPair k R.1)) (cable T (addPair k R.1))),
    R.direction = (Strand.born k R.1 s).direction → E.IsBraid T b →
    b.perm.onStrands = Equiv.swap (Strand.old R.1 R) (Strand.born k R.1 s) →
    let y := (A.strandDot T (Strand.born k R.1 s) x + A.strandDot T (Strand.old R.1 R) x) ∘ₗ
      A.bareMap T k R.1
    A.totalMap E ∘ₗ y = y

end Lasagna

end
