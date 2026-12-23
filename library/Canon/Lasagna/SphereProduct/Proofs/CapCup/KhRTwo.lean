/-
The Coxeter relations of the exchanges of parallels in a lasagna algebra of Khovanov homology.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.EveryTube
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LikeStrands

/-!
# The exchanges of parallels in Khovanov homology

In a lasagna algebra of `KhR₂` the exchanges of the parallels of a cable satisfy the Coxeter
relations, whatever the tube.

## Main results

* `Lasagna.Theory.IsKhRTwo.exchangeRelations`: the relations.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open FoamCat.KirbyColour

noncomputable section

namespace Lasagna.Theory.IsKhRTwo

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {F : Type}
  [Field F] [CharZero F] {A : Theory.{0} F 2} {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The Coxeter relations of the exchanges of parallels** for every tube. -/
theorem exchangeRelations (hA : A.IsKhRTwo) (hx : A.IsDot x)
    (hlike : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
      HasLikeBound fun q => hA.factorsThroughSymmetricGroups S.toSphere q)
    (T : Knot.Tube L) : StatementNotions.ExchangeRelations A T :=
  StatementNotions.exchangeRelations_of_space A (fun _ T₀ =>
    StatementNotions.exchangeRelations_toSphere hA.ignoresFraming
      (fun S q => hA.factorsThroughSymmetricGroups S.toSphere q)
      (fun S m j => deathMap_comp_birthMap (T := S) hA hx (Nat.zero_le (m j)) rfl)
      (fun S _ _ hm => exchange_braid_of_hasLikeBound
        (fun S q => hA.factorsThroughSymmetricGroups S.toSphere q) hlike hA S hm) T₀) T

end Lasagna.Theory.IsKhRTwo

end
