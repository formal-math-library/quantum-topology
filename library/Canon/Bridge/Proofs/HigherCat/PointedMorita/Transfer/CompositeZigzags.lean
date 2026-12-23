import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeComposite
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsZigzags

/-!
# The zigzags beside a straight strand are composite

A zigzag beside a straight strand is a valid curve over two steps, the other indices being
constant, so its family is composite.

## Main results

* `HigherCat.Bridge.hasCompositeZigzags`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open DualsShapes

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ} (hn : 1 ≤ n)

/-- **The zigzags beside a straight strand are composite.** -/
theorem hasCompositeZigzags (f : ZeroAlgebra S n) : HasCompositeZigzags hn f := fun o =>
  Canon.Planar.isRelativeTensorComposite_curveFamily_of_two _ (isValid_zigzag o _ _)
    (planeConst n ⦋2⦌) (planeDirection hn) (𝟙 ⦋2⦌) (fun _ => rfl)
    (fun i hi => by
      obtain ⟨_ | l, hl⟩ := i
      · exact absurd rfl hi
      · exact Nat.zero_le _) f

end HigherCat.Bridge
