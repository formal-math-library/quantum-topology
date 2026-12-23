/-
The counit of a coend algebra.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap

/-!
# The counit of a coend algebra

* `CategoryTheory.BraidedCategory.CoendAlgebra.IsCounit F ε`: the map of algebras `ε` from the
  coend algebra to the unit evaluates each pair `V* ⊗ V`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory.CoendAlgebra

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- `ε` is the counit of the coend algebra `F`: the map of algebras to the unit that is, on the
pair of every object `V` with a right dual, the evaluation `V* ⊗ V ⟶ 𝟙`.

See more: standard notion (the counit of the coend algebra of a braided category: the algebra map to the unit object induced by the evaluations of the dual pairs)
Convention: `V*` is the right dual, as in the coend algebra, and its evaluation is the one that comes with it. -/
def IsCounit (F : CoendAlgebra A) (ε : F.toMon ⟶ Mon.trivial A) : Prop :=
  ∀ (V : A) [HasRightDual V], F.ι V ≫ ε.hom = ε_ V (Vᘁ : A)

end CategoryTheory.BraidedCategory.CoendAlgebra
