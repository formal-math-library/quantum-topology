import Canon.AlgebraicGeometry.Group.MultiplicativeType
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Descent


universe u

noncomputable section

namespace MultiplicativeTypeFiniteType

open CategoryTheory AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct

theorem monoidFG_multiplicative_zmod (n : ℕ) : Monoid.FG (Multiplicative (ZMod n)) :=
  Monoid.fg_of_surjective (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n)))
    (ZMod.intCast_surjective (n := n))

theorem isAlgebraicGroup_of_isOfMultiplicativeType {K : Type u} [Field K]
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    (h : IsOfMultiplicativeType G) : IsAlgebraicGroup G := by
  obtain ⟨m, d, ⟨e⟩⟩ := h
  have hFG : ∀ i, Monoid.FG (Multiplicative (ZMod (d i))) :=
    fun i => monoidFG_multiplicative_zmod (d i)
  let c1 := CommAlgCat.corepresentableByBaseChange K (SeparableClosure K)
    (G ⋙ forget GrpCat).corepresentableBy
  let c2 := c1.ofIso (Functor.isoWhiskerRight e (forget GrpCat))
  let i := c2.uniqueUpToIso (diagonalizableGroupCorepresentableBy (SeparableClosure K) d)
  have h1 : Algebra.FiniteType (SeparableClosure K)
      (MonoidAlgebra (SeparableClosure K) (∀ i, Multiplicative (ZMod (d i)))) :=
    inferInstance
  have h2 : Algebra.FiniteType (SeparableClosure K)
      (SeparableClosure K ⊗[K] (G ⋙ forget GrpCat).coreprX) :=
    h1.equiv (CommAlgCat.algEquivOfIso i).symm
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat (T := SeparableClosure K)

end MultiplicativeTypeFiniteType
