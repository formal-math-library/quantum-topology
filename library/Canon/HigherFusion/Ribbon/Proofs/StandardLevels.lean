import Canon.HigherFusion.Ribbon.Proofs.RestedLevels
import Canon.Lemmas.HigherFusion.Ribbon.ContainingIntervals
import Canon.Lemmas.HigherFusion.Ribbon.StandardReading

/-!
# The values of the diagram of tangles at standard cells are the levels of the space of tangles

The intervals of the boxes form a contractible space of choices: the families of tangles with the
standard intervals are all families of a level up to homotopy.

## Main results

* `HigherFusion.OrientedTang.onCells.isWeakEquivalence_reading`
-/

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- **The choice of the intervals does not matter**: reading the diagram of oriented framed tangles
at the standard cell of a multi-index in the space of these tangles is a weak equivalence onto the
level of that multi-index. -/
theorem OrientedTang.onCells.isWeakEquivalence_reading (k : Fin 3 → SimplexCategory) :
    HigherCat.IsWeakEquivalence (OrientedTang.onCells.reading k) := by
  let v (i : Fin 3) : IntSimplex (k i).len 0 := HigherTangle.standardIntervals _ 0
  let f : OrientedTang.onCells.obj (op (Cell.standard fun i => (k i).len)) ⟶
      (orientedFixedIntervals (op k) v : SSet.{0}) :=
    SSet.Subcomplex.lift (OrientedTang.onCells.reading k) (by
      rintro L _ ⟨σ, rfl⟩
      exact σ.2.1 _ _ _)
  have hf : IsIso f := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun L => (isIso_iff_bijective _).2 ?_
    have key (σ : (orientedFixedIntervals (op k) v).obj L) :
        ∃! F, (OrientedTang.onCells.reading k).app L F = σ.1 :=
      (existsUnique_reading_eq_iff k _ σ.1).2 (congrFun σ.2)
    refine ⟨fun F F' h => ?_, fun σ => ?_⟩
    · exact (key (f.app L F')).unique (congrArg Subtype.val h) rfl
    · exact (key σ).exists.imp fun F h => Subtype.ext h
  exact (HigherCat.isWeakEquivalence_of_isIso f).comp
    (isWeakEquivalence_orientedFixedIntervals_ι fun _ => isSeparatedFamily_standardIntervals)

end HigherFusion
