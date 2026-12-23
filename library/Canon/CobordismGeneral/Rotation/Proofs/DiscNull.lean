import Canon.CobordismGeneral.Rotation.Proofs.Kink
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.CobordismGeneral.Rotation.Levels

/-!
# The circle framed by the plane has the sign of the empty manifold

The disc is a square of which one side is the circle and the three other sides are empty, and the
circle cut through its middle is a composable pair.  So in every sign reading of the framed
bordisms the signs of the two halves of the circle add up to the numbers of the two empty ends.

## Main definitions

* `CobordismGeneral.Rotation.sideEndHom n e`: the ends of a side of the disc.
* `CobordismGeneral.Rotation.emptyEnd n e`: the empty objects at the two ends of the circle.

## Main results

* `CobordismGeneral.Rotation.SignReading.cellSign_planeCircle`: the sign of the circle.
* `CobordismGeneral.Rotation.SignReading.cellSign_halves_cutCircle`: the signs of the halves.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle

noncomputable section

namespace CobordismGeneral.Rotation

variable (n : ℕ)

/-- The end of a side of the disc at the chosen interval of the second direction. -/
def sideEndHom (e : Fin 2) : levelObj (sideLevel n) ⟶ objectLevel n :=
  levelHom (Fin.cons (OrderHom.const _ (0 : Fin (0 + 1)))
    (Fin.cons (OrderHom.const _ e) fun _ => OrderHom.id))

/-- The empty object at the chosen end of the circle. -/
def emptyEnd (e : Fin 2) :
    (((PBordFrGamma (n + 2) (n + 2)).obj (0 : ℕ)).obj (objectLevel n)) _⦋0⦌ :=
  PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) 0
    (K := objectLevel n) (L := op ⦋0⦌)
    (fun i => (circleIntervals n i).reindex (endFace n e i))

namespace SignReading

variable {n} (R : SignReading (PBordFrGamma (n + 2) (n + 2)))

/-- In a sign reading the circle framed by the plane has the sign of the empty one. -/
theorem cellSign_planeCircle :
    R.cellSign (m := 1) (sourceHom n) (targetHom n)
        (planeCircle n : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (arrowLevel n)) _⦋0⦌)
        0 =
      R.unitDefect (emptyEnd n 0) + R.unitDefect (emptyEnd n 1) := by
  let E : (((PBordFrGamma (n + 2) (n + 2)).obj (0 : ℕ)).obj (levelObj (discLevel n))) _⦋0⦌ :=
    PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) 0
      (K := levelObj (discLevel n)) (L := op ⦋0⦌) (discIntervals n)
  have hempty : ∀ {k : Fin (n + 2) → ℕ} (g : ∀ i, Fin (k i + 1) →o Fin (discLevel n i + 1)),
      ((planeDisc n).reindex g).1.2 0 = ∅ →
      (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (levelHom g)).app (op ⦋0⦌) (planeDisc n) =
        ((((PBordFrGamma (n + 2) (n + 2)).map SegalGamma.fromZero).app (levelObj k))).app (op ⦋0⦌)
          ((((PBordFrGamma (n + 2) (n + 2)).obj (0 : ℕ)).map (levelHom g)).app (op ⦋0⦌) E) := by
    intro k g hg
    refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
    obtain rfl := Fin.fin_one_eq_zero β
    refine hg.trans (Eq.symm (Set.eq_empty_of_forall_notMem fun z hz => ?_))
    obtain ⟨γ, -⟩ := Set.mem_iUnion.1 hz
    exact γ.elim0
  have sq : ∀ e e' : Fin 2, levelHom (secondEnd n e) ≫ levelHom (endFace n e') =
      levelHom (firstEnd n e') ≫ sideEndHom n e := fun e e' => by
    rw [sideEndHom, levelHom_comp, levelHom_comp]
    congr 1
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;>
    · ext x
      rfl
  have key := R.cellSign_boundary (levelHom (secondEnd n 1)) (levelHom (secondEnd n 0))
    (levelHom (firstEnd n 0)) (levelHom (firstEnd n 1)) (sourceHom n) (targetHom n)
    (sideEndHom n 1) (sideEndHom n 0) (sq 1 0) (sq 1 1) (sq 0 0) (sq 0 1)
    (planeDisc n) E (hempty _ (planeDisc_secondEnd_zero n)) (hempty _ (planeDisc_firstEnd n 0))
    (hempty _ (planeDisc_firstEnd n 1))
  have hE : ∀ e, (((PBordFrGamma (n + 2) (n + 2)).obj (0 : ℕ)).map
      (levelHom (secondEnd n 1) ≫ levelHom (endFace n e))).app (op ⦋0⦌) E = emptyEnd n e :=
    fun e => by
      refine Subtype.ext (Prod.ext ?_ (funext fun β => β.elim0))
      funext i
      exact congrArg (fun J => (J i).reindex (endFace n e i)) (discIntervals_secondEnd n)
  rw [sourceHom, targetHom, hE, hE] at key
  rw [sourceHom, targetHom, ← planeDisc_reindex n]
  exact key

/-- **The signs of the two halves of the circle add up to those of the two empty ends.** -/
theorem cellSign_halves_cutCircle :
    R.cellSign (m := 1) (sourceHom n) (targetHom n)
        ((((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (lowerHom n)).app (op ⦋0⦌)
          (cutCircle n)) 0 +
      R.cellSign (m := 1) (sourceHom n) (targetHom n)
        ((((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (upperHom n)).app (op ⦋0⦌)
          (cutCircle n)) 0 =
      R.unitDefect (emptyEnd n 0) + R.unitDefect (emptyEnd n 1) := by
  have e := congrFun (R.cellSign_triangle (m := 1) (upperHom n) (outerHom n) (lowerHom n)
    (sourceHom n) (targetHom n) (lowerHom_sourceHom n) (lowerHom_targetHom n)
    (upperHom_targetHom n) (cutCircle n)) 0
  refine e.symm.trans ?_
  rw [← R.cellSign_planeCircle, ← cutCircle_reindex n]
  rfl

end SignReading

end CobordismGeneral.Rotation

end
