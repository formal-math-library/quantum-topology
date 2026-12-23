import Canon.CobordismSingularities.SingularLinks.Statements
import Canon.Lemmas.CobordismSingularities.MarkedCircles

/-!
# Data whose links are themselves singular: proof

The witness is the datum of circles with one marked point each.
-/

namespace CobordismSingularities

/-- Proof of `CobordismSingularities.exists_singular_link`.

Route: the source gives the definition alone and cites no result.  The witness is
`markedCirclesDatum n r`: one label in each codimension, two points as link in codimension one
and, in codimension two, `r` circles each of which is the cone on the two points at one marked
point (`isLink_markedCirclesShape`).  Its marked points are counted by
`markedCirclesDatum_singular`, and its other two clauses are `markedCirclesDatum_regular` and
`markedCirclesDatum_point_link`. -/
theorem exists_singular_link_proved (n r : ℕ) (hr : 1 ≤ r) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.last 2)),
      (X.linkPoints (1 : Fin 2) x (0 : Fin 2)).Nonempty ∧
      (X.linkPoints (1 : Fin 2) x (1 : Fin 2)).encard = r ∧
      ∀ p ∈ X.linkPoints (1 : Fin 2) x (1 : Fin 2),
        (X.linkPoints (0 : Fin 2) p.2 (0 : Fin 1)).Nonempty := by
  refine ⟨markedCirclesDatum n r, PUnit.unit, (markedCirclesDatum_regular n r hr _).image _, ?_,
    fun p _ => (markedCirclesDatum_point_link n r p.2).image _⟩
  have himg := markedCirclesDatum_singular n r PUnit.unit
  have : Subsingleton ((markedCirclesDatum n r).Label
      ((1 : Fin 2).castLE (Nat.succ_le_succ (1 : Fin 2).isLt.le))) :=
    inferInstanceAs (Subsingleton PUnit)
  have hfst : Prod.fst '' (markedCirclesDatum n r).linkPoints (1 : Fin 2) PUnit.unit (1 : Fin 2) =
      (fun z => z.1.1.1) '' (markedCirclesDatum n r).link 1 PUnit.unit 1 :=
    Set.image_image _ _ _
  have hinj : Set.InjOn Prod.fst
      ((markedCirclesDatum n r).linkPoints (1 : Fin 2) PUnit.unit (1 : Fin 2)) :=
    fun p _ q _ h => Prod.ext h (Subsingleton.elim _ _)
  rw [← hinj.encard_image, hfst, himg,
    Set.InjOn.encard_image (Function.Injective.injOn fun c d h => ?_), ← Finset.coe_range,
    Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  have h2 := congrFun h 2
  simp [HigherBord.extendZero] at h2
  exact h2

end CobordismSingularities
