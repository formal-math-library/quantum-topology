/-
The signs of the crossings of the cable of a code with a negative curl.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlCode

/-!
# Signs in the cable of a negative curl

A negative curl on a component of colour `m` adds `m ^ 2` negative crossings to the cable and no
positive one; the crossings that were there keep their signs and their levels.

## Main results

* `Diagram.PD.cableNumPositive_curlAt`, `Diagram.PD.cableNumNegative_curlAt`: the numbers of
  crossings of either sign.
-/

namespace Diagram

namespace PD

variable {P : PD} {o : P.Orientation}

/-- The number of crossings of a cable of the given sign, crossing by crossing of the code. -/
theorem card_filter_sign_cableTriple (m : P.Component → ℕ) (o : P.Orientation) (u : ℤ) :
    (Finset.univ.filter fun x : (P.cable m).Crossing =>
        P.sign o (P.cableTriple m x).1 = u).card =
      ∑ c : P.Crossing, if P.sign o c = u then P.strandMult m (c, 1) * P.strandMult m (c, 0)
        else 0 := by
  rw [Finset.card_filter]
  refine ((P.cableCode m).sum_comp fun z => if P.sign o z.1 = u then 1 else 0).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  split_ifs <;> simp

variable (t : P.Dart ⊕ Fin P.loops)

/-- A crossing of the code keeps its sign beside the curl. -/
theorem sign_curlAt_castSucc (ht : ∀ a, t = Sum.inl a → o.out a = true) (c : P.Crossing) :
    (P.curlAt t).sign (curlOrientation t o ht) c.castSucc = P.sign o c := by
  unfold sign oddOver
  rw [show ((c.castSucc, 0) : (P.curlAt t).Dart) = liftDart (c, 0) from rfl,
    show ((c.castSucc, 1) : (P.curlAt t).Dart) = liftDart (c, 1) from rfl,
    curlOrientation_out_liftDart, curlOrientation_out_liftDart, curlAt_isOver_liftDart]

/-- The curl is a negative crossing. -/
theorem sign_curlAt_last (ht : ∀ a, t = Sum.inl a → o.out a = true) :
    (P.curlAt t).sign (curlOrientation t o ht) (Fin.last P.numCrossings) = -1 := by
  unfold sign oddOver
  rw [curlOrientation_out_last, curlOrientation_out_last, curlAt_isOver_last]
  decide

/-- The strands through a crossing of the code keep their multiplicities. -/
theorem strandMult_curlAt_liftDart {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
    (d : P.Dart) :
    (P.curlAt t).strandMult (colourMult ((curlComponentEquiv t).trans e) n) (liftDart d) =
      P.strandMult (colourMult e n) d := by
  unfold strandMult colourMult
  rw [Equiv.trans_apply, curlComponentEquiv_componentOf, curlDartComponent_liftDart]

/-- The strands through the curl have the colour of its component. -/
theorem strandMult_curlAt_last {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (i : ZMod 4) :
    (P.curlAt t).strandMult (colourMult ((curlComponentEquiv t).trans e) n)
        (Fin.last P.numCrossings, i) = n (e (curlTarget t)) := by
  unfold strandMult colourMult
  rw [Equiv.trans_apply, curlComponentEquiv_componentOf, curlDartComponent_last]

/-- The crossings of either sign of the cable with a curl. -/
theorem card_filter_sign_cable_curlAt {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
    (ht : ∀ a, t = Sum.inl a → o.out a = true) (u : ℤ) :
    (Finset.univ.filter fun x : ((P.curlAt t).cable
        (colourMult ((curlComponentEquiv t).trans e) n)).Crossing =>
        (P.curlAt t).sign (curlOrientation t o ht)
          ((P.curlAt t).cableTriple _ x).1 = u).card =
      (Finset.univ.filter fun x : (P.cable (colourMult e n)).Crossing =>
        P.sign o (P.cableTriple (colourMult e n) x).1 = u).card +
      if u = -1 then n (e (curlTarget t)) * n (e (curlTarget t)) else 0 := by
  rw [card_filter_sign_cableTriple, card_filter_sign_cableTriple]
  show ∑ c : Fin (P.numCrossings + 1), _ = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [sign_curlAt_castSucc t ht, show ((c.castSucc, 1) : (P.curlAt t).Dart) = liftDart (c, 1)
      from rfl, show ((c.castSucc, 0) : (P.curlAt t).Dart) = liftDart (c, 0) from rfl,
      strandMult_curlAt_liftDart, strandMult_curlAt_liftDart]
  · rw [sign_curlAt_last t ht, strandMult_curlAt_last, strandMult_curlAt_last]
    exact if_congr eq_comm rfl rfl

/-- **No positive crossing is added** by a negative curl. -/
theorem cableNumPositive_curlAt {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
    (ht : ∀ a, t = Sum.inl a → o.out a = true) :
    cableNumPositive (P.curlAt t) (curlOrientation t o ht)
        (colourMult ((curlComponentEquiv t).trans e) n) =
      cableNumPositive P o (colourMult e n) :=
  (card_filter_sign_cable_curlAt t e n ht 1).trans (by simp [cableNumPositive])

/-- **The square of the colour** is the number of negative crossings that the curl adds. -/
theorem cableNumNegative_curlAt {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
    (ht : ∀ a, t = Sum.inl a → o.out a = true) :
    cableNumNegative (P.curlAt t) (curlOrientation t o ht)
        (colourMult ((curlComponentEquiv t).trans e) n) =
      cableNumNegative P o (colourMult e n) + n (e (curlTarget t)) * n (e (curlTarget t)) :=
  (card_filter_sign_cable_curlAt t e n ht (-1)).trans (by simp [cableNumNegative])

end PD

end Diagram
