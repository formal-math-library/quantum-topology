import Canon.CobordismGeneral.Rotation.Proofs.StraightSigns
import Canon.Lemmas.CobordismGeneral.Rotation.KinkArcs
import Canon.Lemmas.CobordismGeneral.Rotation.KinkHalves

/-!
# The signs of the bands

The bands between the folds of the kink are straight: their parity is that of the point, and the
numbers of the two outer bands of the circle, which are the same band up to a translation by a
whole turn, differ by the sign of the full turn.

## Main results

* `CobordismGeneral.Rotation.parity_straightCell`: straight objects have the parity of the point.
* `CobordismGeneral.Rotation.straightSign_add_translate_turn`: a band and the same band one turn
  on.
* `CobordismGeneral.Rotation.firstBand_eq_straightCell`, `lastBand_eq_straightCell`: the moves
  of the outer bands are straight paths.
* `CobordismGeneral.Rotation.straightSign_circle_bands`: the two outer bands of the circle differ
  by the full turn.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r : ℕ} (R : SignReading (PBordFrGamma (n + 2) (n + 2)))

/-- A straight object has the parity of the point. -/
theorem parity_straightCell (X : StraightArc r) (J : VertexBox n (op (zeroIndex (n + 2)))) :
    R.parity (straightCell (fun _ : Fin 1 => X) fun _ => J) 0 =
      R.parity (PBordFrGamma.point (n + 2)) 0 := by
  have h := congrFun (R.parity_edge (straightCell ![baseLine r, X] ![unitBox n, J])) 0
  have e₁ : (fun j => ![baseLine r, X] ((1 : Fin 2).succAbove j)) = fun _ : Fin 1 => baseLine r :=
    funext fun j => by fin_cases j; rfl
  have e₀ : (fun j => ![baseLine r, X] ((0 : Fin 2).succAbove j)) = fun _ : Fin 1 => X :=
    funext fun j => by fin_cases j; rfl
  have f₁ : (fun j => ![unitBox n, J] ((1 : Fin 2).succAbove j)) = fun _ : Fin 1 => unitBox n :=
    funext fun j => by fin_cases j; rfl
  have f₀ : (fun j => ![unitBox n, J] ((0 : Fin 2).succAbove j)) = fun _ : Fin 1 => J :=
    funext fun j => by fin_cases j; rfl
  rw [δ_straightCell, δ_straightCell, e₁, e₀, f₁, f₀] at h
  rw [← h]
  exact congrArg (fun x => R.parity x 0) (straightTuple_line_vertex n r (planeRotation_zero n))

/-- A band and the band one turn further on have numbers that add to the sign of the full
turn. -/
theorem straightSign_add_translate_turn (X : StraightArc r)
    (J : VertexBox n (op (zeroIndex (n + 2)))) :
    straightSign R X J + straightSign R (X.translate (-(2 * Real.pi)) (-(2 * Real.pi))) J =
      R.val (fullTurnLoop n).edge 0 := by
  rw [straightSign_translate R X J _ _ fun θ => by
      rw [← planeRotation_add_two_pi n (θ + -(2 * Real.pi)), neg_add_cancel_right],
    ← val_fullTurnLoop R r, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The intervals of the bands over the point. -/
abbrev bandBox (n : ℕ) : VertexBox n (op (zeroIndex (n + 2))) := bandIntervals n 0

/-- The band over the first window at the weight `w`. -/
abbrev firstArc {w : ℝ} (hw : w ≤ 1) : StraightArc 2 := bandArc (m := 0) (Or.inl rfl) hw

/-- The band over the last window at the weight `w`. -/
abbrev lastArc {w : ℝ} (hw : w ≤ 1) : StraightArc 2 :=
  bandArc (m := 2 * Real.pi) (Or.inr rfl) hw

/-- The last band of the circle is the first one, one turn on. -/
theorem lastArc_one :
    lastArc le_rfl = (firstArc le_rfl).translate (-(2 * Real.pi)) (-(2 * Real.pi)) := by
  simp only [bandArc, StraightArc.translate, StraightArc.mk.injEq]
  refine ⟨funext fun a => ?_, funext fun a => ?_, ContinuousMap.ext fun a => ?_⟩
  · simp [arcPos, ← sub_eq_add_neg, Real.cos_sub_two_pi]
  · simp only [bandHeight, kinkMix, leftBend, rightBend, sub_self, zero_mul, add_zero,
      ← sub_eq_add_neg, Real.sin_sub_two_pi]
    ring_nf
  · simp [arcAngle]

/-- The two outer bands of the circle have numbers that add to the sign of the full turn. -/
theorem straightSign_circle_bands (J : VertexBox n (op (zeroIndex (n + 2)))) :
    straightSign R (firstArc le_rfl) J + straightSign R (lastArc le_rfl) J =
      R.val (fullTurnLoop n).edge 0 := by
  rw [lastArc_one]
  exact straightSign_add_translate_turn R _ J

/-- The intervals of the bands over the path are the constant mixture of those over the point. -/
theorem bandIntervals_eq_mix (n : ℕ) :
    bandIntervals n 1 = fun d => mixIntervals fun j => ![bandBox n, bandBox n] j d := by
  have hJ : ∀ j : Fin 2, ![bandBox n, bandBox n] j = bandBox n := fun j => by fin_cases j <;> rfl
  funext d
  refine Fin.cases ?_ (fun e => ?_) d <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
    simp only [mixIntervals, hJ] <;> exact (mix_const s _).symm

/-- The weight of the last vertex mixes zero and one. -/
theorem ofVertex_eq_mix (s : ExtSimplex 1) :
    (FoldWeight.ofVertex (1 : Fin 2)).toFun s.1 = mix s.1 ![0, 1] := by
  rw [mix_two, mul_zero, mul_one, zero_add]
  rfl

/-- The two weights zero and one are at most one. -/
theorem weights_le_one (j : Fin 2) : ![(0 : ℝ), 1] j ≤ 1 := by
  fin_cases j <;> simp

/-- The move of the first band is the straight path between its ends. -/
theorem firstBand_eq_straightCell :
    ArcFamily.tuple (fun _ : Fin 1 => band n (FoldWeight.ofVertex (1 : Fin 2)) 0)
        (ArcFamily.areDisjoint_of_subsingleton _) =
      straightCell ![firstArc zero_le_one, firstArc le_rfl] ![bandBox n, bandBox n] := by
  have hD : ![firstArc zero_le_one, firstArc le_rfl] = fun j => firstArc (weights_le_one j) :=
    funext fun j => by fin_cases j <;> rfl
  rw [hD]
  exact (ArcFamily.tuple_congr _ (ArcFamily.areDisjoint_of_subsingleton _) fun _ =>
    band_zero_graph_eq_straight _ weights_le_one ofVertex_eq_mix).trans
      (tuple_straightFamily_congr _ (bandIntervals_eq_mix n) _ _)

/-- The move of the last band is the straight path between its ends. -/
theorem lastBand_eq_straightCell :
    ArcFamily.tuple (fun _ : Fin 1 => band n (FoldWeight.ofVertex (1 : Fin 2)) 2)
        (ArcFamily.areDisjoint_of_subsingleton _) =
      straightCell ![lastArc zero_le_one, lastArc le_rfl] ![bandBox n, bandBox n] := by
  have hD : ![lastArc zero_le_one, lastArc le_rfl] = fun j => lastArc (weights_le_one j) :=
    funext fun j => by fin_cases j <;> rfl
  rw [hD]
  exact (ArcFamily.tuple_congr _ (ArcFamily.areDisjoint_of_subsingleton _) fun _ =>
    band_two_graph_eq_straight _ weights_le_one ofVertex_eq_mix).trans
      (tuple_straightFamily_congr _ (bandIntervals_eq_mix n) _ _)

end CobordismGeneral.Rotation

end
