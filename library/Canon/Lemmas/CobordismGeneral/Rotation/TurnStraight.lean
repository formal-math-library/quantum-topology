import Canon.Lemmas.CobordismGeneral.Rotation.StraightArc
import Canon.Lemmas.CobordismGeneral.Rotation.TurnLoop

/-!
# Turned points as straight arcs

The open unit cube is the thickened straight arc whose height is the parameter.  So a point turned
by the angle that mixes given values is the simplex of straight arcs mixing the lines with these
constant angles, and the full turn is homotopic to the edge of straight arcs whose angles run from
`-2π` to `0`.

## Main results

* `CobordismGeneral.Rotation.straightTuple_line`: lines with constant angles give turned points.
* `CobordismGeneral.Rotation.straightTuple_line_edge`: the edge of the two lines is the mixed turn.
* `CobordismGeneral.Rotation.straightTuple_line_vertex`: a line without turn gives the point.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Bundle

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r l : ℕ}

/-- Mixing unit intervals gives unit intervals. -/
theorem mixIntervals_unitFamily (l : ℕ) :
    (mixIntervals fun _ : Fin (l + 1) => IntSimplex.unitFamily 0 0) =
      IntSimplex.unitFamily 0 l := by
  refine IntSimplex.ext ?_ ?_ <;> funext j s
  · exact mix_const s 0
  · exact mix_const s 1

/-- Mixing lines at the origin of slope one gives the height of the parameter. -/
theorem straightFamily_line_height {k : Fin (n + 2) → ℕ} {I : ∀ i, IntSimplex (k i) l}
    (h : HasBoundedCuts I) (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    (fun b => (straightFamily (fun i => StraightArc.line (0 : Fin r → ℝ) one_pos 0
      (ContinuousMap.const ℝ (c i))) I h).height (b, s.1)) = fun b => b :=
  funext fun b => by
    show mix s.1 (fun _ => 1 * b + 0) = b
    rw [mix_const, one_mul, add_zero]

/-- Mixing lines at the origin gives the origin. -/
theorem straightFamily_line_pos {k : Fin (n + 2) → ℕ} {I : ∀ i, IntSimplex (k i) l}
    (h : HasBoundedCuts I) (c : Fin (l + 1) → ℝ) (b : ℝ) (x : Fin (l + 1) → ℝ) :
    (straightFamily (fun i => StraightArc.line (0 : Fin r → ℝ) one_pos 0
      (ContinuousMap.const ℝ (c i))) I h).pos (b, x) = 0 :=
  funext fun _ => by
    show mix x (fun _ => (0 : ℝ)) = 0
    simp [mix]

/-- Lines at the origin with height the parameter and constant angles, mixed over the unit
intervals, are the point turned by the mixed angle. -/
theorem straightTuple_line (r : ℕ) (c : Fin (l + 1) → ℝ) :
    (straightTuple (fun i => StraightArc.line (0 : Fin r → ℝ) one_pos 0
        (ContinuousMap.const ℝ (c i)))
        (fun _ (_ : Fin (n + 2)) => IntSimplex.unitFamily 0 0) :
      (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))) _⦋l⦌) =
      turnedPoint n (mixAngle c) := by
  have hI := mixIntervals_unitFamily l
  refine Subtype.ext (Prod.ext (funext fun _ => hI) (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  ext z
  refine Iff.trans ?_ (mem_turnedPoint (mixAngle c) z).symm
  set A := straightFamily (fun i => StraightArc.line (0 : Fin r → ℝ) one_pos 0
    (ContinuousMap.const ℝ (c i))) _ (hasBoundedCuts_mix
      fun _ (_ : Fin (n + 2)) => IntSimplex.unitFamily 0 0)
  have hheight : ∀ s : ExtSimplex l, (fun b => A.height (b, s.1)) = fun b => b :=
    straightFamily_line_height _ c
  have hpos : ∀ (b : ℝ) (x : Fin (l + 1) → ℝ), A.pos (b, x) = 0 := straightFamily_line_pos _ c
  have hzero : extendZero r (0 : Fin r → ℝ) = 0 := by
    funext i
    simp [extendZero]
  constructor
  · rintro ⟨a, -, t, w, s, τ, hbox, ht, hw, rfl⟩
    rw [hheight, deriv_id'', mul_one] at hw
    refine ⟨?_, fun i => ?_, ?_, ?_⟩
    · show extendZero r (A.pos (a, s.1)) = 0
      rw [hpos, hzero]
    · have h := hbox i
      exact ⟨lt_of_eq_of_lt (mix_const s 0).symm h.1, lt_of_lt_of_eq h.2 (mix_const s 1)⟩
    · show extendZero r (τ • deriv (fun b => A.pos (b, s.1)) a) = 0
      simp [hpos, hzero]
    · rw [← hw, Function.update_eq_self]
      rfl
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨⟨⟨v, t, s⟩, ⟨u, w⟩⟩, e⟩ := z
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    refine ⟨t 0, Set.mem_univ _, t, w, s, w 0, fun i => ?_, ?_, ?_, ?_⟩
    · show (mixIntervals fun _ : Fin (l + 1) => IntSimplex.unitFamily 0 0).a 0 s < t i ∧
        t i < (mixIntervals fun _ : Fin (l + 1) => IntSimplex.unitFamily 0 0).b (Fin.last 0) s
      rw [hI]
      exact h2 i
    · exact (congrFun (hheight s) (t 0)).symm
    · rw [hheight, deriv_id'', mul_one]
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · show 0 = extendZero r (A.pos (t 0, s.1))
        rw [hpos, hzero]
      · show 0 = extendZero r (w 0 • deriv (fun b => A.pos (b, s.1)) (t 0))
        simp [hpos, hzero]
      · rw [Function.update_eq_self]
        rfl

/-- The edge of the lines with the angles `-2π` and `0` is the mixed turn. -/
theorem straightTuple_line_edge (n r : ℕ) :
    (straightTuple (fun i => StraightArc.line (0 : Fin r → ℝ) one_pos 0
        (ContinuousMap.const ℝ (![-(2 * Real.pi), 0] i)))
        (fun _ (_ : Fin (n + 2)) => IntSimplex.unitFamily 0 0) :
      (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))) _⦋1⦌) =
      (mixedTurn n).edge :=
  straightTuple_line r _

/-- A line whose angle turns nothing gives the point. -/
theorem straightTuple_line_vertex (n r : ℕ) {θ : ℝ} (h : planeRotation n θ = 1) :
    (straightTuple (fun _ : Fin 1 => StraightArc.line (0 : Fin r → ℝ) one_pos 0
        (ContinuousMap.const ℝ θ))
        (fun _ (_ : Fin (n + 2)) => IntSimplex.unitFamily 0 0) :
      (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))) _⦋0⦌) =
      PBordFrGamma.point (n + 2) :=
  (straightTuple_line r fun _ => θ).trans (turnedPoint_of_rotation_eq_one fun s =>
    (congrArg (planeRotation n) (mix_zero s fun _ => θ)).trans h)

end CobordismGeneral.Rotation

end
