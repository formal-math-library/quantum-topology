/-
Maxima and minima doubled.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Basic
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Values
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree

/-!
# Maxima and minima doubled

Two parallel maxima have the value `χ` of an associator.  Two parallel minima, with one `ν` each,
have the value of one minimum with its `ν` cabled, times the inverse of `χ`: this is the doubling
identity for the zigzag.

## Main definitions and results

* `FiniteTypeFoundations.oneCap`, `oneCup`, `capPair`, `cupPair`: the diagrams.
* `FiniteTypeFoundations.compositeValue_capPair`, `compositeValue_cupPair`: their values.
* `FiniteTypeFoundations.nu_mul_foldPhi`: the doubling identity with `ν`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue)
open Kontsevich (Level)
open Relations

/-- The word `(x y) (z w)`. -/
abbrev twoPairs (x y z w : Bool) : NonAssocWord Bool := .of x * .of y * (.of z * .of w)

/-- A maximum, its left leg directed upwards where `a` is `true`. -/
def oneCap (a : Bool) : QTangleDecomposition (Fin 1) where
  levels := [⟨.cap (.of ()) 0 (hi := by decide), 1, .of a * .of (!a), rfl, rfl,
    by cases a <;> decide⟩]
  top := 1
  bottom := .of a * .of (!a)
  joins := rfl
  closed := fun _ => false
  walk := fun _ => along (!a) [(1, 0), (1, 1)]
  walk_nodup := by cases a <;> decide
  covers := by cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A minimum, its left leg directed upwards where `a` is `true`. -/
def oneCup (a : Bool) : QTangleDecomposition (Fin 1) where
  levels := [⟨.cup (.of ()) 0 (hi := by decide), .of a * .of (!a), 1, rfl, rfl,
    by cases a <;> decide⟩]
  top := .of a * .of (!a)
  bottom := 1
  joins := rfl
  closed := fun _ => false
  walk := fun _ => along a [(0, 0), (0, 1)]
  walk_nodup := by cases a <;> decide
  covers := by cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Two parallel maxima.  The brackets are moved in the order in which the strand runs. -/
def capPair (a : Bool) : QTangleDecomposition (Fin 2) where
  levels := match a with
    | true =>
      [⟨.cap (.of ()) 0 (hi := by decide), 1, .of true * .of false, rfl, rfl, by decide⟩,
        ⟨.cap (.of () * .of () * .of ()) 1 (hi := by decide), .of true * .of false,
          .of true * (.of true * .of false) * .of false, rfl, rfl, by decide⟩,
        ⟨.move false (.of () * .of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide),
          .of true * (.of true * .of false) * .of false,
          .of true * .of true * .of false * .of false, rfl, rfl, by decide⟩,
        ⟨.move true (.of ()) 0 (.of () * .of ()) (.of ()) (.of ()) (hi := by decide),
          .of true * .of true * .of false * .of false, twoPairs true true false false, rfl, rfl,
          by decide⟩]
    | false =>
      [⟨.cap (.of ()) 0 (hi := by decide), 1, .of false * .of true, rfl, rfl, by decide⟩,
        ⟨.cap (.of () * (.of () * .of ())) 1 (hi := by decide), .of false * .of true,
          .of false * (.of false * .of true * .of true), rfl, rfl, by decide⟩,
        ⟨.move true (.of () * .of ()) 1 (.of ()) (.of ()) (.of ()) (hi := by decide),
          .of false * (.of false * .of true * .of true),
          .of false * (.of false * (.of true * .of true)), rfl, rfl, by decide⟩,
        ⟨.move false (.of ()) 0 (.of ()) (.of ()) (.of () * .of ()) (hi := by decide),
          .of false * (.of false * (.of true * .of true)), twoPairs false false true true, rfl, rfl,
          by decide⟩]
  top := 1
  bottom := twoPairs a a (!a) (!a)
  joins := by cases a <;> rfl
  closed := fun _ => false
  walk := ![along (!a) [(4, 0), (3, 0), (2, 0), (1, 0), (1, 1), (2, 3), (3, 3), (4, 3)],
    along (!a) [(4, 1), (3, 1), (2, 1), (2, 2), (3, 2), (4, 2)]]
  walk_nodup := by cases a <;> decide
  covers := by cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Two parallel minima.  The brackets are moved in the order in which the strand runs. -/
def cupPair (a : Bool) : QTangleDecomposition (Fin 2) where
  levels := match a with
    | true =>
      [⟨.move true (.of ()) 0 (.of ()) (.of ()) (.of () * .of ()) (hi := by decide),
          twoPairs true true false false, .of true * (.of true * (.of false * .of false)), rfl, rfl,
          by decide⟩,
        ⟨.move false (.of () * .of ()) 1 (.of ()) (.of ()) (.of ()) (hi := by decide),
          .of true * (.of true * (.of false * .of false)),
          .of true * (.of true * .of false * .of false), rfl, rfl, by decide⟩,
        ⟨.cup (.of () * (.of () * .of ())) 1 (hi := by decide),
          .of true * (.of true * .of false * .of false), .of true * .of false, rfl, rfl,
          by decide⟩,
        ⟨.cup (.of ()) 0 (hi := by decide), .of true * .of false, 1, rfl, rfl, by decide⟩]
    | false =>
      [⟨.move false (.of ()) 0 (.of () * .of ()) (.of ()) (.of ()) (hi := by decide),
          twoPairs false false true true, .of false * .of false * .of true * .of true, rfl, rfl,
          by decide⟩,
        ⟨.move true (.of () * .of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide),
          .of false * .of false * .of true * .of true,
          .of false * (.of false * .of true) * .of true, rfl, rfl, by decide⟩,
        ⟨.cup (.of () * .of () * .of ()) 1 (hi := by decide),
          .of false * (.of false * .of true) * .of true, .of false * .of true, rfl, rfl,
          by decide⟩,
        ⟨.cup (.of ()) 0 (hi := by decide), .of false * .of true, 1, rfl, rfl, by decide⟩]
  top := twoPairs a a (!a) (!a)
  bottom := 1
  joins := by cases a <;> rfl
  closed := fun _ => false
  walk := ![along a [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (2, 3), (1, 3), (0, 3)],
    along a [(0, 1), (1, 1), (2, 1), (2, 2), (1, 2), (0, 2)]]
  walk_nodup := by cases a <;> decide
  covers := by cases a <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> decide
  walk_arc := by cases a <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The inverse of an associator is the associator with its strands in the opposite order. -/
theorem pull_inverse (h : IsAssociator R Φ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (f g : κ → Option (Fin 3)) (hfg : ∀ c, (f c).bind ![some 2, some 1, some 0] = g c) :
    pull R f (Ring.inverse Φ) = pull R g Φ := by
  rw [inverse_eq_unit h, ← pullU_skew h]
  exact congrArg Units.val (pullU_pullU_eq R _ f g hfg h.unit)

/-- The value of two parallel maxima. -/
theorem compositeValue_capPair (h : IsAssociator R Φ) (a : Bool) :
    (capPair a).compositeValue Φ = foldChi Φ := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[], [0, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]] :
    List (List (Fin 4))) := ⟨_, rfl⟩
  cases a
  · have ht : (capPair false).IsThreading t ![(0, 1), (1, 1), (1, 0), (0, 0)]
        ![true, true, false, false] := by
      subst ht0
      exact ⟨by decide, by decide, by decide, by decide⟩
    rw [ht.compositeValue_eq (by decide) Φ,
      show foldChi Φ = pull R ![some 1, some 0] (foldChi Φ) from
        (congrArg Units.val (pullU_turnUnit h)).symm, foldChi,
      CompletedChordAlgebra.pull_glue_of_injective (e := ![(1 : Fin 2), 0]) (by decide) (by decide)]
    refine congrArg₂ (fun p x => glue R p _ x) (by decide) ?_
    subst ht0
    refine (show _ = pull R _ 1 * (pull R _ 1 * (pull R _ _ * (pull R _ _ * 1))) from rfl).trans ?_
    rw [map_one, map_one, one_mul, one_mul, mul_one]
    exact congrArg₂ (· * ·) ((pull_value_move Φ _ ![none, some 0, some 1, some 2] (by decide)).trans
      (pull_inverse h _ _ (by decide))) (pull_value_move Φ _ _ (by decide))
  · have ht : (capPair true).IsThreading t ![(0, 0), (1, 0), (1, 1), (0, 1)]
        ![false, false, true, true] := by
      subst ht0
      exact ⟨by decide, by decide, by decide, by decide⟩
    rw [ht.compositeValue_eq (by decide) Φ, foldChi_eq, foldG_symm h, foldG]
    refine congrArg _ ?_
    subst ht0
    refine (show _ = pull R _ 1 * (pull R _ 1 * (pull R _ _ * (pull R _ _ * 1))) from rfl).trans ?_
    rw [map_one, map_one, one_mul, one_mul, mul_one]
    exact congrArg₂ (· * ·) (pull_value_move Φ _ _ (by decide))
      ((pull_value_move Φ _ ![some 0, some 0, some 1, some 2] (by decide)).trans
        (pull_inverse h _ _ (by decide)))

omit [Algebra ℚ R] in
/-- The powers of a series on the two strands over a single one. -/
theorem fibreTwist_two {χ : (CompletedChordAlgebra R (Fin 2))ˣ}
    (hχ : pullU R ![some 1, some 0] χ = χ) (k : ℤ) :
    CompletedChordAlgebra.fibreTwist χ (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => k) = χ ^ k := by
  rw [show (fun _ : Fin 1 => k) = Pi.single 0 k from funext fun x => by
      rw [Subsingleton.elim x 0, Pi.single_eq_same],
    CompletedChordAlgebra.fibreTwist_single,
    CompletedChordAlgebra.fibrePowers_eq hχ (a := 0) (b := 1) ⟨by decide, by decide⟩]
  refine Units.ext ?_
  show pull R _ _ = _
  rw [show CompletedChordAlgebra.pairPlace (0 : Fin 2) 1 = some by decide,
    CompletedChordAlgebra.pull_some]
  rfl

/-- The value of two parallel minima. -/
theorem compositeValue_cupPair (h : IsAssociator R Φ) (a : Bool) :
    (cupPair a).compositeValue Φ = foldPhi Φ := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 3], []] :
    List (List (Fin 4))) := ⟨_, rfl⟩
  cases a
  · have ht : (cupPair false).IsThreading t ![(0, 0), (1, 0), (1, 1), (0, 1)]
        ![true, true, false, false] := by
      subst ht0
      exact ⟨by decide, by decide, by decide, by decide⟩
    rw [ht.compositeValue_eq (by decide) Φ]
    have e : (List.ofFn fun j => pull R ((cupPair false).threadPlace t j)
        ((cupPair false).levels[j].shape.value Φ)).prod =
          pull R ![some 3, some 2, some 1, some 0] (pull R ![some 2, some 1, some 0, some 0] Φ *
            pull R ![none, some 0, some 1, some 2] Φ) := by
      subst ht0
      refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ 1 * (pull R _ 1 * 1)))
        from rfl).trans ?_
      rw [map_one, map_one, mul_one, mul_one, mul_one, map_mul, CompletedChordAlgebra.pull_pull,
        CompletedChordAlgebra.pull_pull]
      exact congrArg₂ (· * ·) (pull_value_move Φ _ _ (by decide))
        ((pull_value_move Φ _ ![some 0, some 1, some 2, none] (by decide)).trans
          (pull_inverse h _ _ (by decide)))
    rw [e, CompletedChordAlgebra.glue_pull_of_injective (e := ![(3 : Fin 4), 2, 1, 0]) (by decide)
      (by decide), foldPhi]
    exact congrArg₂ (fun p r => glue R p r _) (by decide) (by decide)
  · have ht : (cupPair true).IsThreading t ![(0, 1), (1, 1), (1, 0), (0, 0)]
        ![false, false, true, true] := by
      subst ht0
      exact ⟨by decide, by decide, by decide, by decide⟩
    rw [ht.compositeValue_eq (by decide) Φ, foldPhi]
    refine congrArg _ ?_
    subst ht0
    refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ 1 * (pull R _ 1 * 1))) from rfl).trans ?_
    rw [map_one, map_one, mul_one, mul_one, mul_one]
    exact congrArg₂ (· * ·)
      ((pull_value_move Φ _ ![some 0, some 1, some 2, some 2] (by decide)).trans
        (pull_inverse h _ _ (by decide))) (pull_value_move Φ _ _ (by decide))

omit [Algebra ℚ R] in
/-- Turning the strands of an associator exchanges the folds of maxima and minima. -/
theorem foldPhi_turned : foldPhi (turned Φ) = pull R ![some 1, some 0] (foldChi Φ) := by
  unfold foldPhi foldChi
  rw [pull_turned _ ![some 0, some 1, some 2, some 2] (by decide),
    pull_turned _ ![none, some 2, some 1, some 0] (by decide),
    ← CompletedChordAlgebra.glue_turnAll_mul,
    CompletedChordAlgebra.pull_glue_of_injective (e := ![(1 : Fin 2), 0]) (by decide) (by decide)]
  refine (CompletedChordAlgebra.glue_glue R (fun _ _ h => (Prod.mk.inj h).1) (by decide) _ _
    (q := ![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)]) (t := ![true, true, false, false])
    (by decide) (by decide) (by decide) (by decide) _).trans ?_
  exact congrArg (fun p => glue R p _ _) (by decide)

omit [Algebra ℚ R] in
theorem foldChi_turned : foldChi (turned Φ) = pull R ![some 1, some 0] (foldPhi Φ) := by
  unfold foldPhi foldChi
  rw [pull_turned _ ![none, some 0, some 1, some 2] (by decide),
    pull_turned _ ![some 2, some 1, some 0, some 0] (by decide),
    ← CompletedChordAlgebra.glue_turnAll_mul,
    CompletedChordAlgebra.pull_glue_of_injective (e := ![(1 : Fin 2), 0]) (by decide) (by decide)]
  refine (CompletedChordAlgebra.glue_glue R (fun _ _ h => (Prod.mk.inj h).1) (by decide) _ _
    (q := ![((1 : Fin 2), 1), (0, 1), (0, 0), (1, 0)]) (t := ![false, false, true, true])
    (by decide) (by decide) (by decide) (by decide) _).trans ?_
  exact congrArg (fun p => glue R p _ _) (by decide)

/-- The strand with one minimum and one maximum has the zigzag of the turned associator. -/
theorem compositeValue_zigzag_turned (h : IsAssociator R Φ) :
    QTangleDecomposition.zigzag.compositeValue Φ = StrandChord.zigzag R (turned Φ) := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[0], [0, 1, 2], [0, 1, 2], [2]] : List (List (Fin 3))) :=
    ⟨_, rfl⟩
  have ht : (zig false).IsThreading t ![(0, 0), (0, 1), (0, 2)] ![true, false, true] := by
    subst ht0
    exact ⟨by decide, by decide, by decide, by decide⟩
  refine (ht.compositeValue_eq (by decide) Φ).trans ?_
  have e : (List.ofFn fun j => pull R ((zig false).threadPlace t j)
      ((zig false).levels[j].shape.value Φ)).prod = Φ := by
    subst ht0
    refine (show _ = pull R _ 1 * (pull R _ _ * (pull R _ 1 * 1)) from rfl).trans ?_
    rw [map_one, map_one, one_mul, mul_one, mul_one]
    exact (pull_value_move Φ _ ![some 0, some 1, some 2] (by decide)).trans (pull_three (by decide))
  rw [e, ← glue_turnAll_zigzag (isAssociator_turned h) (turn_eq_inverse h)]
  exact (CompletedChordAlgebra.glue_glue R (by decide) (fun _ _ h => (Prod.mk.inj h).1) _ _
    (by decide) (fun _ => Subsingleton.elim _ _) (by decide) (by decide) Φ).symm

/-- **Two parallel minima**, with one `ν` each, are one minimum with its `ν` cabled. -/
theorem nu_mul_foldPhi (h : IsAssociator R Φ) :
    pull R (singleStrand 0) (nu Φ) * pull R (singleStrand 1) (nu Φ) * foldPhi Φ =
      (turnUnit h)⁻¹.val * pull R (fun _ => some 0) (nu Φ) := by
  have hu := GradedCompletion.isUnit_of_component_zero_eq_one _
    (QTangleDecomposition.component_zero_compositeValue .zigzag Φ h.component_zero)
  have hz := Ring.mul_inverse_cancel _ hu
  have hz' := Ring.inverse_mul_cancel _ hu
  rw [← nu_eq] at hz hz'
  have hp : ∀ x : CompletedChordAlgebra R (Fin 2), pull R ![some 1, some 0]
      (pull R ![some 1, some 0] x) = x := fun x => by
    rw [CompletedChordAlgebra.pull_pull]
    exact (congrArg (fun f => pull R f x) (by decide)).trans (CompletedChordAlgebra.pull_some R x)
  have e := congrArg (pull R ![some 1, some 0]) (foldPhi_mul_foldChi (isAssociator_turned h))
  rw [← compositeValue_zigzag_turned h, foldPhi_turned, foldChi_turned, map_mul, map_mul, map_mul,
    hp, hp, CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull,
    CompletedChordAlgebra.pull_pull,
    show (fun c => (![some 1, some 0] c : Option (Fin 2)).bind ![some 0, some 0]) =
      fun _ => some (0 : Fin 1) by decide,
    show (fun c => (![some 1, some 0] c : Option (Fin 2)).bind ![some 0, none]) =
      singleStrand 1 by decide,
    show (fun c => (![some 1, some 0] c : Option (Fin 2)).bind ![none, some 0]) =
      singleStrand 0 by decide] at e
  have c := fun (i : Fin 2) => QTangleDecomposition.commute_completed_pull_single i (nu Φ)
  have h0 := congrArg (pull R (singleStrand (0 : Fin 2))) hz'
  have h1 := congrArg (pull R (singleStrand (1 : Fin 2))) hz'
  have h2 := congrArg (pull R fun _ : Fin 2 => some (0 : Fin 1)) hz
  rw [map_mul, map_one] at h0 h1 h2
  rw [Units.eq_inv_mul_iff_mul_eq]
  show foldChi Φ * _ = _
  calc _ = pull R (singleStrand 0) (nu Φ) * (pull R (singleStrand 1) (nu Φ) *
        (foldChi Φ * foldPhi Φ)) := by
        rw [mul_assoc, ← mul_assoc (foldChi Φ), ← (c 0 (foldChi Φ)).eq, mul_assoc,
          ← mul_assoc (foldChi Φ), ← (c 1 (foldChi Φ)).eq, mul_assoc]
    _ = _ := by
        rw [← mul_one (foldChi Φ * foldPhi Φ), ← h2, ← mul_assoc (foldChi Φ * foldPhi Φ), e,
          ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (pull R (singleStrand 0) (nu Φ)), h1,
          mul_one, h0, one_mul]

/-- The value of a diagram with two components. -/
theorem withNu_two (D : QTangleDecomposition (Fin 2)) (n : Fin 2 → ℕ) : D.withNu Φ n =
    pull R (singleStrand 0) (nu Φ ^ n 0) * pull R (singleStrand 1) (nu Φ ^ n 1) *
      D.compositeValue Φ := by
  have hp : (Finset.univ : Finset (Fin 2)).toList.Perm [0, 1] :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).2 fun x => by
      fin_cases x <;> simp
  refine congrArg (· * _) (((hp.map _).prod_eq' (List.pairwise_map.2 ?_)).trans ?_)
  · exact List.pairwise_of_forall fun x _ =>
      QTangleDecomposition.commute_completed_pull_single x _ _
  · rw [List.map_cons, List.map_singleton, List.prod_pair]
    rfl

end FiniteTypeFoundations

end
