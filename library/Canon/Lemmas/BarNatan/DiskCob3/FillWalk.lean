/-
The curves of a wiring diagram of crossings some of which are smoothed.
-/
import Canon.Lemmas.BarNatan.DiskCob3.States

/-!
# Walks through the smoothed crossings of a wiring diagram

When some holes of a wiring diagram are filled with smoothings of crossings and the others stay
free, the arcs of the resulting diagram are found by going from hole to hole.

## Main definitions

* `BarNatan.ArcDiagram.IsFilling f K`: the diagrams `K i` are the smoothings of crossings that `f`
  prescribes, and radial at the free holes.
* `BarNatan.ArcDiagram.isFreeEnd`: the points at which a walk ends.

## Main results

* `BarNatan.ArcDiagram.IsFilling.fillEnd_subst_pair`: the arcs of the resulting diagram.
* `BarNatan.ArcDiagram.IsFilling.subst_loops`: no closed arcs arise when every walk ends.
* `BarNatan.ArcDiagram.IsFilling.subst_loops_ne_zero`: a closed arc arises when a walk is periodic.
-/

namespace BarNatan.ArcDiagram

variable {ι : Type} {k : ℕ} {κ : ι → Type}

/-- The points of the outer circle and of the free holes, at which a walk ends. -/
def isFreeEnd (f : ι → Option Bool) : ArcEnd ι (fun _ => 4) k → Bool :=
  Sum.elim (fun _ => true) fun y => (f y.1).isNone

/-- The marked points of the holes that stay free, as marked points of the diagram with all holes.
-/
def fillEnd (x : ArcEnd (Σ i, κ i) (fun _ => 4) k) : ArcEnd ι (fun _ => 4) k :=
  Sum.map id (fun y => ⟨y.1.1, y.2⟩) x

/-- The diagram `K i` is the smoothing `b` of a crossing if `f i = some b`, and it has one hole and
radial arcs if `f i = none`. -/
structure IsFilling (f : ι → Option Bool) (K : ∀ i, ArcDiagram (κ i) (fun _ => 4) 4) : Prop where
  subsingleton : ∀ i, Subsingleton (κ i)
  isEmpty : ∀ {i b}, f i = some b → IsEmpty (κ i)
  pair_some : ∀ {i b}, f i = some b → ∀ p, (K i).pair (Sum.inl p) = Sum.inl (smoothedDart b p)
  pair_none : ∀ {i}, f i = none → ∀ p, ∃ j, (K i).pair (Sum.inl p) = Sum.inr ⟨j, p⟩

variable {W : ArcDiagram ι (fun _ => 4) k} {K : ∀ i, ArcDiagram (κ i) (fun _ => 4) 4}
  {f : ι → Option Bool}

theorem iterate_fillStep_of_isFreeEnd {y : ArcEnd ι (fun _ => 4) k} (hy : isFreeEnd f y = true)
    (m : ℕ) : (W.fillStep f)^[m] y = y := by
  refine Function.iterate_fixed ?_ m
  rcases y with q | ⟨i, p⟩
  · rfl
  · rw [fillStep, Option.isNone_iff_eq_none.1 hy, Option.elim_none]

section

variable [DecidableEq ι] [∀ i, DecidableEq (κ i)]

theorem throughStep_substArc {y : SubstEnd ι (fun _ => 4) k κ fun _ _ => 4} (h : substSeam y ≠ y) :
    throughStep (substArc W K) substSeam y = substArc W K (substSeam y) := if_neg h

/-- At a free end the walk through the composite stops after one step. -/
theorem IsFilling.exists_fillEnd_eq (hK : IsFilling f K) {y : ArcEnd ι (fun _ => 4) k}
    (hy : isFreeEnd f y = true) : ∃ x : ArcEnd (Σ i, κ i) (fun _ => 4) k, fillEnd x = y ∧
      ∀ n, (throughStep (substArc W K) substSeam)^[n + 1] (Sum.inl y) = substIncl x := by
  rcases y with q | ⟨i, p⟩
  · exact ⟨Sum.inl q, rfl, fun n => iterate_throughStep_fixed rfl _⟩
  · obtain ⟨j, hj⟩ := hK.pair_none (Option.isNone_iff_eq_none.1 hy) p
    refine ⟨Sum.inr ⟨⟨i, j⟩, p⟩, rfl, fun n => ?_⟩
    have h1 : throughStep (substArc W K) substSeam (Sum.inl (Sum.inr ⟨i, p⟩)) =
        Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩ :=
      (throughStep_substArc (y := Sum.inl (Sum.inr ⟨i, p⟩)) Sum.inr_ne_inl).trans
        (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj)))
    rw [Function.iterate_succ_apply, h1]
    exact iterate_throughStep_fixed rfl n

/-- At a smoothed crossing the walk through the composite enters the hole. -/
theorem IsFilling.exists_throughStep_eq (hK : IsFilling f K) {y : ArcEnd ι (fun _ => 4) k}
    (hy : isFreeEnd f y = false) : ∃ i p, W.fillStep f y = W.pair (Sum.inr ⟨i, p⟩) ∧
      throughStep (substArc W K) substSeam (Sum.inl y) = Sum.inr ⟨i, Sum.inl p⟩ := by
  rcases y with q | ⟨i, p⟩
  · exact absurd hy Bool.true_eq_false_eq_False
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Option.isNone_eq_false_iff.1 hy)
    exact ⟨i, smoothedDart b p, by rw [fillStep, hb, Option.elim_some],
      (throughStep_substArc (y := Sum.inl (Sum.inr ⟨i, p⟩)) Sum.inr_ne_inl).trans
        (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (hK.pair_some hb p))))⟩

/-- At a smoothed crossing two steps through the composite are one step from hole to hole. -/
theorem IsFilling.iterate_two (hK : IsFilling f K) {y : ArcEnd ι (fun _ => 4) k}
    (hy : isFreeEnd f y = false) : (throughStep (substArc W K) substSeam)^[2] (Sum.inl y) =
      Sum.inl (W.fillStep f y) := by
  obtain ⟨i, p, h1, h2⟩ := hK.exists_throughStep_eq (W := W) hy
  rw [Function.iterate_succ_apply, h2, h1]
  exact throughStep_substArc (K := K) (y := Sum.inr ⟨i, Sum.inl p⟩) Sum.inl_ne_inr

/-- A walk from hole to hole that ends is a walk through the composite. -/
theorem IsFilling.exists_iterate_eq (hK : IsFilling f K) (m : ℕ) {y : ArcEnd ι (fun _ => 4) k}
    (hy : isFreeEnd f ((W.fillStep f)^[m] y) = true) :
    ∃ x : ArcEnd (Σ i, κ i) (fun _ => 4) k, fillEnd x = (W.fillStep f)^[m] y ∧
      ∀ n, (throughStep (substArc W K) substSeam)^[n + (2 * m + 1)] (Sum.inl y) = substIncl x := by
  induction m generalizing y with
  | zero => exact hK.exists_fillEnd_eq hy
  | succ m ih =>
    cases h : isFreeEnd f y
    · obtain ⟨x, hx, hx'⟩ := ih (y := W.fillStep f y) hy
      refine ⟨x, hx, fun n => ?_⟩
      rw [← hx' n, ← hK.iterate_two h, ← Function.iterate_add_apply]
      congr 1
    · obtain ⟨x, hx, hx'⟩ := hK.exists_fillEnd_eq (W := W) h
      exact ⟨x, hx.trans (iterate_fillStep_of_isFreeEnd h _).symm, fun n => hx' _⟩

end

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- **The arcs of a wiring diagram of crossings some of which are smoothed** are found by going from
hole to hole, if the walk ends after `m` steps. -/
theorem IsFilling.fillEnd_subst_pair (hK : IsFilling f K) {m : ℕ}
    {x : ArcEnd (Σ i, κ i) (fun _ => 4) k}
    (hx : isFreeEnd f ((W.fillStep f)^[m] (W.pair (fillEnd x))) = true) :
    fillEnd ((W.subst K).pair x) = (W.fillStep f)^[m] (W.pair (fillEnd x)) := by
  obtain ⟨x', h, h'⟩ := hK.exists_iterate_eq m hx
  rw [← h]
  refine congrArg fillEnd ?_
  suffices h2 : through (substArc W K) substSeam (substIncl x) = substIncl x' from
    (congrArg (substProj (ι := ι) (ks := fun _ => 4) (κ := κ) (ls := fun _ _ => 4) x) h2).trans
      (substProj_substIncl (ι := ι) (ks := fun _ => 4) (κ := κ) (ls := fun _ _ => 4) x x')
  have ha := substArc_involutive W K
  have hb := substSeam_involutive (ι := ι) (ks := fun _ => 4) (k := k) (κ := κ)
    (ls := fun _ _ => 4)
  have h1 := iterate_throughStep_fixed (a := substArc W K)
    (b_through ha hb (substSeam_substIncl x))
  -- the first arc
  obtain ⟨s, hs⟩ : ∃ s, (throughStep (substArc W K) substSeam)^[s] (substArc W K (substIncl x)) =
      Sum.inl (W.pair (fillEnd x)) := by
    rcases x with q | ⟨⟨i, j⟩, p⟩
    · exact ⟨0, rfl⟩
    · have h1 : (K i).pair (Sum.inr ⟨j, p⟩) = Sum.inl p := by
        have := hK.subsingleton i
        obtain ⟨j', hj'⟩ := hK.pair_none (i := i) (by
          by_contra h
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
          exact (hK.isEmpty hb).false j) p
        rw [Subsingleton.elim j j', ← hj', (K i).pair_pair]
      have h2 : substArc W K (substIncl (Sum.inr ⟨⟨i, j⟩, p⟩)) =
          (Sum.inr ⟨i, Sum.inl p⟩ : SubstEnd ι (fun _ => 4) k κ fun _ _ => 4) :=
        congrArg Sum.inr (Sigma.ext rfl (heq_of_eq h1))
      refine ⟨1, ?_⟩
      rw [h2]
      exact throughStep_substArc (K := K) (y := Sum.inr ⟨i, Sum.inl p⟩) Sum.inl_ne_inr
  rw [← h1 (2 * m + 1 + s), through, ← Function.iterate_add_apply,
    ← h' (Fintype.card (SubstEnd ι (fun _ => 4) k κ fun _ _ => 4)), ← hs,
    ← Function.iterate_add_apply]
  congr 1
  omega

/-- **No closed arcs arise** when every walk from hole to hole ends after `m` steps. -/
theorem IsFilling.subst_loops (hK : IsFilling f K) (hl : ∀ i, (K i).loops = 0) {m : ℕ}
    (h : ∀ x, isFreeEnd f ((W.fillStep f)^[m] x) = true) : (W.subst K).loops = W.loops := by
  have ha := substArc_involutive W K
  have hb := substSeam_involutive (ι := ι) (ks := fun _ => 4) (k := k) (κ := κ)
    (ls := fun _ _ => 4)
  have hstep : ∀ n y, curveSetoid ha hb y ((throughStep (substArc W K) substSeam)^[n] y) := by
    intro n
    induction n with
    | zero => exact fun y => Setoid.refl' _ y
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply]
      refine Setoid.trans' _ ?_ (ih _)
      unfold throughStep
      split_ifs
      · exact Setoid.refl' _ y
      · exact Or.inl (Equiv.Perm.SameCycle.refl _ _).apply_right
  have key : ∀ y, ∃ w, curveSetoid ha hb (Sum.inl y) w ∧ substSeam w = w := fun y => by
    obtain ⟨x, -, hx⟩ := hK.exists_iterate_eq m (h y)
    exact ⟨_, hx 0 ▸ hstep _ _, substSeam_substIncl x⟩
  have : IsEmpty (SubstLoop W K) := by
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    induction c using Quotient.inductionOn with
    | h z =>
      obtain ⟨w, hw, hw'⟩ : ∃ w, curveSetoid ha hb z w ∧ substSeam w = w := by
        rcases z with y | ⟨i, p | y⟩
        · exact key y
        · obtain ⟨w, hw, hw'⟩ := key (Sum.inr ⟨i, p⟩)
          exact ⟨w, Setoid.trans' _ (Or.inr (Equiv.Perm.SameCycle.refl _ _)) hw, hw'⟩
        · exact ⟨_, Setoid.refl' _ _, rfl⟩
      exact hc w (Quotient.sound (Setoid.symm' _ hw)) hw'
  change W.loops + ∑ i, (K i).loops + Fintype.card (SubstLoop W K) = W.loops
  rw [Fintype.card_eq_zero, Finset.sum_eq_zero fun i _ => hl i, add_zero, add_zero]

/-- **A closed arc arises** when a walk from hole to hole is periodic. -/
theorem IsFilling.subst_loops_ne_zero (hK : IsFilling f K) {y : ArcEnd ι (fun _ => 4) k} {n : ℕ}
    (hy : isFreeEnd f y = false) (hn : (W.fillStep f)^[n + 1] y = y) :
    (W.subst K).loops ≠ 0 := by
  have ha := substArc_involutive W K
  have hb := substSeam_involutive (ι := ι) (ks := fun _ => 4) (k := k) (κ := κ)
    (ls := fun _ _ => 4)
  -- the walk never comes to a free end
  have h1 : ∀ l, isFreeEnd f ((W.fillStep f)^[l] y) = false := fun l => by
    refine Bool.eq_false_iff.2 fun h => ?_
    have h2 : (W.fillStep f)^[n * l + l] y = y := by
      rw [← Nat.succ_mul, Function.iterate_mul]
      exact Function.iterate_fixed hn l
    rw [Function.iterate_add_apply, iterate_fillStep_of_isFreeEnd h] at h2
    rw [h2, hy] at h
    exact Bool.false_ne_true h
  have h2 : ∀ j l, substSeam ((throughStep (substArc W K) substSeam)^[j]
      (Sum.inl ((W.fillStep f)^[l] y))) ≠ (throughStep (substArc W K) substSeam)^[j]
        (Sum.inl ((W.fillStep f)^[l] y)) := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero =>
      intro l
      have := h1 l
      generalize (W.fillStep f)^[l] y = x at this ⊢
      rcases x with q | ⟨i, p⟩
      exacts [absurd this Bool.true_eq_false_eq_False, Sum.inr_ne_inl]
    | one =>
      intro l
      obtain ⟨i, p, -, h3⟩ := hK.exists_throughStep_eq (W := W) (h1 l)
      rw [Function.iterate_one, h3]
      exact Sum.inl_ne_inr
    | more j ih _ =>
      intro l
      have := ih (l + 1)
      rwa [Function.iterate_succ_apply', ← hK.iterate_two (h1 l), ← Function.iterate_add_apply]
        at this
  have h3 : ∀ j, ((throughPerm ha hb) ^ j) (Sum.inl y) =
      (throughStep (substArc W K) substSeam)^[j] (Sum.inl y) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      exact (if_neg (h2 j 0)).symm
  have : Nonempty (SubstLoop W K) := by
    refine ⟨⟨Quotient.mk _ (Sum.inl y), fun x hx hx' => ?_⟩⟩
    have h5 : (throughPerm ha hb).SameCycle (Sum.inl y) x := by
      rcases Quotient.exact hx with h | h
      exacts [h.symm, (hx' ▸ h).symm]
    obtain ⟨j, -, hj⟩ := h5.exists_pow_eq'
    exact h2 j 0 ((h3 j ▸ hj) ▸ hx')
  exact (Nat.add_pos_right _ (Fintype.card_pos (α := SubstLoop W K))).ne'

end BarNatan.ArcDiagram
