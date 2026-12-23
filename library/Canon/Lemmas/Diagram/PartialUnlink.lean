/-
Resolutions that keep at most two crossings.
-/
import Canon.Lemmas.Diagram.CurlDiagramOf
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.OverlapUnlink
import Canon.Lemmas.Diagram.PartialResolution
import Canon.Lemmas.Knot.FlatLink

/-!
# Resolutions with at most two crossings left

A diagram without crossings is a diagram of the trivial link, and so is a diagram with a curl on
such a diagram.  A diagram on two crossings neither of which decides how the other behaves has a
monogon, so it is a curl on a diagram with one crossing; two interleaved splits are two circles,
one over the other, with a bigon.  So every resolution that keeps at most two crossings, in these
configurations, is with each of its directions a diagram of the trivial link, whose components are
counted on the states of the diagram that extend the prescribed smoothings.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main results

* `Diagram.PD.isDiagramOfSphere_unlink`: a diagram without crossings.
* `Diagram.PD.isDiagramOfSphere_unlink_of_numCrossings_eq_one`: one crossing.
* `Diagram.PD.isDiagramOfSphere_unlink_of_not_dependent`: two independent crossings.
* `Diagram.PD.IsResolution.isDiagramOfSphere_unlink_of_total`: all crossings smoothed.
* `Diagram.PD.IsResolution.isDiagramOfSphere_unlink_of_one`: one crossing left.
* `Diagram.PD.IsResolution.isDiagramOfSphere_unlink_of_merges`: two merges that stay merges.
* `Diagram.PD.IsResolution.isDiagramOfSphere_unlink_of_splits`: two splits that stay splits.
* `Diagram.PD.IsResolution.isDiagramOfSphere_unlink_of_interleaved`: interleaved splits.
* `Diagram.PD.IsResolution.isDiagramOfSphere_unlink_of_few`: these cases together, on the states
  with a set of crossings smoothed.
-/

open scoped Manifold

namespace Diagram

namespace PD

/-! ### No crossing, one crossing -/

/-- **A diagram without crossings is a diagram of the trivial link** of its circles. -/
theorem isDiagramOfSphere_unlink {U : PD} (hU : U.numCrossings = 0) {n : ℕ} (hn : U.loops = n)
    (o : U.Orientation) : U.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero n
  exact IsDiagramOf.toSphere ⟨D, presents_of_numCrossings_eq_zero U o D hU hn
    (D.crossingNumber_eq_zero_iff.1 hc), hD⟩

/-- **A diagram with one crossing is a diagram of the trivial link** with as many components as
circles at the state with fewer of them. -/
theorem isDiagramOfSphere_unlink_of_numCrossings_eq_one {D : PD} (hD : D.numCrossings = 1)
    (s : D.State) (c : D.Crossing) {n : ℕ}
    (hn : n = min (Fintype.card (D.Circle s)) (Fintype.card (D.Circle (toggle s c))))
    (o : D.Orientation) : D.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  obtain ⟨d, rfl, hd⟩ := D.exists_monogon (c := c) (i := 0) (j := (D.edge (c, 0)).2)
    (Prod.ext (Fin.ext (by omega)) rfl)
  obtain ⟨t, hm, ht⟩ := D.exists_isSelfMeet_min s d.1
  refine IsDiagramOfSphere.of_addsCurl (D.addsCurl_of_monogon hd hm) ?_ o
  refine isDiagramOfSphere_unlink (show D.numCrossings - 1 = 0 by omega) ?_
  rw [loops_eq_card_circle_of_numCrossings_eq_zero (show D.numCrossings - 1 = 0 by omega)
    (fun j => t (skip d.1 j)), card_circle_resolve, ht, hn]

/-! ### Two crossings -/

/-- Of two independent crossings that are all the crossings of a diagram, the first bounds a
monogon: otherwise its four arcs go to the second, which then decides how it behaves. -/
theorem exists_monogon_of_not_dependent {D : PD} (hD : D.numCrossings = 2) {c g : D.Crossing}
    (hcg : c ≠ g) (hdep : ¬ D.Dependent c g) : ∃ d : D.Dart, d.1 = c ∧ D.edge d = D.rot d := by
  by_contra hno
  have hall : ∀ k : D.Crossing, k = c ∨ k = g := fun k => by
    by_contra hk
    push Not at hk
    have h1 := Fin.val_ne_of_ne hk.1
    have h2 := Fin.val_ne_of_ne hk.2
    have h3 := Fin.val_ne_of_ne hcg
    omega
  obtain ⟨k, hk⟩ := D.exists_reflection hcg fun i => (hall _).resolve_left fun e =>
    hno (D.exists_monogon (i := i) (j := (D.edge (c, i)).2) (Prod.ext e rfl))
  have hk' : ∀ i, D.edge (g, i) = (c, k - i) := fun i => by
    have := hk (k - i)
    rw [sub_sub_cancel] at this
    rw [← this, D.edge_edge]
  -- one smoothing at `g` closes a circle through two darts of `c`, the other one through all four
  let s : D.State := fun x => if x = c then D.isOver (c, 0) else D.isOver (g, k - 1)
  have hsc : s c = D.isOver (c, 0) := if_pos rfl
  have hsg : s g = D.isOver (g, k - 1) := if_neg hcg.symm
  have hone : D.IsSelfMeet (toggle s g) c := by
    have hc := D.smooth_eq_rot_of_isOver (s := toggle s g)
      (hsc.symm.trans (toggle_of_ne s hcg).symm)
    have hover : D.isOver (g, k - 1 - 1) = toggle s g g := by
      have h := D.isOver_rot g (k - 1 - 1)
      rw [sub_add_cancel] at h
      rw [toggle_self, hsg, h, Bool.not_not]
    have hg := D.smooth_eq_rot_of_isOver hover
    have e1 := D.dartCircle_smooth (toggle s g) (c, 0)
    have e2 := D.dartCircle_smooth (toggle s g) (g, k - 1)
    rw [hc.1] at e1
    rw [sub_add_cancel] at hg
    rw [hg.2] at e2
    have e3 := D.dartCircle_edge (toggle s g) (c, 0 + 1)
    rw [hk, zero_add] at e3
    rw [zero_add] at e1
    have e4 := D.dartCircle_edge (toggle s g) (g, k - 1 - 1)
    rw [hk', sub_sub, sub_sub_cancel] at e4
    show D.dartCircle (toggle s g) (c, 0) = D.dartCircle (toggle s g) (c, 2)
    rw [← e1, ← e3, ← e2, ← show (1 : ZMod 4) + 1 = 2 by decide, e4, sub_sub]
  have htwo : ¬ D.IsSelfMeet s c := by
    have hc := D.smooth_eq_rot_of_isOver hsc.symm
    have hg := D.smooth_eq_rot_of_isOver hsg.symm
    rw [sub_add_cancel] at hg
    refine D.not_isSelfMeet_of_closed (i := 0)
      {(c, 0), (c, 0 + 1), (g, k - 1), (g, k)} (fun d h => ?_) (fun d h => ?_)
      fun j => by simp [hcg]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ((hk 0).trans (by rw [sub_zero]))))
      · exact Or.inr (Or.inr (Or.inl ((hk _).trans (by rw [zero_add]))))
      · exact Or.inr (Or.inl ((hk' _).trans (by rw [sub_sub_cancel, zero_add])))
      · exact Or.inl ((hk' _).trans (by rw [sub_self]))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      exacts [Or.inr (Or.inl hc.1), Or.inl hc.2, Or.inr (Or.inr (Or.inr hg.1)),
        Or.inr (Or.inr (Or.inl hg.2))]
  exact hdep ⟨hcg, s, fun h => htwo (h.1 hone)⟩

/-- Two crossings that are all the crossings of a diagram are independent as soon as, in one
state, a change at the second keeps how the first behaves. -/
theorem not_dependent_of_two {D : PD} (hD : D.numCrossings = 2) {c g : D.Crossing} {s : D.State}
    (h : D.IsSelfMeet (toggle s g) c ↔ D.IsSelfMeet s c) : ¬ D.Dependent c g := by
  rintro ⟨hcg, t, ht⟩
  refine ht ?_
  have hall : ∀ k : D.Crossing, k = c ∨ k = g := fun k => by
    by_contra hk
    push Not at hk
    have h1 := Fin.val_ne_of_ne hk.1
    have h2 := Fin.val_ne_of_ne hk.2
    have h3 := Fin.val_ne_of_ne hcg
    omega
  have hc : D.IsSelfMeet (toggle (toggle s c) g) c ↔ D.IsSelfMeet (toggle s c) c := by
    rw [toggle_comm, isSelfMeet_toggle_self, isSelfMeet_toggle_self, h]
  have four : t = s ∨ t = toggle s c ∨ t = toggle s g ∨ t = toggle (toggle s c) g := by
    have hval : ∀ x y : Bool, x = y ∨ x = !y := by decide
    rcases hval (t c) (s c) with e1 | e1 <;> rcases hval (t g) (s g) with e2 | e2 <;>
      [left; (right; right; left); (right; left); (right; right; right)] <;>
      refine funext fun k => ?_ <;> rcases hall k with rfl | rfl <;>
      simp only [toggle_self, toggle_of_ne _ hcg, toggle_of_ne _ hcg.symm, e1, e2]
  rcases four with rfl | rfl | rfl | rfl
  exacts [h, hc, by rw [toggle_toggle, h], by rw [toggle_toggle, hc]]

/-- **Two independent crossings give the unlink** with as many components as the fewest circles of
the four states. -/
theorem isDiagramOfSphere_unlink_of_not_dependent {D : PD} (hD : D.numCrossings = 2)
    {c g : D.Crossing} (hcg : c ≠ g) (hdep : ¬ D.Dependent c g) (s : D.State) {n : ℕ}
    (hn : n =
      min (min (Fintype.card (D.Circle s)) (Fintype.card (D.Circle (toggle s c))))
        (min (Fintype.card (D.Circle (toggle s g)))
          (Fintype.card (D.Circle (toggle (toggle s c) g)))))
    (o : D.Orientation) : D.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  obtain ⟨d, rfl, hd⟩ := exists_monogon_of_not_dependent hD hcg hdep
  have hno : ∀ t : D.State, D.IsSelfMeet (toggle t g) d.1 ↔ D.IsSelfMeet t d.1 := fun t =>
    by_contra fun h => hdep ⟨hcg, t, h⟩
  -- the state with one circle at the monogon has fewer circles, also after a change at `g`
  obtain ⟨t, hm, hn⟩ : ∃ t : D.State, D.IsSelfMeet t d.1 ∧ n =
      min (Fintype.card (D.Circle t)) (Fintype.card (D.Circle (toggle t g))) := by
    have h1 := card_circle_toggle s d.1
    have h2 := card_circle_toggle (toggle s g) d.1
    rw [toggle_comm s g d.1, hno] at h2
    by_cases hs : D.IsSelfMeet s d.1
    · simp only [hs, true_and, not_true_eq_false, false_and, or_false] at h1 h2
      exact ⟨s, hs, by omega⟩
    · simp only [hs, false_and, not_false_eq_true, true_and, false_or] at h1 h2
      exact ⟨toggle s d.1, (isSelfMeet_toggle_self s d.1).2 hs, by omega⟩
  refine IsDiagramOfSphere.of_addsCurl (D.addsCurl_of_monogon hd hm) ?_ o
  refine isDiagramOfSphere_unlink_of_numCrossings_eq_one
    (show D.numCrossings - 1 = 1 by omega) (fun j => t (skip d.1 j))
    (unskip d.1 g hcg.symm) ?_
  have hcard := card_circle_resolve D (toggle t g) d.1
  rw [toggle_of_ne t hcg] at hcard
  refine hn.trans (congrArg₂ min (card_circle_resolve D t d.1).symm (hcard.symm.trans ?_))
  refine congrArg (fun x => Fintype.card ((D.resolve d.1 (t d.1)).Circle x)) ?_
  exact ((toggle_comp_skip D t d.1 _ _).trans
    (funext fun k => by rw [skip_unskip])).symm

/-! ### Crossings and states of a resolution -/

namespace IsResolution

variable {E R : PD} {σ : E.Crossing → Option Bool} {n : ℕ}

/-- A state that extends a prescription still does so after a change at a free crossing. -/
private theorem toggle_extends {t : E.State} (ht : ∀ c b, σ c = some b → t c = b)
    {a : E.Crossing} (ha : σ a = none) : ∀ c b, σ c = some b → toggle t a c = b :=
  fun c b hc => by
    rw [toggle_of_ne t fun e => ?_]
    · exact ht c b hc
    · rw [e, ha] at hc
      cases hc

/-- Changing a kept crossing commutes with reading a state on the resolution. -/
private theorem toggle_comp {e : R.Crossing → E.Crossing} (he : Function.Injective e)
    (t : E.State) (j : R.Crossing) : toggle (D := R) (t ∘ e) j = toggle t (e j) ∘ e :=
  (Function.update_comp_eq_of_injective t he j _).symm

/-- A resolution has as many crossings as are left free. -/
theorem numCrossings_eq (h : IsResolution E σ R) :
    R.numCrossings = {c | σ c = none}.ncard := by
  obtain ⟨e, he, hr, -⟩ := h.exists_kept
  rw [← hr, Set.ncard_range_of_injective he, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **All crossings smoothed**: the unlink of the circles. -/
theorem isDiagramOfSphere_unlink_of_total (h : IsResolution E σ R)
    (hσ : ∀ c, σ c ≠ none) {t : E.State}
    (ht : ∀ c b, σ c = some b → t c = b) (hn : n = Fintype.card (E.Circle t)) :
    ∀ o : R.Orientation, R.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  obtain ⟨e, -, -, hc⟩ := h.exists_kept
  have hR : R.numCrossings = 0 := by
    rw [h.numCrossings_eq, show {c | σ c = none} = ∅ from Set.eq_empty_of_forall_notMem hσ,
      Set.ncard_empty]
  exact isDiagramOfSphere_unlink hR
    ((loops_eq_card_circle_of_numCrossings_eq_zero hR (t ∘ e)).trans ((hc t ht).1.trans hn.symm))

/-- **One crossing left**: the unlink of the circles of the state with fewer of them. -/
theorem isDiagramOfSphere_unlink_of_one (h : IsResolution E σ R) {a : E.Crossing}
    (hσ : ∀ c, σ c = none ↔ c = a) {t : E.State}
    (ht : ∀ c b, σ c = some b → t c = b)
    (hn : n =
      min (Fintype.card (E.Circle t)) (Fintype.card (E.Circle (toggle t a)))) :
    ∀ o : R.Orientation, R.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  have hR : R.numCrossings = 1 := by
    rw [h.numCrossings_eq, show {c | σ c = none} = {a} from Set.ext fun c => hσ c,
      Set.ncard_singleton]
  obtain ⟨e, he, hr, hc⟩ := h.exists_kept
  obtain ⟨j, rfl⟩ : a ∈ Set.range e := hr ▸ (hσ a).2 rfl
  refine isDiagramOfSphere_unlink_of_numCrossings_eq_one hR (t ∘ e) j ?_
  rw [toggle_comp he, (hc t ht).1, (hc _ (toggle_extends ht ((hσ _).2 rfl))).1]
  exact hn

/-- A resolution that keeps two crossings, with the kept crossings and the states on them. -/
private theorem exists_two (h : IsResolution E σ R) {a b : E.Crossing} (hab : a ≠ b)
    (hσ : ∀ c, σ c = none ↔ c = a ∨ c = b) {t : E.State}
    (ht : ∀ c b, σ c = some b → t c = b) :
    ∃ (e : R.Crossing → E.Crossing) (i j : R.Crossing),
      Function.Injective e ∧ R.numCrossings = 2 ∧ i ≠ j ∧ e i = a ∧ e j = b ∧
      Fintype.card (R.Circle (t ∘ e)) = Fintype.card (E.Circle t) ∧
      Fintype.card (R.Circle (toggle (t ∘ e) i)) = Fintype.card (E.Circle (toggle t a)) ∧
      Fintype.card (R.Circle (toggle (t ∘ e) j)) = Fintype.card (E.Circle (toggle t b)) ∧
      Fintype.card (R.Circle (toggle (toggle (t ∘ e) i) j)) =
        Fintype.card (E.Circle (toggle (toggle t a) b)) ∧
      (R.IsSelfMeet (t ∘ e) i ↔ E.IsSelfMeet t a) ∧
      (R.IsSelfMeet (toggle (t ∘ e) j) i ↔ E.IsSelfMeet (toggle t b) a) := by
  obtain ⟨e, he, hr, hc⟩ := h.exists_kept
  obtain ⟨i, rfl⟩ : a ∈ Set.range e := hr ▸ (hσ a).2 (Or.inl rfl)
  obtain ⟨j, rfl⟩ : b ∈ Set.range e := hr ▸ (hσ b).2 (Or.inr rfl)
  have hb : σ (e j) = none := (hσ _).2 (Or.inr rfl)
  have hta := toggle_extends ht ((hσ _).2 (Or.inl rfl))
  refine ⟨e, i, j, he, ?_, fun e' => hab (congrArg e e'), rfl, rfl, (hc t ht).1, ?_, ?_, ?_,
    (hc t ht).2 i, ?_⟩
  · rw [h.numCrossings_eq, show {c | σ c = none} = {e i, e j} from Set.ext fun c => hσ c,
      Set.ncard_pair hab]
  · rw [toggle_comp he]
    exact (hc _ hta).1
  · rw [toggle_comp he]
    exact (hc _ (toggle_extends ht hb)).1
  · rw [toggle_comp he, toggle_comp he]
    exact (hc _ (toggle_extends hta hb)).1
  · rw [toggle_comp he]
    exact (hc _ (toggle_extends ht hb)).2 i

/-- **Two merges that stay merges**: the unlink with two components fewer than circles. -/
theorem isDiagramOfSphere_unlink_of_merges (h : IsResolution E σ R) {a b : E.Crossing}
    (hab : a ≠ b) (hσ : ∀ c, σ c = none ↔ c = a ∨ c = b) {t : E.State}
    (ht : ∀ c b, σ c = some b → t c = b) (hta : ¬ E.IsSelfMeet t a) (htb : ¬ E.IsSelfMeet t b)
    (hstay : ¬ E.IsSelfMeet (toggle t b) a) (hn : n + 2 = Fintype.card (E.Circle t)) :
    ∀ o : R.Orientation, R.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  obtain ⟨e, i, j, -, hR, hij, -, -, h0, h1, h2, h3, hi, hj⟩ := h.exists_two hab hσ ht
  have p := card_circle_toggle t a
  have q := card_circle_toggle t b
  have r := card_circle_toggle (toggle t b) a
  rw [toggle_comm t b a] at r
  simp only [hta, htb, hstay, false_and, not_false_eq_true, true_and, false_or] at p q r
  have hdep := not_dependent_of_two hR (hj.trans ((iff_of_false hstay hta).trans hi.symm))
  refine isDiagramOfSphere_unlink_of_not_dependent hR hij hdep (t ∘ e) ?_
  rw [h0, h1, h2, h3]
  omega

/-- **Two splits that stay splits**: the unlink with as many components as circles. -/
theorem isDiagramOfSphere_unlink_of_splits (h : IsResolution E σ R) {a b : E.Crossing}
    (hab : a ≠ b) (hσ : ∀ c, σ c = none ↔ c = a ∨ c = b) {t : E.State}
    (ht : ∀ c b, σ c = some b → t c = b) (hta : E.IsSelfMeet t a) (htb : E.IsSelfMeet t b)
    (hstay : E.IsSelfMeet (toggle t b) a) (hn : n = Fintype.card (E.Circle t)) :
    ∀ o : R.Orientation, R.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  obtain ⟨e, i, j, -, hR, hij, -, -, h0, h1, h2, h3, hi, hj⟩ := h.exists_two hab hσ ht
  have p := card_circle_toggle t a
  have q := card_circle_toggle t b
  have r := card_circle_toggle (toggle t b) a
  rw [toggle_comm t b a] at r
  simp only [hta, htb, hstay, true_and, not_true_eq_false, false_and, or_false] at p q r
  have hdep := not_dependent_of_two hR (hj.trans ((iff_of_true hstay hta).trans hi.symm))
  refine isDiagramOfSphere_unlink_of_not_dependent hR hij hdep (t ∘ e) ?_
  rw [h0, h1, h2, h3]
  omega

/-- **Two interleaved splits**: the unlink with one component more than circles. -/
theorem isDiagramOfSphere_unlink_of_interleaved (h : IsResolution E σ R) {a b : E.Crossing}
    (hab : a ≠ b) (hσ : ∀ c, σ c = none ↔ c = a ∨ c = b) {t : E.State}
    (ht : ∀ c b, σ c = some b → t c = b) (hta : t a = false) (htb : t b = false)
    (hsplit : E.IsSelfMeet t a) (hchange : ¬ E.IsSelfMeet (toggle t b) a)
    (hn : n = Fintype.card (E.Circle t) + 1) :
    ∀ o : R.Orientation, R.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  obtain ⟨e, i, j, -, hR, hij, ei, ej, h0, -, -, -, hi, hj⟩ := h.exists_two hab hσ ht
  subst ei ej
  obtain ⟨k, m, hk, hm, hg, hcard⟩ :=
    exists_bigon_of_interleaved (s := t ∘ e) hR hij hta htb (hi.2 hsplit) (mt hj.1 hchange)
  exact isDiagramOfSphere_unlink_of_overlap hR hij hk hm hg (by omega)

/-- **The resolutions used for the cube**: smoothing as a state does all crossings, all but one, or
all but two that stay merges, stay splits or interlace on the only circle gives the unlink with
the components counted on the state. -/
theorem isDiagramOfSphere_unlink_of_few {S : Finset E.Crossing}
    {s : E.State} (h : IsResolution E (fun c => if c ∈ S then some (s c) else none) R)
    (hS : S = Finset.univ ∧ n = Fintype.card (E.Circle s) ∨
      (∃ c, S = Finset.univ.erase c ∧ n =
        min (Fintype.card (E.Circle s)) (Fintype.card (E.Circle (toggle s c)))) ∨
      (∃ a b, S = Finset.univ \ {a, b} ∧ a ≠ b ∧ ¬ E.IsSelfMeet s a ∧ ¬ E.IsSelfMeet s b ∧
        ¬ E.IsSelfMeet (toggle s a) b ∧ n + 2 = Fintype.card (E.Circle s)) ∨
      (∃ a b, S = Finset.univ \ {a, b} ∧ a ≠ b ∧ E.IsSelfMeet s a ∧ E.IsSelfMeet s b ∧
        E.IsSelfMeet (toggle s a) b ∧ n = Fintype.card (E.Circle s)) ∨
      ∃ a b, S = Finset.univ \ {a, b} ∧ a ≠ b ∧ s a = false ∧ s b = false ∧
        Fintype.card (E.Circle s) = 1 ∧ ¬ E.IsSelfMeet (toggle s a) b ∧ n = 2) :
    ∀ o : R.Orientation, R.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  have ht : ∀ c v, (if c ∈ S then some (s c) else none) = some v → s c = v := fun c v hc => by
    split at hc
    exacts [Option.some.inj hc, (Option.some_ne_none v hc.symm).elim]
  rcases hS with ⟨rfl, hl⟩ | ⟨c, rfl, hl⟩ | ⟨a, b, rfl, hab, ma, mb, mab, hl⟩ |
    ⟨a, b, rfl, hab, ma, mb, mab, hl⟩ | ⟨a, b, rfl, hab, sa, sb, hone, mab, hl⟩
  · exact h.isDiagramOfSphere_unlink_of_total (fun c => by simp) ht hl
  · exact h.isDiagramOfSphere_unlink_of_one (fun x => by simp) ht hl
  · exact h.isDiagramOfSphere_unlink_of_merges hab.symm (fun x => by simp; tauto) ht mb ma
      mab hl
  · exact h.isDiagramOfSphere_unlink_of_splits hab.symm (fun x => by simp; tauto) ht mb ma
      mab hl
  · have := Fintype.card_le_one_iff_subsingleton.1 hone.le
    exact h.isDiagramOfSphere_unlink_of_interleaved hab.symm (fun x => by simp; tauto) ht
      sb sa (Subsingleton.elim _ _) mab (by omega)

end IsResolution

end PD

end Diagram
