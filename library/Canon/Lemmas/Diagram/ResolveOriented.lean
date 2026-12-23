/-
The smoothing of one crossing: orientations, arcs through the crossing, closed circles.
-/
import Canon.Lemmas.Diagram.ResolveStateSum

/-!
# The smoothing of one crossing: orientations, arcs and closed circles

The diagram `D.resolve c b` is made from the arcs of `D` by cutting out the two arcs of the
smoothing of the crossing `c`.  This file follows an arc of `D` that passes through `c` twice,
counts the circles without crossings that the smoothing closes up in a form that treats the two
arcs of the smoothing alike, and compares the smoothings that respect an orientation of a
crossing and of the changed crossing.

## Main results

* `Diagram.detach_detach_of_apply_apply`, `Diagram.detach_closedCount`: the two facts on pairings
  with two pairs cut out behind the statements on diagrams.
* `Diagram.PD.resolveEdge_of_edge_of_edge`: the arc of a smoothing that passes through the
  smoothed crossing twice.
* `Diagram.PD.resolveLoops_eq`: the circles without crossings closed up by a smoothing.
* `Diagram.PD.resolve_crossingChange_orientedState`: the smoothing which respects an orientation
  is the same for a crossing and for the changed crossing.
-/

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α] {e S : α → α}

/-- Let `a`, `S a`, `g`, `S g` be four different points, paired by a second pairing `S`.  After
the two pairs are cut out of the pairing `e`, a point `d` other than these four whose partner was
one of the four, and such that the passage from that partner along `S` and then along `e` leads
again to one of the four, is joined to the point reached by passing once more along `S` and then
along `e`. -/
theorem detach_detach_of_apply_apply (he : Function.Involutive e) (hne : ∀ d, e d ≠ d)
    (hS : Function.Involutive S) {a g d : α}
    (h1 : a ≠ S a) (h2 : a ≠ g) (h3 : a ≠ S g) (h4 : S a ≠ g) (h5 : S a ≠ S g) (h6 : g ≠ S g)
    (hd : d ≠ a ∧ d ≠ S a ∧ d ≠ g ∧ d ≠ S g)
    (hx : e d = a ∨ e d = S a ∨ e d = g ∨ e d = S g)
    (hy : e (S (e d)) = a ∨ e (S (e d)) = S a ∨ e (S (e d)) = g ∨ e (S (e d)) = S g) :
    detach (detach e a (S a)) g (S g) d = e (S (e (S (e d)))) := by
  obtain ⟨hda, hda', hdg, hdg'⟩ := hd
  have he1 := detach_involutive he a (S a)
  have hne1 := detach_ne hne a (S a)
  have inv : ∀ {p q : α}, e p = q → e q = p := fun k => by rw [← k, he]
  have key1 : ∀ u, u ≠ a → u ≠ S a → e u ≠ a → e u ≠ S a → detach e a (S a) u = e u :=
    fun u k1 k2 k3 k4 => detach_of_apply_ne he k1 k2 k3 k4
  have key2 : ∀ u, e u = a ∨ e u = S a → detach e a (S a) u = e (S (e u)) :=
    fun u k => detach_of_apply_eq he hne hS h1 rfl k
  have key3 : ∀ u, detach e a (S a) u = g ∨ detach e a (S a) u = S g →
      detach (detach e a (S a)) g (S g) u = detach e a (S a) (S (detach e a (S a) u)) :=
    fun u k => detach_of_apply_eq he1 hne1 hS h6 rfl k
  rcases hx with hx | hx | hx | hx
  · -- the partner of `d` is `a`
    rw [hx] at hy ⊢
    have e1 : detach e a (S a) d = e (S a) := by rw [key2 d (Or.inl hx), hx]
    rcases hy with hy | hy | hy | hy
    · exact absurd ((inv hx).symm.trans (inv hy)) hda'
    · exact absurd hy (hne _)
    · rw [key3 d (Or.inl (e1.trans hy)), e1, hy, key1 (S g) (Ne.symm h3) (Ne.symm h5)]
      · exact fun k => hdg' ((inv hx).symm.trans (inv k))
      · exact fun k => h6 (hy.symm.trans (inv k))
    · rw [key3 d (Or.inr (e1.trans hy)), e1, hy, hS, key1 g (Ne.symm h2) (Ne.symm h4)]
      · exact fun k => hdg ((inv hx).symm.trans (inv k))
      · exact fun k => h6 ((inv k).symm.trans hy)
  · -- the partner of `d` is `S a`
    rw [hx, hS] at hy
    rw [hx, hS]
    have e1 : detach e a (S a) d = e a := by rw [key2 d (Or.inr hx), hx, hS]
    rcases hy with hy | hy | hy | hy
    · exact absurd hy (hne _)
    · exact absurd ((inv hx).symm.trans (inv hy)) hda
    · rw [key3 d (Or.inl (e1.trans hy)), e1, hy, key1 (S g) (Ne.symm h3) (Ne.symm h5)]
      · exact fun k => h6 (hy.symm.trans (inv k))
      · exact fun k => hdg' ((inv hx).symm.trans (inv k))
    · rw [key3 d (Or.inr (e1.trans hy)), e1, hy, hS, key1 g (Ne.symm h2) (Ne.symm h4)]
      · exact fun k => h6 ((inv k).symm.trans hy)
      · exact fun k => hdg ((inv hx).symm.trans (inv k))
  · -- the partner of `d` is `g`
    rw [hx] at hy ⊢
    have e1 : detach e a (S a) d = g := by
      rw [key1 d hda hda' (by rw [hx]; exact Ne.symm h2) (by rw [hx]; exact Ne.symm h4), hx]
    rw [key3 d (Or.inl e1), e1]
    rcases hy with hy | hy | hy | hy
    · rw [key2 (S g) (Or.inl hy)]
    · rw [key2 (S g) (Or.inr hy)]
    · exact absurd ((inv hx).symm.trans (inv hy)) hdg'
    · exact absurd hy (hne _)
  · -- the partner of `d` is `S g`
    rw [hx, hS] at hy
    rw [hx, hS]
    have e1 : detach e a (S a) d = S g := by
      rw [key1 d hda hda' (by rw [hx]; exact Ne.symm h3) (by rw [hx]; exact Ne.symm h5), hx]
    rw [key3 d (Or.inr e1), e1, hS]
    rcases hy with hy | hy | hy | hy
    · rw [key2 g (Or.inl hy)]
    · rw [key2 g (Or.inr hy)]
    · exact absurd hy (hne _)
    · exact absurd ((inv hx).symm.trans (inv hy)) hdg

/-- The number of circles that close up when the pairs `x`, `S x` and `y`, `S y` of a pairing `S`
are cut out of a pairing `e`: one for each of the two pairs that is also a pair of `e`, and one
if `e` joins the two pairs crosswise. -/
def closedCount (e S : α → α) (x y : α) : ℕ :=
  (if e x = S x then 1 else 0) + (if e y = S y then 1 else 0) +
    (if (e x = y ∧ e (S x) = S y) ∨ (e x = S y ∧ e (S x) = y) then 1 else 0)

/-- The count of closed circles does not depend on the order of the two pairs. -/
theorem closedCount_comm (he : Function.Involutive e) (x y : α) :
    closedCount e S y x = closedCount e S x y := by
  have inv : ∀ {p q : α}, e p = q ↔ e q = p :=
    ⟨fun k => by rw [← k, he], fun k => by rw [← k, he]⟩
  have h : (e y = x ∧ e (S y) = S x) ∨ (e y = S x ∧ e (S y) = x) ↔
      (e x = y ∧ e (S x) = S y) ∨ (e x = S y ∧ e (S x) = y) := by
    rw [inv (p := y), inv (p := S y), inv (p := y) (q := S x), inv (p := S y) (q := x)]
    exact or_congr Iff.rfl and_comm
  unfold closedCount
  rw [if_congr h rfl rfl, add_comm (if e y = S y then 1 else 0)]

/-- The count of closed circles does not depend on which point of the first pair is named. -/
theorem closedCount_apply_left (he : Function.Involutive e) (hS : Function.Involutive S)
    (x y : α) : closedCount e S (S x) y = closedCount e S x y := by
  have inv : ∀ {p q : α}, e p = q ↔ e q = p :=
    ⟨fun k => by rw [← k, he], fun k => by rw [← k, he]⟩
  have h1 : e (S x) = S (S x) ↔ e x = S x := by rw [hS, inv]
  have h2 : (e (S x) = y ∧ e (S (S x)) = S y) ∨ (e (S x) = S y ∧ e (S (S x)) = y) ↔
      (e x = y ∧ e (S x) = S y) ∨ (e x = S y ∧ e (S x) = y) := by
    rw [hS]
    exact or_comm.trans (or_congr and_comm and_comm)
  unfold closedCount
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

/-- The count of closed circles does not depend on which point of the second pair is named. -/
theorem closedCount_apply_right (he : Function.Involutive e) (hS : Function.Involutive S)
    (x y : α) : closedCount e S x (S y) = closedCount e S x y := by
  rw [← closedCount_comm he, closedCount_apply_left he hS, closedCount_comm he]

/-- Let `a`, `S a`, `g`, `S g` be four different points, paired by a second pairing `S`.  The
number of circles that close up when the pair `a`, `S a` and then the pair `g`, `S g` are cut out
of the pairing `e`, counted one pair after the other, is the count that treats the two pairs
alike. -/
theorem detach_closedCount (he : Function.Involutive e) (hne : ∀ d, e d ≠ d)
    (hS : Function.Involutive S) {a g : α}
    (h1 : a ≠ S a) (h2 : a ≠ g) (h3 : a ≠ S g) (h4 : S a ≠ g) (h5 : S a ≠ S g) (h6 : g ≠ S g) :
    (if e a = S a then 1 else 0) + (if detach e a (S a) g = S g then 1 else 0) =
      closedCount e S a g := by
  have inv : ∀ {p q : α}, e p = q → e q = p := fun k => by rw [← k, he]
  unfold closedCount
  by_cases ha : e a = S a
  · -- the first pair is a pair of `e`: cutting it out changes nothing
    have hcross : ¬ ((e a = g ∧ e (S a) = S g) ∨ (e a = S g ∧ e (S a) = g)) := by
      rintro (⟨k, -⟩ | ⟨k, -⟩)
      · exact h4 (ha.symm.trans k)
      · exact h5 (ha.symm.trans k)
    rw [detach_of_eq he ha, if_neg hcross, add_zero]
  · rw [if_neg ha, zero_add, zero_add]
    by_cases hg : e g = a ∨ e g = S a
    · have e1 : detach e a (S a) g = e (S (e g)) := detach_of_apply_eq he hne hS h1 rfl hg
      have hg' : ¬ e g = S g := by
        rcases hg with k | k
        · rw [k]
          exact h3
        · rw [k]
          exact h5
      rw [e1, if_neg hg', zero_add]
      rcases hg with k | k
      · rw [k]
        refine if_congr ⟨fun k' => Or.inl ⟨inv k, k'⟩, ?_⟩ rfl rfl
        rintro (⟨-, k'⟩ | ⟨k', -⟩)
        · exact k'
        · exact absurd ((inv k).symm.trans k') h6
      · rw [k, hS]
        refine if_congr ⟨fun k' => Or.inr ⟨k', inv k⟩, ?_⟩ rfl rfl
        rintro (⟨k', -⟩ | ⟨k', -⟩)
        · exact absurd ((inv k').symm.trans k) h1
        · exact k'
    · have hga : e g ≠ a := fun k => hg (Or.inl k)
      have hga' : e g ≠ S a := fun k => hg (Or.inr k)
      have e1 : detach e a (S a) g = e g :=
        detach_of_apply_ne he (Ne.symm h2) (Ne.symm h4) hga hga'
      have hcross : ¬ ((e a = g ∧ e (S a) = S g) ∨ (e a = S g ∧ e (S a) = g)) := by
        rintro (⟨k, -⟩ | ⟨-, k⟩)
        · exact hga (inv k)
        · exact hga' (inv k)
      rw [e1, if_neg hcross, add_zero]

end Detach

namespace PD

variable (D : PD) (c : D.Crossing) (b : Bool)

/-- **An arc through the smoothed crossing twice.**  An arc of `D` from a dart `d` away from `c`
to a dart at `c` is continued, in the smoothing, along an arc of the smoothing and the arc of `D`
that follows it; when this arc leads back to `c`, the continuation goes on along the other arc of
the smoothing and the arc of `D` that follows it. -/
theorem resolveEdge_of_edge_of_edge (d : D.Dart) (hd : d.1 ≠ c) (h1 : (D.edge d).1 = c)
    (h2 : (D.edge (D.smooth (fun _ => b) (D.edge d))).1 = c) :
    D.resolveEdge c b d =
      D.edge (D.smooth (fun _ => b) (D.edge (D.smooth (fun _ => b) (D.edge d)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have hne : ∀ y : D.Dart, y.1 = c → d ≠ y := fun y hy h => hd (h ▸ hy)
  rw [D.resolveEdge_eq_detach c b]
  exact detach_detach_of_apply_apply D.edge_edge D.edge_ne (D.smooth_involutive _) n1 n2 n3 n4 n5
    n6 ⟨hne _ rfl, hne _ (D.smooth_fst _ _), hne _ rfl, hne _ (D.smooth_fst _ _)⟩
    (D.eq_of_fst_eq c _ h1) (D.eq_of_fst_eq c _ h2)

/-- **The circles closed up by a smoothing.**  Let `x` and `y` be darts at the crossing `c` that
the smoothing does not join, so that each of the two arcs of the smoothing joins one of them to
its partner.  The number of circles without crossings that appear when `c` is smoothed is the
number of the following events: an arc of `D` joins `x` to its partner; an arc of `D` joins `y`
to its partner; two arcs of `D` join the two pairs crosswise. -/
theorem resolveLoops_eq (x y : D.Dart) (hx : x.1 = c) (hy : y.1 = c) (hxy : y ≠ x)
    (hxy' : y ≠ D.smooth (fun _ => b) x) :
    D.resolveLoops c b =
      (if D.edge x = D.smooth (fun _ => b) x then 1 else 0) +
        (if D.edge y = D.smooth (fun _ => b) y then 1 else 0) +
        (if (D.edge x = y ∧ D.edge (D.smooth (fun _ => b) x) = D.smooth (fun _ => b) y) ∨
            (D.edge x = D.smooth (fun _ => b) y ∧ D.edge (D.smooth (fun _ => b) x) = y)
          then 1 else 0) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have he : Function.Involutive D.edge := D.edge_edge
  have hS := D.smooth_involutive (fun _ => b)
  have main : D.resolveLoops c b =
      closedCount D.edge (D.smooth (fun _ => b)) (c, 0) (c, 2) :=
    (D.resolveLoops_eq_detach c b).trans (detach_closedCount he D.edge_ne hS n1 n2 n3 n4 n5 n6)
  show _ = closedCount D.edge (D.smooth (fun _ => b)) x y
  rw [main]
  rcases D.eq_of_fst_eq c (fun _ => b) hx with rfl | rfl | rfl | rfl <;>
    rcases D.eq_of_fst_eq c (fun _ => b) hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact absurd rfl hxy'
  · rfl
  · rw [closedCount_apply_right he hS]
  · exact absurd (hS _).symm hxy'
  · exact absurd rfl hxy
  · rw [closedCount_apply_left he hS]
  · rw [closedCount_apply_left he hS, closedCount_apply_right he hS]
  · rw [closedCount_comm he]
  · rw [closedCount_apply_right he hS, closedCount_comm he]
  · exact absurd rfl hxy
  · exact absurd rfl hxy'
  · rw [closedCount_apply_left he hS, closedCount_comm he]
  · rw [closedCount_apply_left he hS, closedCount_apply_right he hS, closedCount_comm he]
  · exact absurd (hS _).symm hxy'
  · exact absurd rfl hxy

/-- The smoothing of a changed crossing that respects an orientation is the other one, counted
from the over strand, than for the original crossing. -/
theorem orientedState_crossingChange_self (o : D.Orientation) :
    (D.crossingChange c).orientedState (o.crossingChange c) c = !D.orientedState o c := by
  have key : ∀ p q : Bool, (p == !q) = !(p == q) := by decide
  have h : (D.crossingChange c).oddOver c = !D.oddOver c := by
    rw [oddOver_crossingChange, if_pos rfl]
  refine ((D.crossingChange c).orientedState_apply (o.crossingChange c) c).trans ?_
  rw [D.orientedState_apply o c, h]
  exact key _ _

/-- The smoothing of a crossing that respects an orientation is the same diagram for the crossing
and for the changed crossing: the diagrams `L₊` and `L₋` of a skein triple have the same `L₀`. -/
theorem resolve_crossingChange_orientedState (o : D.Orientation) :
    (D.crossingChange c).resolve c ((D.crossingChange c).orientedState (o.crossingChange c) c) =
      D.resolve c (D.orientedState o c) := by
  rw [D.orientedState_crossingChange_self c o, D.resolve_crossingChange c, Bool.not_not]

end PD

end Diagram
