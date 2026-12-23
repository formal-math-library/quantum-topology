/-
The labelled step of a saddle between the two smoothings of a crossing.
-/
import Canon.Lemmas.Diagram.LabelledMovie
import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Lemmas.Lee.MovieStep
import Canon.Lemmas.Khovanov.MergeSplit
import Mathlib.Data.Fintype.Sum

/-!
# The saddle between the two smoothings of a crossing, on labelled codes

Let `c` be a crossing of a code `Q` whose cube of smoothings merges or splits along every edge
(`KhovanovB.IsMergeSplit`), and let the two smoothings `Q.resolve c false` and `Q.resolve c true`
be planar and carry directions that agree on their common darts.  Then the passage from the
first to the second is a saddle of an oriented surface: it merges two components into one or
splits one component in two, and every labelling of the components of the first smoothing
extends to a labelled step (`Diagram.PD.exists_isLabelledStep_resolve`).

The components away from the saddle are the same in the two smoothings
(`Diagram.PD.componentOf_resolve_eq_or_touchesSaddle`), the components that touch the saddle are
those of the two arcs of the smoothing (`Diagram.PD.exists_touchesSaddle_eq_or`), and the numbers
of components of the two smoothings differ by one (`Diagram.PD.numComponents_resolve_false_true`):
the strand that leaves the crossing at its dart `2` comes back at a dart next to the dart `0`,
because the common directions exclude that it comes back at the dart `0`.
-/

namespace KhovanovB

open Diagram Diagram.PD CubeCommutes

/-- Under the merge-or-split hypothesis no arc joins two opposite darts of a crossing. -/
theorem IsMergeSplit.edge_ne_opp {D : PD} (h : IsMergeSplit D) (d : D.Dart) :
    D.edge d ≠ D.opp d := by
  obtain ⟨c, i⟩ := d
  intro he
  -- in every state the darts `0` and `2` of `c` lie on one circle
  have key : ∀ s : D.State, D.dartCircle s (c, 0) = D.dartCircle s (c, 2) := by
    intro s
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have e02 : D.edge (c, 0) = (c, 2) ∨ D.edge (c, 1) = (c, 3) := by
      rcases hi i with rfl | rfl | rfl | rfl
      · exact Or.inl he
      · exact Or.inr he
      · left
        have : D.edge (c, 2) = (c, 0) := he
        rw [← this, D.edge_edge]
      · right
        have : D.edge (c, 3) = (c, 1) := he
        rw [← this, D.edge_edge]
    rcases e02 with e | e
    · rw [← e, D.dartCircle_edge]
    · have e' : D.edge (c, 3) = (c, 1) := by rw [← e, D.edge_edge]
      have hs : D.smooth s (c, 0) = (c, 1) ∨ D.smooth s (c, 0) = (c, 3) := by
        unfold smooth
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h2 : ∀ k : ZMod 4, D.smooth s (c, 0) = (c, k) → D.edge (c, k) = (c, k + 2) →
          D.dartCircle s (c, 0) = D.dartCircle s (c, 2) := by
        intro k hk hk'
        have h3 : D.smooth s (c, k + 2) = (c, 2) := by
          have h4 : D.smooth s (c, k) = (c, 0) := by rw [← hk, D.smooth_involutive s]
          have h5 := LinkPoly.Descent.smooth_opp D s (c, k)
          rw [h4] at h5
          exact h5
        rw [← D.dartCircle_smooth s (c, 0), hk, ← D.dartCircle_edge s (c, k), hk',
          ← D.dartCircle_smooth s (c, k + 2), h3]
      rcases hs with hs | hs
      · exact h2 1 hs e
      · exact h2 3 hs e'
  rcases h (fun _ => false) c rfl with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
  · exact h1 (key _)
  · exact h1 (key _)

end KhovanovB

open Equiv

/-- A function that is constant along a cycle of a permutation except possibly across one step
is constant across that step as well. -/
theorem Equiv.Perm.apply_eq_of_forall_sameCycle {α : Type*} [Fintype α] (f : Perm α)
    (G : α → Bool) (y : α) (h : ∀ x, f.SameCycle y x → x ≠ y → G (f x) = G x) :
    G (f y) = G y := by
  classical
  set S : Finset α := Finset.univ.filter fun x => f.SameCycle y x with hS
  set G' : α → ℤ := fun x => if G x then 1 else 0 with hG'
  have h1 : ∑ x ∈ S, G' (f x) = ∑ x ∈ S, G' x :=
    Finset.sum_equiv f (fun x => by simp [hS, Perm.sameCycle_apply_right]) fun _ _ => rfl
  have h2 : ∑ x ∈ S, (G' (f x) - G' x) = 0 := by
    rw [Finset.sum_sub_distrib, h1, sub_self]
  rw [Finset.sum_eq_single y] at h2
  · have h3 : G' (f y) = G' y := sub_eq_zero.1 h2
    simp only [hG'] at h3
    cases h4 : G (f y) <;> cases h5 : G y <;> simp [h4, h5] at h3 ⊢
  · intro x hx hxy
    have hx' : f.SameCycle y x := by simpa [hS] using hx
    simp only [hG', h x hx' hxy, sub_self]
  · intro hy
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, Perm.SameCycle.refl f y⟩) hy

namespace Diagram.PD

open LinkPoly.Descent

variable {Q : PD} {c : Q.Crossing}

/-- A component without crossings of a smoothing touches the saddle exactly when the smoothing
has closed it up. -/
theorem touchesSaddle_loopComponent_iff {e : Bool} (l : Fin (Q.resolve c e).loops) :
    TouchesSaddle Q c e ((Q.resolve c e).loopComponent l) ↔ Q.loops ≤ l.1 := by
  constructor
  · rintro (⟨u, -, h⟩ | ⟨l', hl', h⟩)
    · exact absurd h.symm ((Q.resolve c e).componentOf_ne_loopComponent u l)
    · rwa [(Q.resolve c e).loopComponent_injective h]
  · exact fun h => Or.inr ⟨l, h, rfl⟩

/-- The component of a dart of a smoothing touches the saddle exactly when it contains a dart
joined to `c` by an arc. -/
theorem touchesSaddle_componentOf_iff {e : Bool} (u : (Q.resolve c e).Dart) :
    TouchesSaddle Q c e ((Q.resolve c e).componentOf u) ↔
      ∃ u' : (Q.resolve c e).Dart, (Q.edge (Q.resolveDart c e u')).1 = c ∧
        (Q.resolve c e).componentOf u = (Q.resolve c e).componentOf u' := by
  constructor
  · rintro (h | ⟨l, -, h⟩)
    · exact h
    · exact absurd h ((Q.resolve c e).componentOf_ne_loopComponent u l)
  · exact fun h => Or.inl h

/-- The arcs of the two smoothings at a dart that is not joined to `c` by an arc end at the same
dart. -/
theorem resolve_edge_eq_of_ne (e e' : Bool) (u : (Q.resolve c e).Dart)
    (h : (Q.edge (Q.resolveDart c e u)).1 ≠ c) :
    (Q.resolve c e).edge u = (Q.resolve c e').edge u :=
  Q.resolveDart_injective c e
    (((Q.resolveDart_edge c e u).trans
      (Q.resolveEdge_of_ne c e _ (Q.resolveDart_fst_ne c e u) h)).trans
      ((Q.resolveDart_edge c e' u).trans
        (Q.resolveEdge_of_ne c e' _ (Q.resolveDart_fst_ne c e' u) h)).symm)

/-- The arc of a smoothing at a dart joined to `c` by an arc ends at a dart joined to `c` by an
arc. -/
theorem edge_resolveDart_edge_fst (e : Bool) (u : (Q.resolve c e).Dart)
    (h : (Q.edge (Q.resolveDart c e u)).1 = c) :
    (Q.edge (Q.resolveDart c e ((Q.resolve c e).edge u))).1 = c := by
  rw [Q.resolveDart_edge]
  unfold resolveEdge
  rw [if_neg (Q.resolveDart_fst_ne c e u), if_neg (not_not.2 h)]
  split_ifs
  · rw [Q.edge_edge, Q.smooth_fst, h]
  · rw [Q.edge_edge, Q.smooth_fst]
    rename_i h'
    exact not_not.1 h'

/-- **The components of the two smoothings of a crossing away from the saddle.**  Two darts on
one component of a smoothing of `c` lie on one component of the other smoothing, or on
components of the other smoothing that touch the saddle. -/
theorem componentOf_resolve_eq_or_touchesSaddle (e e' : Bool) {u u' : (Q.resolve c e).Dart}
    (h : (Q.resolve c e).componentOf u = (Q.resolve c e).componentOf u') :
    (Q.resolve c e').componentOf u = (Q.resolve c e').componentOf u' ∨
      (TouchesSaddle Q c e' ((Q.resolve c e').componentOf u) ∧
        TouchesSaddle Q c e' ((Q.resolve c e').componentOf u')) := by
  classical
  have key := (Q.resolve c e).eq_of_componentOf_eq
    (fun u : (Q.resolve c e).Dart =>
      if TouchesSaddle Q c e' ((Q.resolve c e').componentOf u) then none
      else some ((Q.resolve c e').componentOf u)) (fun u => ?_) (fun u => ?_) h
  · by_cases h1 : TouchesSaddle Q c e' ((Q.resolve c e').componentOf u)
    · rw [if_pos h1] at key
      by_cases h2 : TouchesSaddle Q c e' ((Q.resolve c e').componentOf u')
      · exact Or.inr ⟨h1, h2⟩
      · rw [if_neg h2] at key
        exact absurd key (by simp)
    · rw [if_neg h1] at key
      by_cases h2 : TouchesSaddle Q c e' ((Q.resolve c e').componentOf u')
      · rw [if_pos h2] at key
        exact absurd key (by simp)
      · rw [if_neg h2] at key
        exact Or.inl (Option.some.inj key)
  · by_cases h1 : (Q.edge (Q.resolveDart c e u)).1 = c
    · have t1 : TouchesSaddle Q c e' ((Q.resolve c e').componentOf u) := Or.inl ⟨u, h1, rfl⟩
      have t2 : TouchesSaddle Q c e' ((Q.resolve c e').componentOf ((Q.resolve c e).edge u)) :=
        Or.inl ⟨(Q.resolve c e).edge u, edge_resolveDart_edge_fst e u h1, rfl⟩
      simp only [if_pos t1, if_pos t2]
    · have h2 : (Q.resolve c e).edge u = (Q.resolve c e').edge u := resolve_edge_eq_of_ne e e' u h1
      have h3 : (Q.resolve c e').componentOf ((Q.resolve c e').edge u) =
          (Q.resolve c e').componentOf u := (Q.resolve c e').componentOf_edge u
      simp only [h2, h3]
  · have h2 : (Q.resolve c e').componentOf ((Q.resolve c e).opp u) =
        (Q.resolve c e').componentOf u := (Q.resolve c e').componentOf_opp u
    simp only [h2]

/-- The component of a dart touches the saddle in one smoothing of a crossing exactly when it
does in the other. -/
theorem touchesSaddle_componentOf_resolve (e e' : Bool) {u : (Q.resolve c e).Dart}
    (h : TouchesSaddle Q c e ((Q.resolve c e).componentOf u)) :
    TouchesSaddle Q c e' ((Q.resolve c e').componentOf u) := by
  obtain ⟨u', hu', h'⟩ := (touchesSaddle_componentOf_iff u).1 h
  rcases componentOf_resolve_eq_or_touchesSaddle e e' h' with h1 | h1
  · exact (touchesSaddle_componentOf_iff (e := e') u).2 ⟨u', hu', h1⟩
  · exact h1.1

/-- The components of a planar smoothing that touch the saddle are the components of the two
arcs of the smoothing. -/
theorem exists_touchesSaddle_eq_or (e : Bool) (h : (Q.resolve c e).IsPlanar) :
    ∃ K₀ K₂ : (Q.resolve c e).Component, TouchesSaddle Q c e K₀ ∧ TouchesSaddle Q c e K₂ ∧
      ∀ C, TouchesSaddle Q c e C → C = K₀ ∨ C = K₂ := by
  obtain ⟨e₀, hm₀, hl₀⟩ := Q.exists_meetsSmoothing_liesOn c e (d := (c, 0)) rfl
  obtain ⟨e₂, hm₂, hl₂⟩ := Q.exists_meetsSmoothing_liesOn c e (d := (c, 2)) rfl
  refine ⟨_, _, touchesSaddle_iff.2 ⟨e₀, hm₀, rfl⟩, touchesSaddle_iff.2 ⟨e₂, hm₂, rfl⟩,
    fun C hC => ?_⟩
  obtain ⟨e', hm, rfl⟩ := touchesSaddle_iff.1 hC
  rcases hm.liesOn with h' | h'
  · exact Or.inl (KhovanovB.edgeComponent_eq_of_liesOn h h' hl₀)
  · exact Or.inr (KhovanovB.edgeComponent_eq_of_liesOn h h' hl₂)

/-- **A saddle changes the number of components by one.**  If the two smoothings of a crossing
of a code with the merge-or-split property carry directions that agree on their common darts,
their numbers of components differ by one. -/
theorem numComponents_resolve_false_true (hQ : KhovanovB.IsMergeSplit Q)
    (o₀ : (Q.resolve c false).Orientation) (o₁ : (Q.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) :
    (Q.resolve c false).numComponentsB = (Q.resolve c true).numComponentsB + 1 ∨
      (Q.resolve c true).numComponentsB = (Q.resolve c false).numComponentsB + 1 := by
  set p : Q.Dart := (c, 0) with hp
  have hst : Q.smooth (fun _ => true) p = Q.opp (Q.smooth (fun _ => false) p) :=
    smooth_not false p
  have hsf : Q.smooth (fun _ => false) p = Q.opp (Q.smooth (fun _ => true) p) :=
    smooth_not true p
  by_cases hA1 : (nextPass Q).SameCycle p (Q.smooth (fun _ => true) p)
  · left
    rw [numComponents_resolve_of_sameCycle (D := Q) (c := c) (b := true) (p := p) rfl hA1,
      numComponents_resolve_of_sameCycle_opp (D := Q) (c := c) (b := false) (p := p) rfl
        (hst ▸ hA1)]
  by_cases hA2 : (nextPass Q).SameCycle p (Q.smooth (fun _ => false) p)
  · right
    rw [numComponents_resolve_of_sameCycle (D := Q) (c := c) (b := false) (p := p) rfl hA2,
      numComponents_resolve_of_sameCycle_opp (D := Q) (c := c) (b := true) (p := p) rfl
        (hsf ▸ hA2)]
  exfalso
  -- the strand that leaves `c` at the dart `2` comes back at the dart `0`
  set f := nextPass Q with hf
  have hopp : ¬ f.SameCycle p (Q.opp p) := not_sameCycle_opp Q p
  have B1 : ∀ q : Q.Dart, q.1 = c → f.SameCycle p q → q = p := by
    intro q hq hpq
    rcases Q.eq_of_fst_eq c (fun _ => false) hq with h | h | h | h
    · exact h
    · exact absurd (h ▸ hpq) hA2
    · rw [h] at hpq
      exact absurd hpq hopp
    · have h' : Q.smooth (fun _ => false) (c, 2) = Q.smooth (fun _ => true) p := by
        rw [hst, ← smooth_opp]
        rfl
      exact absurd (h' ▸ h ▸ hpq) hA1
  have B2 : (Q.edge (Q.opp p)).1 ≠ c := by
    intro h
    have h2 : Q.edge (Q.opp p) = p :=
      B1 _ h (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl f p))
    exact hQ.edge_ne_opp (Q.opp p) (by rw [h2, Q.opp_opp])
  have hfy : f (Q.opp (Q.edge p)) = p := by
    rw [hf, nextPass_apply, Q.opp_opp, Q.edge_edge]
  have hpy : f.SameCycle p (Q.opp (Q.edge p)) := by
    have h1 := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl f (Q.opp (Q.edge p)))
    rw [hfy] at h1
    exact h1.symm
  have B3 : (Q.edge p).1 ≠ c := by
    intro h
    have h3 : Q.opp (Q.edge p) = p := B1 _ h hpy
    exact hQ.edge_ne_opp p ((Q.opp_opp _).symm.trans (congrArg Q.opp h3))
  set r := Q.smooth (fun _ => false) p with hr
  have hrc : r.1 = c := Q.smooth_fst _ p
  have B4 : (Q.edge r).1 ≠ c := by
    intro h
    rcases Q.eq_of_fst_eq c (fun _ => false) h with h1 | h1 | h1 | h1
    · exact B3 (by rw [hp, ← h1, Q.edge_edge]; exact hrc)
    · exact Q.edge_ne r h1
    · have h2 : Q.opp p = Q.edge r := h1.symm
      exact B2 (by rw [h2, Q.edge_edge]; exact hrc)
    · exact hQ.edge_ne_opp r (h1.trans (smooth_opp Q _ p))
  obtain ⟨u₀, hu₀⟩ := Q.exists_resolveDart_eq c false B3
  obtain ⟨u₂, hu₂⟩ := Q.exists_resolveDart_eq c false B2
  obtain ⟨ur, hur⟩ := Q.exists_resolveDart_eq c false B4
  have E0 : (Q.resolve c false).edge u₀ = ur := by
    apply Q.resolveDart_injective c false
    rw [Q.resolveDart_edge, hu₀, hur]
    unfold resolveEdge
    rw [if_neg B3, Q.edge_edge, if_neg (not_not.2 rfl), if_pos B4]
  have E2 : (Q.resolve c true).edge u₂ = ur := by
    apply Q.resolveDart_injective c true
    refine (Q.resolveDart_edge c true u₂).trans ?_
    have h1 : Q.resolveDart c true u₂ = Q.edge (Q.opp p) := hu₂
    have h2 : Q.resolveDart c true ur = Q.edge r := hur
    rw [h1, h2]
    unfold resolveEdge
    have h3 : Q.smooth (fun _ => true) (Q.opp p) = r := by
      rw [smooth_opp, hst, Q.opp_opp]
    rw [if_neg B2, Q.edge_edge, if_neg (not_not.2 (show (Q.opp p).1 = c from rfl)), h3,
      if_pos B4]
  have c1 : o₀.out ur = !o₀.out u₀ := by rw [← E0, o₀.out_edge]
  have c2 : o₀.out ur = !o₀.out u₂ := by
    have h1 := o₁.out_edge u₂
    rw [E2, ho] at h1
    exact h1
  -- the directions along the strand from the dart `2` back to the dart `0`
  have : Nonempty (Q.resolve c false).Dart := ⟨u₀⟩
  set G : Q.Dart → Bool := fun d =>
    if d.1 = c then o₀.out u₂ else o₀.out (Function.invFun (Q.resolveDart c false) d) with hG
  have hGr : ∀ u, G (Q.resolveDart c false u) = o₀.out u := by
    intro u
    simp only [hG]
    rw [if_neg (Q.resolveDart_fst_ne c false u),
      Function.leftInverse_invFun (Q.resolveDart_injective c false) u]
  have key := Equiv.Perm.apply_eq_of_forall_sameCycle f G (Q.opp (Q.edge p)) (fun x hyx hxy => by
    have hpx : f.SameCycle p x := hpy.trans hyx
    by_cases hx : x.1 = c
    · obtain rfl : x = p := B1 x hx hpx
      have h1 : f p = Q.resolveDart c false u₂ := hu₂.symm
      rw [h1, hGr]
      simp only [hG]
      rw [if_pos rfl]
    · obtain ⟨u, rfl⟩ := Q.exists_resolveDart_eq c false hx
      have hfx : (f (Q.resolveDart c false u)).1 ≠ c := by
        intro h
        have h1 := B1 _ h (Perm.sameCycle_apply_right.2 hpx)
        exact hxy (f.injective (h1.trans hfy.symm))
      have h5 : f (Q.resolveDart c false u) =
          Q.resolveDart c false ((Q.resolve c false).edge ((Q.resolve c false).opp u)) := by
        rw [Q.resolveDart_edge]
        exact (Q.resolveEdge_of_ne c false
          (Q.resolveDart c false ((Q.resolve c false).opp u)) (Q.resolveDart_fst_ne c false _)
          (show (Q.edge (Q.resolveDart c false ((Q.resolve c false).opp u))).1 ≠ c from
            hfx)).symm
      rw [h5, hGr, hGr, o₀.out_edge, o₀.out_opp, Bool.not_not])
  rw [hfy] at key
  have hy : Q.opp (Q.edge p) = Q.resolveDart c false ((Q.resolve c false).opp u₀) := by
    rw [← hu₀]
    rfl
  rw [hy, hGr, o₀.out_opp] at key
  simp only [hG] at key
  rw [if_pos rfl] at key
  rw [key] at c2
  rw [c2] at c1
  cases h : o₀.out u₀ <;> rw [h] at c1 <;> exact absurd c1 (by decide)


/-- **The components of one smoothing of a crossing seen in the other.**  There is a map from
the components of the smoothing `e` to those of the smoothing `e'` that sends the components
that touch the saddle to a given one, the component of a dart away from the saddle to the
component of this dart, and a component without crossings of `Q` to itself; it preserves touching
the saddle and is injective away from the saddle. -/
theorem exists_componentMap (e e' : Bool) (K : (Q.resolve c e').Component)
    (hK : TouchesSaddle Q c e' K) :
    ∃ φ : (Q.resolve c e).Component → (Q.resolve c e').Component,
      (∀ C, TouchesSaddle Q c e' (φ C) ↔ TouchesSaddle Q c e C) ∧
      (∀ C, TouchesSaddle Q c e C → φ C = K) ∧
      (∀ u : (Q.resolve c e).Dart, ¬ TouchesSaddle Q c e ((Q.resolve c e).componentOf u) →
        φ ((Q.resolve c e).componentOf u) = (Q.resolve c e').componentOf u) ∧
      (∀ l : Fin Q.loops, φ ((Q.resolve c e).loopComponent (Fin.castAdd _ l)) =
        (Q.resolve c e').loopComponent (Fin.castAdd _ l)) ∧
      ∀ C C', ¬ TouchesSaddle Q c e C → ¬ TouchesSaddle Q c e C' → φ C = φ C' → C = C' := by
  classical
  have key : ∀ C : (Q.resolve c e).Component, ∃ C' : (Q.resolve c e').Component,
      (TouchesSaddle Q c e' C' ↔ TouchesSaddle Q c e C) ∧ (TouchesSaddle Q c e C → C' = K) ∧
      (∀ u : (Q.resolve c e).Dart, C = (Q.resolve c e).componentOf u →
        ¬ TouchesSaddle Q c e C → C' = (Q.resolve c e').componentOf u) ∧
      (∀ l : Fin Q.loops, C = (Q.resolve c e).loopComponent (Fin.castAdd _ l) →
        C' = (Q.resolve c e').loopComponent (Fin.castAdd _ l)) := by
    intro C
    by_cases hC : TouchesSaddle Q c e C
    · refine ⟨K, ⟨fun _ => hC, fun _ => hK⟩, fun _ => rfl, fun u _ h => absurd hC h,
        fun l hl => ?_⟩
      rw [hl] at hC
      exact absurd ((touchesSaddle_loopComponent_iff _).1 hC) (not_le.2 l.2)
    · rcases (Q.resolve c e).exists_eq_componentOf_or_loopComponent C with ⟨u, rfl⟩ | ⟨l, rfl⟩
      · refine ⟨(Q.resolve c e').componentOf u,
          ⟨fun h => touchesSaddle_componentOf_resolve e' e h, fun h => absurd h hC⟩,
          fun h => absurd h hC, fun u' hu' _ => ?_,
          fun l hl => absurd hl ((Q.resolve c e).componentOf_ne_loopComponent u _)⟩
        rcases componentOf_resolve_eq_or_touchesSaddle e e' hu' with h1 | h1
        · exact h1
        · exact absurd (touchesSaddle_componentOf_resolve e' e h1.1) hC
      · have hl : l.1 < Q.loops := not_le.1 fun h => hC ((touchesSaddle_loopComponent_iff l).2 h)
        refine ⟨(Q.resolve c e').loopComponent (Fin.castAdd _ ⟨l.1, hl⟩),
          ⟨fun h => absurd ((touchesSaddle_loopComponent_iff _).1 h) (not_le.2 hl),
            fun h => absurd h hC⟩,
          fun h => absurd h hC,
          fun u hu _ => absurd hu.symm ((Q.resolve c e).componentOf_ne_loopComponent u l),
          fun l' hl' => ?_⟩
        have h1 := (Q.resolve c e).loopComponent_injective hl'
        have h2 : l.1 = l'.1 := congrArg Fin.val h1
        exact congrArg _ (Fin.ext h2)
  choose φ h1 h2 h3 h4 using key
  refine ⟨φ, h1, h2, fun u hu => h3 _ u rfl hu, fun l => h4 _ l rfl, fun C C' hC hC' hφ => ?_⟩
  have hloop : ∀ l : Fin (Q.resolve c e).loops,
      ¬ TouchesSaddle Q c e ((Q.resolve c e).loopComponent l) →
      ∃ l' : Fin Q.loops, l = Fin.castAdd _ l' := by
    intro l hl
    have hl' : l.1 < Q.loops := not_le.1 fun h => hl ((touchesSaddle_loopComponent_iff l).2 h)
    exact ⟨⟨l.1, hl'⟩, Fin.ext rfl⟩
  rcases (Q.resolve c e).exists_eq_componentOf_or_loopComponent C with ⟨u, rfl⟩ | ⟨l, rfl⟩ <;>
    rcases (Q.resolve c e).exists_eq_componentOf_or_loopComponent C' with ⟨u', rfl⟩ | ⟨l', rfl⟩
  · rw [h3 _ u rfl hC, h3 _ u' rfl hC'] at hφ
    rcases componentOf_resolve_eq_or_touchesSaddle e' e hφ with h | h
    · exact h
    · exact absurd h.1 hC
  · obtain ⟨m, rfl⟩ := hloop l' hC'
    rw [h3 _ u rfl hC, h4 _ m rfl] at hφ
    exact absurd hφ ((Q.resolve c e').componentOf_ne_loopComponent u _)
  · obtain ⟨m, rfl⟩ := hloop l hC
    rw [h3 _ u' rfl hC', h4 _ m rfl] at hφ
    exact absurd hφ.symm ((Q.resolve c e').componentOf_ne_loopComponent u' _)
  · obtain ⟨m, rfl⟩ := hloop l hC
    obtain ⟨m', rfl⟩ := hloop l' hC'
    rw [h4 _ m rfl, h4 _ m' rfl] at hφ
    have h5 := (Q.resolve c e').loopComponent_injective hφ
    have h6 : (Fin.castAdd (Q.resolveLoops c e') m).1 = (Fin.castAdd (Q.resolveLoops c e') m').1 :=
      congrArg Fin.val h5
    have h7 : m = m' := Fin.ext (show m.1 = m'.1 from h6)
    rw [h7]


/-- **A saddle merges two components or splits one.**  Let the two smoothings of a crossing of a
code with the merge-or-split property be planar and carry directions that agree on their common
darts.  Then either two components of the `0`-smoothing and one component of the `1`-smoothing
touch the saddle, or one component of the `0`-smoothing and two components of the
`1`-smoothing. -/
theorem exists_touchesSaddle_merge_or_split (hQ : KhovanovB.IsMergeSplit Q)
    (hX : (Q.resolve c false).IsPlanar) (hY : (Q.resolve c true).IsPlanar)
    (o₀ : (Q.resolve c false).Orientation) (o₁ : (Q.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) :
    ∃ (K₀ K₂ : (Q.resolve c false).Component) (K₀' K₂' : (Q.resolve c true).Component),
      TouchesSaddle Q c false K₀ ∧ TouchesSaddle Q c false K₂ ∧
      (∀ C, TouchesSaddle Q c false C → C = K₀ ∨ C = K₂) ∧
      TouchesSaddle Q c true K₀' ∧ TouchesSaddle Q c true K₂' ∧
      (∀ C, TouchesSaddle Q c true C → C = K₀' ∨ C = K₂') ∧
      ((K₀ ≠ K₂ ∧ K₀' = K₂') ∨ (K₀ = K₂ ∧ K₀' ≠ K₂')) := by
  classical
  obtain ⟨K₀, K₂, t₀, t₂, hK⟩ := exists_touchesSaddle_eq_or false hX
  obtain ⟨K₀', K₂', t₀', t₂', hK'⟩ := exists_touchesSaddle_eq_or true hY
  refine ⟨K₀, K₂, K₀', K₂', t₀, t₂, hK, t₀', t₂', hK', ?_⟩
  obtain ⟨φ, φ1, -, -, -, φ5⟩ := exists_componentMap (Q := Q) (c := c) false true K₀' t₀'
  obtain ⟨ψ, ψ1, -, -, -, ψ5⟩ := exists_componentMap (Q := Q) (c := c) true false K₀ t₀
  have hN : Fintype.card {C : (Q.resolve c false).Component // ¬ TouchesSaddle Q c false C} =
      Fintype.card {C : (Q.resolve c true).Component // ¬ TouchesSaddle Q c true C} := by
    refine le_antisymm
      (Fintype.card_le_of_injective (fun C => ⟨φ C.1, fun h => C.2 ((φ1 C.1).1 h)⟩) ?_)
      (Fintype.card_le_of_injective (fun C => ⟨ψ C.1, fun h => C.2 ((ψ1 C.1).1 h)⟩) ?_)
    · intro C C' h
      exact Subtype.ext (φ5 _ _ C.2 C'.2 (congrArg Subtype.val h))
    · intro C C' h
      exact Subtype.ext (ψ5 _ _ C.2 C'.2 (congrArg Subtype.val h))
  have hT : ∀ (e : Bool) (A B : (Q.resolve c e).Component),
      (∀ C, TouchesSaddle Q c e C ↔ C = A ∨ C = B) →
      Fintype.card {C : (Q.resolve c e).Component // TouchesSaddle Q c e C} =
        if A = B then 1 else 2 := by
    intro e A B h
    rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
    split_ifs with hAB
    · subst hAB
      simp only [or_self]
      exact Fintype.card_subtype_eq A
    · exact Fintype.card_subtype_eq_or_eq_of_ne hAB
  have hsum : ∀ e : Bool, Fintype.card (Q.resolve c e).Component =
      Fintype.card {C : (Q.resolve c e).Component // TouchesSaddle Q c e C} +
        Fintype.card {C : (Q.resolve c e).Component // ¬ TouchesSaddle Q c e C} := fun e =>
    (Fintype.card_congr (Equiv.sumCompl fun C => TouchesSaddle Q c e C)).symm.trans
      Fintype.card_sum
  have hcount := numComponents_resolve_false_true hQ o₀ o₁ ho
  rw [← (Q.resolve c false).card_component, ← (Q.resolve c true).card_component, hsum false,
    hsum true, hT false K₀ K₂ (fun C => ⟨hK C, by rintro (rfl | rfl) <;> assumption⟩),
    hT true K₀' K₂' (fun C => ⟨hK' C, by rintro (rfl | rfl) <;> assumption⟩), hN] at hcount
  by_cases h : K₀ = K₂ <;> by_cases h' : K₀' = K₂'
  · rw [if_pos h, if_pos h'] at hcount
    omega
  · exact Or.inr ⟨h, h'⟩
  · exact Or.inl ⟨h, h'⟩
  · rw [if_neg h, if_neg h'] at hcount
    omega


/-- **The labelled step of a saddle.**  Let `c` be a crossing of a code `Q` with the
merge-or-split property whose two smoothings are planar and carry directions that agree on
their common darts.  Then every labelling of the components of the `0`-smoothing extends, with
one new label `b`, to a labelling of the components of the `1`-smoothing for which the passage
from the first to the second is a merge or a split of labelled codes; the labels of the two
smoothings are related at every dart, at every component without crossings of `Q` and at the
components that touch the saddle. -/
theorem exists_isLabelledStep_resolve {ι : Type*} {Q : PD} (hQ : KhovanovB.IsMergeSplit Q)
    (c : Q.Crossing) (hX : (Q.resolve c false).IsPlanar) (hY : (Q.resolve c true).IsPlanar)
    (o₀ : (Q.resolve c false).Orientation) (o₁ : (Q.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) (lab₀ : (Q.resolve c false).Component → ι)
    (hlab₀ : Function.Injective lab₀) (b : ι) (hb : b ∉ Set.range lab₀) :
    ∃ (κ : StepKind ι) (lab₁ : (Q.resolve c true).Component → ι)
      (hlab₁ : Function.Injective lab₁),
      κ.isSaddle = true ∧
      IsLabelledStep κ ⟨Q.resolve c false, o₀, lab₀, hlab₀⟩
        ⟨Q.resolve c true, o₁, lab₁, hlab₁⟩ ∧
      Set.range lab₁ ⊆ insert b (Set.range lab₀) ∧
      (∀ u : (Q.resolve c false).Dart, κ.Rel (lab₀ ((Q.resolve c false).componentOf u))
        (lab₁ ((Q.resolve c true).componentOf u))) ∧
      (∀ l : Fin Q.loops, κ.Rel (lab₀ ((Q.resolve c false).loopComponent (Fin.castAdd _ l)))
        (lab₁ ((Q.resolve c true).loopComponent (Fin.castAdd _ l)))) ∧
      ∀ C₀ C₁, TouchesSaddle Q c false C₀ → TouchesSaddle Q c true C₁ →
        κ.Rel (lab₀ C₀) (lab₁ C₁) := by
  classical
  obtain ⟨K₀, K₂, K₀', K₂', t₀, t₂, hK, t₀', t₂', hK', hcase⟩ :=
    exists_touchesSaddle_merge_or_split hQ hX hY o₀ o₁ ho
  obtain ⟨ψ, ψ1, ψ2, ψ3, ψ4, ψ5⟩ := exists_componentMap (Q := Q) (c := c) true false K₀ t₀
  rcases hcase with ⟨hne, heq⟩ | ⟨heq, hne⟩
  · -- a merge: the two components of the `0`-smoothing at the saddle become one
    have hab : lab₀ K₀ ≠ lab₀ K₂ := fun h => hne (hlab₀ h)
    have hlab₁ : Function.Injective fun C' => lab₀ (ψ C') := by
      intro C₁ C₂ h
      have h' : ψ C₁ = ψ C₂ := hlab₀ h
      by_cases h1 : TouchesSaddle Q c true C₁ <;> by_cases h2 : TouchesSaddle Q c true C₂
      · have e1 : C₁ = K₀' := (hK' C₁ h1).elim id fun h => h.trans heq.symm
        have e2 : C₂ = K₀' := (hK' C₂ h2).elim id fun h => h.trans heq.symm
        exact e1.trans e2.symm
      · exact absurd ((ψ1 C₂).1 (h' ▸ (ψ1 C₁).2 h1)) h2
      · exact absurd ((ψ1 C₁).1 (h'.symm ▸ (ψ1 C₂).2 h2)) h1
      · exact ψ5 _ _ h1 h2 h'
    have htouch : ∀ C₀ C₁, TouchesSaddle Q c false C₀ → TouchesSaddle Q c true C₁ →
        (StepKind.merge (lab₀ K₀) (lab₀ K₂)).Rel (lab₀ C₀) (lab₀ (ψ C₁)) := by
      intro C₀ C₁ h0 h1
      rw [ψ2 _ h1]
      rcases hK _ h0 with h3 | h3
      · rw [h3]
        exact Or.inl rfl
      · rw [h3]
        exact Or.inr ⟨rfl, rfl⟩
    have hdart : ∀ u : (Q.resolve c false).Dart, (StepKind.merge (lab₀ K₀) (lab₀ K₂)).Rel
        (lab₀ ((Q.resolve c false).componentOf u))
        (lab₀ (ψ ((Q.resolve c true).componentOf u))) := by
      intro u
      by_cases h1 : TouchesSaddle Q c true ((Q.resolve c true).componentOf u)
      · exact htouch _ _ (touchesSaddle_componentOf_resolve true false h1) h1
      · rw [ψ3 u h1]
        exact Or.inl rfl
    have hloop : ∀ l : Fin Q.loops, (StepKind.merge (lab₀ K₀) (lab₀ K₂)).Rel
        (lab₀ ((Q.resolve c false).loopComponent (Fin.castAdd _ l)))
        (lab₀ (ψ ((Q.resolve c true).loopComponent (Fin.castAdd _ l)))) := fun l => by
      rw [ψ4 l]
      exact Or.inl rfl
    refine ⟨.merge (lab₀ K₀) (lab₀ K₂), fun C' => lab₀ (ψ C'), hlab₁, rfl,
      IsLabelledStep.merge Q hQ c o₀ o₁ ho lab₀ hlab₀ _ hlab₁ (lab₀ K₀) (lab₀ K₂) hab hdart hloop
        ?_ ?_ ⟨K₀, t₀, rfl⟩ ⟨K₂, t₂, rfl⟩ ?_, ?_, hdart, hloop, htouch⟩
    · intro C h
      have h1 : ψ C = K₂ := hlab₀ h
      have h2 : TouchesSaddle Q c true C := (ψ1 C).1 (h1 ▸ t₂)
      exact hne ((ψ2 C h2).symm.trans h1)
    · intro C hC
      rcases hK C hC with h | h
      · exact Or.inl (congrArg lab₀ h)
      · exact Or.inr (congrArg lab₀ h)
    · intro C hC
      exact congrArg lab₀ (ψ2 C hC)
    · rintro _ ⟨C, rfl⟩
      exact Set.mem_insert_of_mem _ ⟨ψ C, rfl⟩
  · -- a split: the component of the `0`-smoothing at the saddle becomes two
    have hab : lab₀ K₀ ≠ b := fun h => hb ⟨K₀, h⟩
    have hX₀ : ∀ C, TouchesSaddle Q c false C → C = K₀ := fun C hC =>
      (hK C hC).elim id fun h => h.trans heq.symm
    have hlab₁ : Function.Injective fun C' => if C' = K₂' then b else lab₀ (ψ C') := by
      intro C₁ C₂ h
      by_cases e1 : C₁ = K₂' <;> by_cases e2 : C₂ = K₂'
      · exact e1.trans e2.symm
      · simp only [if_pos e1, if_neg e2] at h
        exact absurd ⟨_, h.symm⟩ hb
      · simp only [if_neg e1, if_pos e2] at h
        exact absurd ⟨_, h⟩ hb
      · simp only [if_neg e1, if_neg e2] at h
        have h' : ψ C₁ = ψ C₂ := hlab₀ h
        by_cases h1 : TouchesSaddle Q c true C₁ <;> by_cases h2 : TouchesSaddle Q c true C₂
        · have e3 : C₁ = K₀' := (hK' C₁ h1).resolve_right e1
          have e4 : C₂ = K₀' := (hK' C₂ h2).resolve_right e2
          exact e3.trans e4.symm
        · exact absurd ((ψ1 C₂).1 (h' ▸ (ψ1 C₁).2 h1)) h2
        · exact absurd ((ψ1 C₁).1 (h'.symm ▸ (ψ1 C₂).2 h2)) h1
        · exact ψ5 _ _ h1 h2 h'
    have htouch : ∀ C₀ C₁, TouchesSaddle Q c false C₀ → TouchesSaddle Q c true C₁ →
        (StepKind.split (lab₀ K₀) b).Rel (lab₀ C₀) (if C₁ = K₂' then b else lab₀ (ψ C₁)) := by
      intro C₀ C₁ h0 h1
      rw [hX₀ C₀ h0]
      by_cases e : C₁ = K₂'
      · rw [if_pos e]
        exact Or.inr ⟨rfl, rfl⟩
      · rw [if_neg e, ψ2 _ h1]
        exact Or.inl rfl
    have hold : ∀ l : Fin Q.loops,
        (Q.resolve c true).loopComponent (Fin.castAdd _ l) ≠ K₂' := by
      intro l h
      rw [← h] at t₂'
      exact absurd ((touchesSaddle_loopComponent_iff _).1 t₂') (not_le.2 l.2)
    have hdart : ∀ u : (Q.resolve c false).Dart, (StepKind.split (lab₀ K₀) b).Rel
        (lab₀ ((Q.resolve c false).componentOf u))
        (if (Q.resolve c true).componentOf u = K₂' then b
          else lab₀ (ψ ((Q.resolve c true).componentOf u))) := by
      intro u
      by_cases h1 : TouchesSaddle Q c true ((Q.resolve c true).componentOf u)
      · exact htouch _ _ (touchesSaddle_componentOf_resolve true false h1) h1
      · have e : (Q.resolve c true).componentOf u ≠ K₂' := fun h => h1 (h ▸ t₂')
        rw [if_neg e, ψ3 u h1]
        exact Or.inl rfl
    have hloop : ∀ l : Fin Q.loops, (StepKind.split (lab₀ K₀) b).Rel
        (lab₀ ((Q.resolve c false).loopComponent (Fin.castAdd _ l)))
        (if (Q.resolve c true).loopComponent (Fin.castAdd _ l) = K₂' then b
          else lab₀ (ψ ((Q.resolve c true).loopComponent (Fin.castAdd _ l)))) := fun l => by
      rw [if_neg (hold l), ψ4 l]
      exact Or.inl rfl
    refine ⟨.split (lab₀ K₀) b, fun C' => if C' = K₂' then b else lab₀ (ψ C'), hlab₁, rfl,
      IsLabelledStep.split Q hQ c o₀ o₁ ho lab₀ hlab₀ _ hlab₁ (lab₀ K₀) b hab hdart hloop
        (fun C h => hb ⟨C, h⟩) ?_ ⟨K₀', t₀', ?_⟩ ⟨K₂', t₂', if_pos rfl⟩
        (fun C hC => congrArg lab₀ (hX₀ C hC)), ?_, hdart, hloop, htouch⟩
    · intro C hC
      by_cases e : C = K₂'
      · exact Or.inr (if_pos e)
      · exact Or.inl ((if_neg e).trans (congrArg lab₀ (ψ2 C hC)))
    · exact (if_neg hne).trans (congrArg lab₀ (ψ2 _ t₀'))
    · rintro _ ⟨C, rfl⟩
      show (if C = K₂' then b else lab₀ (ψ C)) ∈ insert b (Set.range lab₀)
      by_cases e : C = K₂'
      · rw [if_pos e]
        exact Set.mem_insert _ _
      · rw [if_neg e]
        exact Set.mem_insert_of_mem _ ⟨ψ C, rfl⟩

end Diagram.PD
