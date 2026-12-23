/-
Two slices of a network at different places can be read in either order.
-/
import Canon.Lemmas.BMWPlanar.BridgeErase

/-!
# The exchange of the heights of two slices

A list of slices with boxes labelled by `R` and `Q` is followed by the states of
`Canon.Lemmas.BMWPlanar.Model`.  Two slices that follow each other in the list and lie at
different places of the row of hanging points, the second to the right of the first, can be
read in either order:

* `PlanarAlgebraB.BMW.Model.step_step_exchange`: the two orders lead from a well formed state to
  the same state.
* `PlanarAlgebraB.BMW.Model.runWord_exchange`: the two lists of named slices have the same state.
* `PlanarAlgebraB.BMW.Model.Presents.iso_swap`: codes for the same state, with two neighbouring
  boxes listed in the two orders, differ by a relabelling.
* `PlanarAlgebraB.BMW.Model.Presents.iso_exchange`: codes for the two lists of named slices differ
  by a relabelling.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### One slice, read at given hanging points -/

/-- The points that a slice of kind `κ` named `ν` lets hang. -/
def outRow (ν : ℕ) : Bool ⊕ Sigma Label → List Pt
  | Sum.inl false => []
  | Sum.inl true => [Pt.leg ν false, Pt.leg ν true]
  | Sum.inr _ => [Pt.mark ν 1, Pt.mark ν 2]

/-- The pairing after a slice of kind `κ` named `ν` has been read at the hanging points `A`. -/
def actPair (ν : ℕ) : Bool ⊕ Sigma Label → List Pt → (Pt → Pt) → Pt → Pt
  | Sum.inl false, [p, q], e => detach e p q
  | Sum.inr _, [p, q], e => detach (detach e p (Pt.mark ν 0)) q (Pt.mark ν 3)
  | _, _, e => e

/-- The number of strings that a slice of kind `κ` closes when it is read at the hanging
points `A`. -/
def actLoops : Bool ⊕ Sigma Label → List Pt → (Pt → Pt) → ℕ
  | Sum.inl false, [p, q], e => if e p = q then 1 else 0
  | _, _, _ => 0

/-- A box has two end points on its upper side. -/
theorem top_eq_two (i : ℕ) (x : Sigma Label) : Slice.top ((i, Sum.inr x) : Slice Label) = 2 := by
  obtain ⟨k, lab⟩ := x
  cases lab <;> rfl

/-- A slice lets as many points hang as it has end points on its lower side. -/
theorem length_outRow (ν i : ℕ) (κ : Bool ⊕ Sigma Label) :
    (outRow ν κ).length = Slice.bot ((i, κ) : Slice Label) := by
  rcases κ with (_ | _) | ⟨k, lab⟩
  · rfl
  · rfl
  · cases lab <;> rfl

/-- Reading a slice at the place `i` of a row `l ++ A ++ r`, where `l` has `i` points and `A` as
many as the slice has end points on its upper side. -/
theorem step_of_row {S : St} (ν : ℕ) {i : ℕ} (κ : Bool ⊕ Sigma Label) {l A r : List Pt}
    (h : S.row = l ++ A ++ r) (hl : l.length = i)
    (hA : A.length = Slice.top ((i, κ) : Slice Label)) :
    step S (ν, i, κ) =
      ⟨actPair ν κ A S.e, l ++ outRow ν κ ++ r, S.loops + actLoops κ A S.e⟩ := by
  rcases κ with (_ | _) | x
  · have hA2 : A.length = 2 := hA
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hA2
    have e : step S (ν, i, Sum.inl false) = cupStep i S := rfl
    rw [e, cupStep_of_row (p := p) (q := q) (r := r) (by simpa using h) hl]
    simp [actPair, outRow, actLoops]
  · have hA0 : A.length = 0 := hA
    have hA' : A = [] := List.length_eq_zero_iff.1 hA0
    subst hA'
    have e : step S (ν, i, Sum.inl true) = capStep ν i S := rfl
    rw [e, capStep_of_row ν (r := r) (by simpa using h) hl]
    simp [actPair, outRow, actLoops]
  · have hA2 : A.length = 2 := hA.trans (top_eq_two i x)
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hA2
    have e : step S (ν, i, Sum.inr x) = boxStep ν i S := rfl
    rw [e, boxStep_of_row ν (p := p) (q := q) (r := r) (by simpa using h) hl]
    simp [actPair, outRow, actLoops]

/-- A row with enough points splits at two places `d` points apart. -/
theorem exists_row_split {row : List Pt} {i a d b : ℕ} (h : i + a + d + b ≤ row.length) :
    ∃ l A m T r, row = l ++ A ++ m ++ T ++ r ∧ l.length = i ∧ A.length = a ∧ m.length = d ∧
      T.length = b := by
  refine ⟨row.take i, (row.drop i).take a, ((row.drop i).drop a).take d,
    (((row.drop i).drop a).drop d).take b, (((row.drop i).drop a).drop d).drop b, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [List.append_assoc, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.length_take, List.length_drop, List.length_drop]; omega
  · rw [List.length_take, List.length_drop, List.length_drop, List.length_drop]; omega

/-! ### Cuts at different places commute -/

/-- Cutting a pair of hanging points out of a pairing commutes with attaching a box at two
other hanging points, and the pair closes a string before the box is attached exactly if it
does after. -/
theorem detach_box_comm {e : Pt → Pt} (he : IsPairing e) {p q p' q' : Pt} {ν : ℕ}
    (hpq : p ≠ q) (hpp' : p ≠ p') (hpq' : p ≠ q') (hqp' : q ≠ p') (hqq' : q ≠ q')
    (hm : ∀ k, e (Pt.mark ν k) = Pt.dart ν k)
    (hpm : ∀ k, p ≠ Pt.mark ν k) (hqm : ∀ k, q ≠ Pt.mark ν k) (hp'm : ∀ k, p' ≠ Pt.mark ν k)
    (hq'm : ∀ k, q' ≠ Pt.mark ν k)
    (hpd : ∀ c k, p ≠ Pt.dart c k) (hqd : ∀ c k, q ≠ Pt.dart c k)
    (hp'd : ∀ c k, p' ≠ Pt.dart c k) (hq'd : ∀ c k, q' ≠ Pt.dart c k) :
    detach (detach (detach e p q) p' (Pt.mark ν 0)) q' (Pt.mark ν 3) =
        detach (detach (detach e p' (Pt.mark ν 0)) q' (Pt.mark ν 3)) p q ∧
      (if e p = q then 1 else 0 : ℕ) =
        if detach (detach e p' (Pt.mark ν 0)) q' (Pt.mark ν 3) p = q then 1 else 0 := by
  have hi := he.1
  have hn := he.2
  have h30 : Pt.mark ν 3 ≠ Pt.mark ν 0 := by simp; decide
  have P1 := he.detach p' (Pt.mark ν 0)
  have Pc := he.detach p q
  have c1 : detach (detach e p q) p' (Pt.mark ν 0) = detach (detach e p' (Pt.mark ν 0)) p q :=
    detach_detach_comm hi hn hpq (hp'm 0) hpp' (hpm 0) hqp' (hqm 0)
  have c2 : detach (detach (detach e p' (Pt.mark ν 0)) p q) q' (Pt.mark ν 3) =
      detach (detach (detach e p' (Pt.mark ν 0)) q' (Pt.mark ν 3)) p q :=
    detach_detach_comm P1.1 P1.2 hpq (hq'm 3) hpq' (hpm 3) hqq' (hqm 3)
  have l1 := detach_closed_comm hi hn hpq (hp'm 0) hpp' (hpm 0) hqp' (hqm 0)
  have l2 := detach_closed_comm P1.1 P1.2 hpq (hq'm 3) hpq' (hpm 3) hqq' (hqm 3)
  have z1 : e p' ≠ Pt.mark ν 0 := fun hh => hp'd ν 0 (by rw [← hm 0, ← hh, hi])
  have hdm : detach e p q (Pt.mark ν 0) = Pt.dart ν 0 := by
    rw [detach_of_apply_ne hi (hpm 0).symm (hqm 0).symm, hm]
    · rw [hm]; exact (hpd ν 0).symm
    · rw [hm]; exact (hqd ν 0).symm
  have z2 : detach e p q p' ≠ Pt.mark ν 0 := fun hh => hp'd ν 0 (by rw [← hdm, ← hh, Pc.1])
  have hpm1 : detach e p' (Pt.mark ν 0) (Pt.mark ν 3) = Pt.dart ν 3 := by
    rw [detach_of_apply_ne hi (hp'm 3).symm h30, hm]
    · rw [hm]; exact (hp'd ν 3).symm
    · rw [hm]; exact fun hh => nomatch hh
  have z3 : detach e p' (Pt.mark ν 0) q' ≠ Pt.mark ν 3 := fun hh =>
    hq'd ν 3 (by rw [← hpm1, ← hh, P1.1])
  have Pc1 := P1.detach p q
  have hdm1 : detach (detach e p' (Pt.mark ν 0)) p q (Pt.mark ν 3) = Pt.dart ν 3 := by
    rw [detach_of_apply_ne P1.1 (hpm 3).symm (hqm 3).symm, hpm1]
    · rw [hpm1]; exact (hpd ν 3).symm
    · rw [hpm1]; exact (hqd ν 3).symm
  have z4 : detach (detach e p' (Pt.mark ν 0)) p q q' ≠ Pt.mark ν 3 := fun hh =>
    hq'd ν 3 (by rw [← hdm1, ← hh, Pc1.1])
  refine ⟨by rw [c1, c2], ?_⟩
  rw [if_neg z2, if_neg z1] at l1
  rw [if_neg z4, if_neg z3] at l2
  omega

/-- Attaching two boxes with different names at four different hanging points can be done in
either order. -/
theorem detach_box_box_comm {e : Pt → Pt} (he : IsPairing e) {p q p' q' : Pt} {ν ν' : ℕ}
    (hν : ν ≠ ν') (hpp' : p ≠ p') (hpq' : p ≠ q') (hqp' : q ≠ p') (hqq' : q ≠ q')
    (h1 : ∀ k, p ≠ Pt.mark ν k) (h2 : ∀ k, q ≠ Pt.mark ν k) (h3 : ∀ k, p' ≠ Pt.mark ν k)
    (h4 : ∀ k, q' ≠ Pt.mark ν k) (h1' : ∀ k, p ≠ Pt.mark ν' k) (h2' : ∀ k, q ≠ Pt.mark ν' k)
    (h3' : ∀ k, p' ≠ Pt.mark ν' k) (h4' : ∀ k, q' ≠ Pt.mark ν' k) :
    detach (detach (detach (detach e p (Pt.mark ν 0)) q (Pt.mark ν 3)) p' (Pt.mark ν' 0)) q'
        (Pt.mark ν' 3) =
      detach (detach (detach (detach e p' (Pt.mark ν' 0)) q' (Pt.mark ν' 3)) p (Pt.mark ν 0)) q
        (Pt.mark ν 3) := by
  have mm : ∀ k k', Pt.mark ν k ≠ Pt.mark ν' k' := fun k k' hh => hν (by injection hh)
  have P1 := he.detach p (Pt.mark ν 0)
  have P1' := he.detach p' (Pt.mark ν' 0)
  have P2 := P1.detach p' (Pt.mark ν' 0)
  -- move the second cut of the first box behind the first cut of the second box
  have s1 : detach (detach (detach e p (Pt.mark ν 0)) q (Pt.mark ν 3)) p' (Pt.mark ν' 0) =
      detach (detach (detach e p (Pt.mark ν 0)) p' (Pt.mark ν' 0)) q (Pt.mark ν 3) :=
    detach_detach_comm P1.1 P1.2 (h2 3) (h3' 0) hqp' (h2' 0) (h3 3).symm (mm 3 0)
  have s2 : detach (detach (detach (detach e p (Pt.mark ν 0)) p' (Pt.mark ν' 0)) q (Pt.mark ν 3))
      q' (Pt.mark ν' 3) =
      detach (detach (detach (detach e p (Pt.mark ν 0)) p' (Pt.mark ν' 0)) q' (Pt.mark ν' 3)) q
        (Pt.mark ν 3) :=
    detach_detach_comm P2.1 P2.2 (h2 3) (h4' 3) hqq' (h2' 3) (h4 3).symm (mm 3 3)
  have s3 : detach (detach e p (Pt.mark ν 0)) p' (Pt.mark ν' 0) =
      detach (detach e p' (Pt.mark ν' 0)) p (Pt.mark ν 0) :=
    detach_detach_comm he.1 he.2 (h1 0) (h3' 0) hpp' (h1' 0) (h3 0).symm (mm 0 0)
  have s4 : detach (detach (detach e p' (Pt.mark ν' 0)) p (Pt.mark ν 0)) q' (Pt.mark ν' 3) =
      detach (detach (detach e p' (Pt.mark ν' 0)) q' (Pt.mark ν' 3)) p (Pt.mark ν 0) :=
    detach_detach_comm P1'.1 P1'.2 (h1 0) (h4' 3) hpq' (h1' 3) (h4 0).symm (mm 0 3)
  rw [s1, s2, s3, s4]

/-- Two slices read at different hanging points act on the pairing, and close strings, in
either order alike. -/
theorem actPair_comm {e : Pt → Pt} (he : IsPairing e) {ν₁ ν₂ : ℕ} (κ t : Bool ⊕ Sigma Label)
    {A T : List Pt} (hA : A.length = Slice.top ((0, κ) : Slice Label))
    (hT : T.length = Slice.top ((0, t) : Slice Label)) (hnd : (A ++ T).Nodup)
    (hmk : ∀ x ∈ A ++ T, ∀ c k, x ≠ Pt.dart c k)
    (hf₁ : ∀ x ∈ named (ν₁, ((0, κ) : Slice Label)), e x = base x ∧ x ∉ A ++ T)
    (hf₂ : ∀ x ∈ named (ν₂, ((0, t) : Slice Label)), e x = base x ∧ x ∉ A ++ T)
    (hdis : Disjoint (named (ν₁, ((0, κ) : Slice Label))) (named (ν₂, ((0, t) : Slice Label)))) :
    actPair ν₂ t T (actPair ν₁ κ A e) = actPair ν₁ κ A (actPair ν₂ t T e) ∧
      actLoops κ A e + actLoops t T (actPair ν₁ κ A e) =
        actLoops t T e + actLoops κ A (actPair ν₂ t T e) := by
  rcases κ with (_ | _) | x
  · -- a cup
    have hA2 : A.length = 2 := hA
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hA2
    rcases t with (_ | _) | y
    · have hT2 : T.length = 2 := hT
      obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 hT2
      have hpq : p ≠ q := by intro h; subst h; simp at hnd
      have hp'q' : p' ≠ q' := by intro h; subst h; simp at hnd
      have hpp' : p ≠ p' := by intro h; subst h; simp at hnd
      have hpq' : p ≠ q' := by intro h; subst h; simp at hnd
      have hqp' : q ≠ p' := by intro h; subst h; simp at hnd
      have hqq' : q ≠ q' := by intro h; subst h; simp at hnd
      exact ⟨detach_detach_comm he.1 he.2 hpq hp'q' hpp' hpq' hqp' hqq',
        detach_closed_comm he.1 he.2 hpq hp'q' hpp' hpq' hqp' hqq'⟩
    · have hT0 : T.length = 0 := hT
      have hT' : T = [] := List.length_eq_zero_iff.1 hT0
      subst hT'
      exact ⟨rfl, (Nat.add_zero _).trans (Nat.zero_add _).symm⟩
    · have hT2 : T.length = 2 := hT.trans (top_eq_two 0 y)
      obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 hT2
      have hpq : p ≠ q := by intro h; subst h; simp at hnd
      have hpp' : p ≠ p' := by intro h; subst h; simp at hnd
      have hpq' : p ≠ q' := by intro h; subst h; simp at hnd
      have hqp' : q ≠ p' := by intro h; subst h; simp at hnd
      have hqq' : q ≠ q' := by intro h; subst h; simp at hnd
      have hm : ∀ k, e (Pt.mark ν₂ k) = Pt.dart ν₂ k ∧ Pt.mark ν₂ k ∉ [p, q] ++ [p', q'] :=
        fun k => hf₂ _ ⟨k, rfl⟩
      have hx : ∀ z ∈ [p, q] ++ [p', q'], ∀ k, z ≠ Pt.mark ν₂ k := fun z hz k h =>
        (hm k).2 (h ▸ hz)
      obtain ⟨h1, h2⟩ := detach_box_comm he (ν := ν₂) hpq hpp' hpq' hqp' hqq' (fun k => (hm k).1)
        (hx p (by simp)) (hx q (by simp)) (hx p' (by simp)) (hx q' (by simp))
        (hmk p (by simp)) (hmk q (by simp)) (hmk p' (by simp)) (hmk q' (by simp))
      exact ⟨h1, (Nat.add_zero _).trans (h2.trans (Nat.zero_add _).symm)⟩
  · -- a cap
    have hA0 : A.length = 0 := hA
    have hA' : A = [] := List.length_eq_zero_iff.1 hA0
    subst hA'
    rcases t with (_ | _) | y
    · have hT2 : T.length = 2 := hT
      obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 hT2
      exact ⟨rfl, (Nat.zero_add _).trans (Nat.add_zero _).symm⟩
    · exact ⟨rfl, by simp [actLoops]⟩
    · have hT2 : T.length = 2 := hT.trans (top_eq_two 0 y)
      obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 hT2
      exact ⟨rfl, by simp [actLoops]⟩
  · -- a box
    have hA2 : A.length = 2 := hA.trans (top_eq_two 0 x)
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hA2
    have hm : ∀ k, e (Pt.mark ν₁ k) = Pt.dart ν₁ k ∧ Pt.mark ν₁ k ∉ [p, q] ++ T :=
      fun k => hf₁ _ ⟨k, rfl⟩
    have hx : ∀ z ∈ [p, q] ++ T, ∀ k, z ≠ Pt.mark ν₁ k := fun z hz k h => (hm k).2 (h ▸ hz)
    rcases t with (_ | _) | y
    · have hT2 : T.length = 2 := hT
      obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 hT2
      have hp'q' : p' ≠ q' := by intro h; subst h; simp at hnd
      have hpp' : p ≠ p' := by intro h; subst h; simp at hnd
      have hpq' : p ≠ q' := by intro h; subst h; simp at hnd
      have hqp' : q ≠ p' := by intro h; subst h; simp at hnd
      have hqq' : q ≠ q' := by intro h; subst h; simp at hnd
      obtain ⟨h1, h2⟩ := detach_box_comm he (ν := ν₁) hp'q' hpp'.symm hqp'.symm hpq'.symm
        hqq'.symm (fun k => (hm k).1) (hx p' (by simp)) (hx q' (by simp)) (hx p (by simp))
        (hx q (by simp)) (hmk p' (by simp)) (hmk q' (by simp)) (hmk p (by simp))
        (hmk q (by simp))
      exact ⟨h1.symm, (Nat.zero_add _).trans (h2.symm.trans (Nat.add_zero _).symm)⟩
    · have hT0 : T.length = 0 := hT
      have hT' : T = [] := List.length_eq_zero_iff.1 hT0
      subst hT'
      exact ⟨rfl, by simp [actLoops]⟩
    · have hT2 : T.length = 2 := hT.trans (top_eq_two 0 y)
      obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 hT2
      have hpp' : p ≠ p' := by intro h; subst h; simp at hnd
      have hpq' : p ≠ q' := by intro h; subst h; simp at hnd
      have hqp' : q ≠ p' := by intro h; subst h; simp at hnd
      have hqq' : q ≠ q' := by intro h; subst h; simp at hnd
      have hm' : ∀ k, e (Pt.mark ν₂ k) = Pt.dart ν₂ k ∧ Pt.mark ν₂ k ∉ [p, q] ++ [p', q'] :=
        fun k => hf₂ _ ⟨k, rfl⟩
      have hx' : ∀ z ∈ [p, q] ++ [p', q'], ∀ k, z ≠ Pt.mark ν₂ k := fun z hz k h =>
        (hm' k).2 (h ▸ hz)
      have hν : ν₁ ≠ ν₂ := by
        rintro rfl
        exact Set.disjoint_left.1 hdis ⟨0, rfl⟩ ⟨0, rfl⟩
      exact ⟨(detach_box_box_comm he hν hpp' hpq' hqp' hqq' (hx p (by simp)) (hx q (by simp))
        (hx p' (by simp)) (hx q' (by simp)) (hx' p (by simp)) (hx' q (by simp))
        (hx' p' (by simp)) (hx' q' (by simp))), by simp [actLoops]⟩

/-- Two slices that are read at different places of the row of hanging points can be read in
either order: the slice `g`, and a slice of kind `t` that lies `d` strings to the right of
it. -/
theorem step_step_exchange {S : St} (hS : WF S) {ν₁ ν₂ : ℕ} (g : Slice Label)
    (t : Bool ⊕ Sigma Label) (d : ℕ) (hf₁ : Fresh S (ν₁, g))
    (hf₂ : Fresh S (ν₂, (g.pos + g.bot + d, t)))
    (hdis : Disjoint (named (ν₁, g)) (named (ν₂, ((g.pos + g.bot + d, t) : Slice Label))))
    (hrow : g.pos + g.top + d + Slice.top ((0, t) : Slice Label) ≤ S.row.length) :
    step (step S (ν₁, g)) (ν₂, (g.pos + g.bot + d, t)) =
      step (step S (ν₂, (g.pos + g.top + d, t))) (ν₁, g) := by
  obtain ⟨i, κ⟩ := g
  simp only [Slice.pos] at hf₂ hdis hrow ⊢
  obtain ⟨l, A, m, T, r, hr, hl, hA, hm, hT⟩ := exists_row_split hrow
  have top_t : ∀ j, Slice.top ((j, t) : Slice Label) = Slice.top ((0, t) : Slice Label) := by
    intro j; rcases t with (_ | _) | y <;> rfl
  have top_κ : Slice.top ((0, κ) : Slice Label) = Slice.top ((i, κ) : Slice Label) := by
    rcases κ with (_ | _) | y <;> rfl
  have named_t : ∀ j, named (ν₂, ((j, t) : Slice Label)) = named (ν₂, ((0, t) : Slice Label)) := by
    intro j; rcases t with (_ | _) | y <;> rfl
  have named_κ : named (ν₁, ((i, κ) : Slice Label)) = named (ν₁, ((0, κ) : Slice Label)) := by
    rcases κ with (_ | _) | y <;> rfl
  have hsub : ∀ z ∈ A ++ T, z ∈ S.row := by
    intro z hz
    rw [hr]
    simp only [List.mem_append] at hz ⊢
    tauto
  have hnd : (A ++ T).Nodup := by
    have h := hS.nodup
    rw [hr] at h
    refine h.sublist ?_
    have s1 : (A ++ T).Sublist (A ++ (m ++ T)) :=
      List.Sublist.append_left (List.sublist_append_right m T) A
    have s2 : (A ++ (m ++ T)).Sublist (l ++ (A ++ (m ++ T)) ++ r) :=
      (List.sublist_append_right l _).trans (List.sublist_append_left _ r)
    simpa [List.append_assoc] using s1.trans s2
  obtain ⟨hE, hC⟩ := actPair_comm hS.pairing (ν₁ := ν₁) (ν₂ := ν₂) κ t (hA.trans top_κ.symm) hT
    hnd (fun z hz => hS.marker z (hsub z hz))
    (fun z hz => ⟨(hf₁ z (named_κ ▸ hz)).1, fun h => (hf₁ z (named_κ ▸ hz)).2 (hsub z h)⟩)
    (fun z hz => ⟨(hf₂ z ((named_t _).symm ▸ hz)).1,
      fun h => (hf₂ z ((named_t _).symm ▸ hz)).2 (hsub z h)⟩)
    (by rw [← named_κ, ← named_t (i + Slice.bot ((i, κ) : Slice Label) + d)]; exact hdis)
  have e1 : step S (ν₁, i, κ) =
      ⟨actPair ν₁ κ A S.e, l ++ outRow ν₁ κ ++ (m ++ T ++ r), S.loops + actLoops κ A S.e⟩ :=
    step_of_row ν₁ κ (by rw [hr]; simp only [List.append_assoc]) hl hA
  have e2 : step S (ν₂, i + Slice.top ((i, κ) : Slice Label) + d, t) =
      ⟨actPair ν₂ t T S.e, l ++ A ++ m ++ outRow ν₂ t ++ r, S.loops + actLoops t T S.e⟩ :=
    step_of_row ν₂ t hr (by simp only [List.length_append, hl, hA, hm]) (hT.trans (top_t _).symm)
  show step (step S (ν₁, i, κ)) (ν₂, i + Slice.bot ((i, κ) : Slice Label) + d, t) =
    step (step S (ν₂, i + Slice.top ((i, κ) : Slice Label) + d, t)) (ν₁, i, κ)
  rw [e1, e2,
    step_of_row ν₂ t (l := l ++ outRow ν₁ κ ++ m) (A := T) (r := r)
      (by simp only [List.append_assoc])
      (by simp only [List.length_append, hl, hm, length_outRow ν₁ i κ])
      (hT.trans (top_t _).symm),
    step_of_row ν₁ κ (l := l) (A := A) (r := m ++ outRow ν₂ t ++ r)
      (by simp only [List.append_assoc]) hl hA]
  refine St.ext hE (by simp only [List.append_assoc]) ?_
  show S.loops + actLoops κ A S.e + actLoops t T (actPair ν₁ κ A S.e) =
    S.loops + actLoops t T S.e + actLoops κ A (actPair ν₂ t T S.e)
  omega

/-- The two lists of named slices of a height exchange give the same state. -/
theorem runWord_exchange {nu nv : List (ℕ × Slice Label)} {ν₁ ν₂ : ℕ} (g : Slice Label)
    (t : Bool ⊕ Sigma Label) (d : ℕ)
    (hadm : Admissible (nu ++ [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] ++ nv))
    (hrow : g.pos + g.top + d + Slice.top ((0, t) : Slice Label) ≤ (runWord nu init).row.length) :
    runWord (nu ++ [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] ++ nv) init =
      runWord (nu ++ [(ν₂, (g.pos + g.top + d, t)), (ν₁, g)] ++ nv) init := by
  have hS₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  have hf₁ : Fresh (runWord nu init) (ν₁, g) := fresh_runWord_init hadm.left (by simp)
  have hf₂ : Fresh (runWord nu init) (ν₂, (g.pos + g.bot + d, t)) :=
    fresh_runWord_init hadm.left (by simp)
  have hdis : Disjoint (named (ν₁, g)) (named (ν₂, (g.pos + g.bot + d, t))) := by
    have h := hadm.left.right
    rw [Admissible, List.pairwise_cons] at h
    exact h.1 _ (by simp)
  rw [runWord_append, runWord_append, runWord_append, runWord_append]
  congr 1
  exact step_step_exchange hS₀ g t d hf₁ hf₂ hdis hrow

/-! ### Boxes listed in the other order -/

/-- The entries of a list with two neighbours exchanged. -/
theorem getD_swap_neighbours {α : Type*} (u : List α) (p q : α) (v : List α) (dflt : α) (n : ℕ) :
    (u ++ q :: p :: v).getD (if n = u.length then u.length + 1 else if n = u.length + 1
      then u.length else n) dflt = (u ++ p :: q :: v).getD n dflt := by
  simp only [List.getD_eq_getElem?_getD]
  congr 1
  by_cases h0 : n = u.length
  · subst h0
    simp
  · rw [if_neg h0]
    by_cases h1 : n = u.length + 1
    · subst h1
      simp
    · rw [if_neg h1]
      rcases Nat.lt_or_ge n u.length with h | h
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
      · rw [List.getElem?_append_right h, List.getElem?_append_right h]
        obtain ⟨m, hm⟩ : ∃ m, n - u.length = m + 2 := ⟨n - u.length - 2, by omega⟩
        rw [hm]
        rfl

/-- Two codes that have the arcs of the same state differ by a relabelling when their lists of
names and flags of the boxes differ by the exchange of two neighbours. -/
theorem Presents.iso_swap {a b : List ℕ} {fa fb : List Bool} (hlen : fa.length = a.length)
    {x y : ℕ} {fx fy : Bool} {S : St} {D D' : PD}
    (h : Presents (a ++ x :: y :: b) (fa ++ fx :: fy :: fb) S D)
    (h' : Presents (a ++ y :: x :: b) (fa ++ fy :: fx :: fb) S D')
    (hnd : (a ++ x :: y :: b).Nodup) : D.Iso D' := by
  have hnd' : (a ++ y :: x :: b).Nodup :=
    (List.Perm.append_left a (List.Perm.swap x y b)).nodup_iff.2 hnd
  have hlen1 : (a ++ x :: y :: b).length = (a ++ y :: x :: b).length := by simp
  have hk0 : a.length < (a ++ x :: y :: b).length := by simp
  have hk1 : a.length + 1 < (a ++ x :: y :: b).length := by simp
  have hσ : ∀ c : Fin (a ++ x :: y :: b).length,
      ((finCongr hlen1 (Equiv.swap ⟨a.length, hk0⟩ ⟨a.length + 1, hk1⟩ c) :
        Fin (a ++ y :: x :: b).length) : ℕ) =
        if (c : ℕ) = a.length then a.length + 1 else if (c : ℕ) = a.length + 1
          then a.length else c := by
    intro c
    rw [finCongr_apply, Fin.val_cast, Equiv.swap_apply_def]
    by_cases h0 : (c : ℕ) = a.length
    · rw [if_pos (Fin.ext h0), if_pos h0]
    · rw [if_neg (fun hc => h0 (congrArg Fin.val hc)), if_neg h0]
      by_cases h1 : (c : ℕ) = a.length + 1
      · rw [if_pos (Fin.ext h1), if_pos h1]
      · rw [if_neg (fun hc => h1 (congrArg Fin.val hc)), if_neg h1]
  refine h.iso h' hnd' ((Equiv.swap ⟨a.length, hk0⟩ ⟨a.length + 1, hk1⟩).trans (finCongr hlen1))
    (fun c => ?_) (fun c => ?_) (fun _ => 0) (fun _ => Or.inl rfl)
    (fun c k => by rw [turn_zero, turn_zero]) rfl
  · rw [Equiv.trans_apply, hσ c]
    exact getD_swap_neighbours a x y b 0 c
  · rw [Equiv.trans_apply, hσ c, ← hlen]
    exact getD_swap_neighbours fa fx fy fb false c

/-! ### The codes -/

/-- **Height exchange does not change the code.**  Codes that have the arcs of the states read
off two lists of named slices that differ by the exchange of the heights of two slices at
different places differ by a relabelling. -/
theorem Presents.iso_exchange {nu nv : List (ℕ × Slice Label)} {D D' : PD} {ν₁ ν₂ : ℕ}
    (g : Slice Label) (t : Bool ⊕ Sigma Label) (d : ℕ)
    (hadm : Admissible (nu ++ [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] ++ nv))
    (hrow : g.pos + g.top + d + Slice.top ((0, t) : Slice Label) ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] ++ nv))
      (boxFlags ((nu ++ [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ [(ν₂, (g.pos + g.top + d, t)), (ν₁, g)] ++ nv))
      (boxFlags ((nu ++ [(ν₂, (g.pos + g.top + d, t)), (ν₁, g)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν₂, (g.pos + g.top + d, t)), (ν₁, g)] ++ nv) init) D') : D.Iso D' := by
  rw [← runWord_exchange g t d hadm hrow] at hD'
  have hnd := nodup_boxNames hadm
  have hcase : (boxNames [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] =
        boxNames [(ν₂, (g.pos + g.top + d, t)), (ν₁, g)] ∧
      boxFlags ([(ν₁, g), (ν₂, (g.pos + g.bot + d, t))].map Prod.snd) =
        boxFlags ([(ν₂, (g.pos + g.top + d, t)), (ν₁, g)].map Prod.snd)) ∨
      ∃ f₁ f₂ : Bool, boxNames [(ν₁, g), (ν₂, (g.pos + g.bot + d, t))] = [ν₁, ν₂] ∧
        boxNames [(ν₂, (g.pos + g.top + d, t)), (ν₁, g)] = [ν₂, ν₁] ∧
        boxFlags ([(ν₁, g), (ν₂, (g.pos + g.bot + d, t))].map Prod.snd) = [f₁, f₂] ∧
        boxFlags ([(ν₂, (g.pos + g.top + d, t)), (ν₁, g)].map Prod.snd) = [f₂, f₁] := by
    obtain ⟨i, (_ | _) | ⟨k, (_ | _)⟩⟩ := g <;> obtain (_ | _) | ⟨k', (_ | _)⟩ := t <;>
      first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr ⟨_, _, rfl, rfl, rfl, rfl⟩
  rw [boxNames_append, boxNames_append, List.map_append, List.map_append, boxFlags_append,
    boxFlags_append] at hD hD'
  rw [boxNames_append, boxNames_append] at hnd
  rcases hcase with ⟨h1, h2⟩ | ⟨f₁, f₂, h1, h2, h3, h4⟩
  · rw [← h1, ← h2] at hD'
    exact hD.iso_of_eq hD' hnd
  · rw [h1, h3] at hD
    rw [h2, h4] at hD'
    rw [h1] at hnd
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hD hD' hnd
    exact Presents.iso_swap (by rw [length_boxFlags]) hD hD' hnd

end Model

end BMW

end PlanarAlgebraB
