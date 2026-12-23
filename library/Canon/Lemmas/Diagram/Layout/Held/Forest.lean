/-
A spanning forest that starts from held arcs of a frame.
-/
import Canon.Lemmas.Diagram.Layout.Forest
import Canon.Lemmas.Diagram.Layout.Held.Chord
import Canon.Lemmas.Diagram.Layout.Held.TreeMatch

/-!
# Spanning forests that start from held arcs

In a finite graph the tree of a connected part may be rooted at any of its nodes.  When the held
arcs of a frame are contracted to one node and the trees start there, the result is a forest that
spans with the held arcs.

## Main results

* `Diagram.Layout.exists_rootedForest_at`: a forest one of whose roots is given.
* `Diagram.Layout.Frame.exists_forestOff`: a forest that starts from the held arcs.
-/

noncomputable section

namespace Diagram.Layout

/-- The arcs of `S` have among them a forest with the same connected parts, in which each arc has an
end, its leaf, that is neither a given node nor its other end nor an end of another arc of no
greater height. -/
theorem exists_rootedForest_at {ι A : Type*} [Fintype A] (ends : A → Bool → ι) (S : Set A) (r : ι) :
    ∃ (T : Finset A) (leaf : A → Bool) (ht : A → ℕ),
      (∀ a ∈ T, a ∈ S) ∧
      (∀ a ∈ T, ends a (leaf a) ≠ r ∧ ends a (leaf a) ≠ ends a (!leaf a)) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ht b ≤ ht a → ∀ v, ends a (leaf a) ≠ ends b v) ∧
      ∀ u v, Relation.EqvGen (fun p q => ∃ a ∈ S, p = ends a false ∧ q = ends a true) u v →
        Relation.EqvGen (fun p q => ∃ a ∈ T, p = ends a false ∧ q = ends a true) u v := by
  classical
  let Adj : ι → ι → Prop := fun p q => ∃ a ∈ S, p = ends a false ∧ q = ends a true
  let s : Setoid ι := Relation.EqvGen.setoid Adj
  let root : ι → ι := fun v => if Relation.EqvGen Adj v r then r else (Quotient.mk s v).out
  let step : ι → ι → Prop := fun p q => Adj p q ∨ Adj q p
  let near : ℕ → ι → Prop := fun n => Nat.rec (fun v => v = root v)
    (fun _ before v => ∃ u, before u ∧ step u v) n
  have hroot : ∀ u v, Relation.EqvGen Adj u v → root u = root v := fun u v h => by
    by_cases hr : Relation.EqvGen Adj v r
    · rw [show root u = r from if_pos (h.trans _ _ _ hr), show root v = r from if_pos hr]
    · rw [show root u = _ from if_neg fun h' => hr ((h.symm _ _).trans _ _ _ h'),
        show root v = _ from if_neg hr]
      exact congrArg Quotient.out (Quotient.sound (s := s) h)
  have hrel : ∀ v, Relation.EqvGen Adj (root v) v := fun v => by
    by_cases hr : Relation.EqvGen Adj v r
    · rw [show root v = r from if_pos hr]
      exact hr.symm _ _
    · rw [show root v = _ from if_neg hr]
      exact Quotient.mk_out (s := s) v
  have hrootroot : ∀ v, root v = root (root v) := fun v =>
    hroot _ _ (Relation.EqvGen.symm _ _ (hrel v))
  have hclosed : ∀ u v, Relation.EqvGen Adj u v →
      ((∃ n, near n u) → ∃ n, near n v) ∧ ((∃ n, near n v) → ∃ n, near n u) := by
    intro u v h
    induction h with
    | rel p q h =>
      exact ⟨fun ⟨n, hn⟩ => ⟨n + 1, p, hn, Or.inl h⟩, fun ⟨n, hn⟩ => ⟨n + 1, q, hn, Or.inr h⟩⟩
    | refl p => exact ⟨id, id⟩
    | symm p q _ ih => exact ⟨ih.2, ih.1⟩
    | trans p q r _ _ ih ih' => exact ⟨ih'.1 ∘ ih.1, ih.2 ∘ ih'.2⟩
  have hex : ∀ v, ∃ n, near n v := fun v =>
    (hclosed (root v) v (hrel v)).1 ⟨0, hrootroot v⟩
  let dist : ι → ℕ := fun v => sInf {n | near n v}
  have hparent : ∀ v, dist v ≠ 0 → ∃ p : A × Bool,
      p.1 ∈ S ∧ ends p.1 p.2 = v ∧ dist (ends p.1 (!p.2)) + 1 = dist v := by
    intro v hv
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hv
    have hspec : near (dist v) v := Nat.sInf_mem (hex v)
    rw [hn] at hspec
    obtain ⟨u, hu, hstep⟩ := hspec
    have hle : dist u ≤ n := Nat.sInf_le (s := {n | near n u}) hu
    have hge : dist v ≤ dist u + 1 :=
      Nat.sInf_le (s := {n | near n v}) ⟨u, Nat.sInf_mem (hex u), hstep⟩
    rcases hstep with ⟨a, ha, h1, h2⟩ | ⟨a, ha, h1, h2⟩
    · refine ⟨(a, true), ha, h2.symm, ?_⟩
      show dist (ends a false) + 1 = _
      rw [← h1]
      omega
    · refine ⟨(a, false), ha, h1.symm, ?_⟩
      show dist (ends a true) + 1 = _
      rw [← h2]
      omega
  let parentOf : ∀ v, dist v ≠ 0 → A × Bool := fun v hv => (hparent v hv).choose
  let T : Finset A := Finset.univ.filter fun a =>
    ∃ v, ∃ hv : dist v ≠ 0, (parentOf v hv).1 = a
  let leaf : A → Bool := fun a => decide (dist (ends a false) < dist (ends a true))
  have hleaf : ∀ a ∈ T, a ∈ S ∧ dist (ends a (!leaf a)) < dist (ends a (leaf a)) ∧
      ∀ hd, (parentOf (ends a (leaf a)) hd).1 = a := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨hS, hend, hdist⟩ : (parentOf v hv).1 ∈ S ∧
        ends (parentOf v hv).1 (parentOf v hv).2 = v ∧
        dist (ends (parentOf v hv).1 (!(parentOf v hv).2)) + 1 = dist v :=
      (hparent v hv).choose_spec
    have hl : leaf (parentOf v hv).1 = (parentOf v hv).2 := by
      cases hb : (parentOf v hv).2 <;> rw [hb] at hend hdist <;>
        simp only [Bool.not_true, Bool.not_false] at hdist <;>
        simp only [leaf, hend, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] <;> omega
    refine ⟨hS, ?_, ?_⟩
    · rw [hl, hend]
      omega
    · rw [hl]
      generalize hw : ends (parentOf v hv).1 (parentOf v hv).2 = w
      rw [hend] at hw
      subst hw
      exact fun _ => rfl
  refine ⟨T, leaf, fun a => dist (ends a (leaf a)), fun a ha => (hleaf a ha).1, ?_, ?_, ?_⟩
  · intro a ha
    have := (hleaf a ha).2.1
    refine ⟨fun hr => ?_, fun heq => ?_⟩
    · have h0 : dist (ends a (leaf a)) ≤ 0 := Nat.sInf_le (s := {n | near n (ends a (leaf a))})
        (show ends a (leaf a) = root (ends a (leaf a)) by
          rw [hr]
          exact (if_pos (Relation.EqvGen.refl r)).symm)
      omega
    · rw [← heq] at this
      omega
  · intro a ha b hb hab hle v heq
    obtain ⟨-, hdb, hpb⟩ := hleaf b hb
    obtain ⟨-, hda, hpa⟩ := hleaf a ha
    dsimp only at hle
    by_cases hv : v = leaf b
    · subst hv
      have hd : dist (ends b (leaf b)) ≠ 0 := by omega
      have h1 := hpb hd
      revert hpa
      rw [heq]
      intro hpa
      exact hab ((hpa hd).symm.trans h1)
    · have : v = !leaf b := Bool.eq_not.2 hv
      subst this
      rw [heq] at hle
      omega
  · intro u v huv
    have tojoin : ∀ n w, dist w = n → Relation.EqvGen
        (fun p q => ∃ a ∈ T, p = ends a false ∧ q = ends a true) (root w) w := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hw
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have h0 : near (dist w) w := Nat.sInf_mem (hex w)
          rw [hw] at h0
          have h0' : w = root w := h0
          rw [← h0']
          exact Relation.EqvGen.refl w
        · have hd : dist w ≠ 0 := by omega
          obtain ⟨hS, hend, hdist⟩ := (hparent w hd).choose_spec
          change (parentOf w hd).1 ∈ S at hS
          change ends (parentOf w hd).1 (parentOf w hd).2 = w at hend
          change dist (ends (parentOf w hd).1 (!(parentOf w hd).2)) + 1 = dist w at hdist
          have hT : (parentOf w hd).1 ∈ T :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hd, rfl⟩
          have hr : root (ends (parentOf w hd).1 (!(parentOf w hd).2)) = root w := by
            refine hroot _ _ ?_
            cases hb : (parentOf w hd).2 <;> rw [hb] at hend
            · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, hS, hend.symm, rfl⟩)
            · exact Relation.EqvGen.rel _ _ ⟨_, hS, rfl, hend.symm⟩
          have hrec := ih _ (by omega) (ends (parentOf w hd).1 (!(parentOf w hd).2)) rfl
          rw [hr] at hrec
          refine Relation.EqvGen.trans _ _ _ hrec ?_
          cases hb : (parentOf w hd).2 <;> rw [hb] at hend
          · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, hT, hend.symm, rfl⟩)
          · exact Relation.EqvGen.rel _ _ ⟨_, hT, rfl, hend.symm⟩
    have h := tojoin _ u rfl
    rw [hroot u v huv] at h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) (tojoin _ v rfl)

namespace Frame

variable {k : ℕ} (F : Frame k) (H : Finset F.Arc)

/-- **A spanning forest that starts from the held arcs**, if no held point is a branch of a
crossing. -/
theorem exists_forestOff (hH : ∀ x ∈ F.held H, ∀ y, ¬ F.IsPair x y) :
    ∃ T : Finset F.Arc, ({ F with tree := T } : Frame k).IsForestOff H ∧
      ({ F with tree := T } : Frame k).IsSpanningOff H := by
  classical
  let node : CirclePoint k → Option (Quot F.SameNode) := fun x =>
    if x ∈ F.held H then none else some (Quot.mk F.SameNode x)
  have hnone : ∀ {x}, x ∈ F.held H → node x = none := fun h => if_pos h
  have hsome : ∀ {x}, x ∉ F.held H → node x = some (Quot.mk F.SameNode x) := fun h => if_neg h
  have hnode : ∀ x y, F.SameNode x y → node x = node y := fun x y h => by
    by_cases hx : x ∈ F.held H
    · rw [hnone hx, hnone (Frame.held_congr (h.resolve_right (hH x hx y)).symm hx)]
    · have hy : y ∉ F.held H := fun hy => hx
        (Frame.held_congr (h.resolve_right fun h' => hH y hy x h'.symm) hy)
      rw [hsome hx, hsome hy, Quot.sound h]
  obtain ⟨T, leaf, ht, hTS, hloop, hfresh, hspan⟩ :=
    exists_rootedForest_at (fun e v => node (F.endPoint e v)) {e | e ∉ H} none
  refine ⟨T, ?_, ?_⟩
  · let f : Fin T.card → ℕ := fun i => ht (T.equivFin.symm i)
    let σ := Tuple.sort f
    refine ⟨T.card, ⟨fun i => (T.equivFin.symm (σ i) : F.Arc), fun i j hij =>
      σ.injective (T.equivFin.symm.injective (Subtype.ext hij))⟩,
      fun i => leaf (T.equivFin.symm (σ i)), fun e => ⟨fun he => ?_, ?_⟩, fun a hsame => ?_,
      fun a b hba v hsame => ?_, fun a => ⟨hTS _ (T.equivFin.symm (σ a)).2, fun h => ?_⟩⟩
    · refine ⟨σ.symm (T.equivFin ⟨e, he⟩), ?_⟩
      show ((T.equivFin.symm (σ (σ.symm (T.equivFin ⟨e, he⟩))) : T) : F.Arc) = e
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · rintro ⟨a, rfl⟩
      exact (T.equivFin.symm (σ a)).2
    · exact (hloop _ (T.equivFin.symm (σ a)).2).2 (hnode _ _ hsame)
    · refine hfresh _ (T.equivFin.symm (σ a)).2 _ (T.equivFin.symm (σ b)).2 ?_ ?_ v
        (hnode _ _ hsame)
      · exact fun h => hba.ne' (σ.injective (T.equivFin.symm.injective (Subtype.ext h)))
      · exact Tuple.monotone_sort f hba.le
    · exact (hloop _ (T.equivFin.symm (σ a)).2).1 (hnone h)
  · let G : Frame k := { F with tree := T }
    have hback : ∀ u v, Relation.EqvGen (fun p q => ∃ a ∈ T, p = node (F.endPoint a false) ∧
        q = node (F.endPoint a true)) u v →
        ((∃ x, node x = u) ↔ ∃ y, node y = v) ∧
          ∀ x y, node x = u → node y = v → G.TreeJoinedOff H x y := by
      have same : ∀ x y, node x = node y → G.TreeJoinedOff H x y := fun x y h => by
        by_cases hx : x ∈ F.held H
        · by_cases hy : y ∈ F.held H
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hx, hy⟩))
          · rw [hnone hx, hsome hy] at h
            cases h
        · by_cases hy : y ∈ F.held H
          · rw [hsome hx, hnone hy] at h
            cases h
          · rw [hsome hx, hsome hy, Option.some_inj] at h
            exact (Quot.eqvGen_exact h).mono fun a b hab => Or.inl hab
      intro u v h
      induction h with
      | rel p q h =>
        obtain ⟨a, ha, rfl, rfl⟩ := h
        refine ⟨iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩, fun x y hx hy => ?_⟩
        refine Relation.EqvGen.trans _ _ _ (same _ _ hx) (Relation.EqvGen.trans _ _ _ ?_
          (same _ _ hy.symm))
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨a, ha, SamePoint.refl _, SamePoint.refl _⟩))
      | refl p => exact ⟨Iff.rfl, fun x y hx hy => same x y (hx.trans hy.symm)⟩
      | symm p q _ ih =>
        exact ⟨ih.1.symm, fun x y hx hy => Relation.EqvGen.symm _ _ (ih.2 y x hy hx)⟩
      | trans p q r _ _ ih ih' =>
        refine ⟨ih.1.trans ih'.1, fun x y hx hy => ?_⟩
        obtain ⟨z, hz⟩ := ih.1.1 ⟨x, hx⟩
        exact Relation.EqvGen.trans _ _ _ (ih.2 x z hx hz) (ih'.2 z y hz hy)
    intro e he
    exact (hback _ _ (hspan _ _ (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩))).2 _ _ rfl rfl

end Frame

end Diagram.Layout
