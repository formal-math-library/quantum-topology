/-
A spanning forest that avoids given arcs of a frame.
-/
import Canon.Lemmas.Diagram.Layout.Frame
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Spanning forests of frames

In a finite graph every connected part has a tree that spans it: take, at every node other than a
chosen root, an arc towards a node one step nearer the root.  Listed by the distance from the
root, each arc has its far end at a node that no earlier arc has touched.

## Main results

* `Diagram.Layout.exists_rootedForest`: the arcs towards the roots, with the heights of their
  leaves.
* `Diagram.Layout.Frame.exists_forest_avoiding`: a frame has a spanning forest without the arcs
  of a set whose ends are joined outside the set.
-/

noncomputable section

namespace Diagram.Layout

/-- The arcs of `S` have among them a forest with the same connected parts, in which each arc has
an end, its leaf, that is neither its other end nor an end of another arc of no greater height. -/
theorem exists_rootedForest {ι A : Type*} [Fintype A] (ends : A → Bool → ι) (S : Set A) :
    ∃ (T : Finset A) (leaf : A → Bool) (ht : A → ℕ),
      (∀ a ∈ T, a ∈ S) ∧
      (∀ a ∈ T, ends a (leaf a) ≠ ends a (!leaf a)) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ht b ≤ ht a → ∀ v, ends a (leaf a) ≠ ends b v) ∧
      ∀ u v, Relation.EqvGen (fun p q => ∃ a ∈ S, p = ends a false ∧ q = ends a true) u v →
        Relation.EqvGen (fun p q => ∃ a ∈ T, p = ends a false ∧ q = ends a true) u v := by
  classical
  let Adj : ι → ι → Prop := fun p q => ∃ a ∈ S, p = ends a false ∧ q = ends a true
  let s : Setoid ι := Relation.EqvGen.setoid Adj
  let root : ι → ι := fun v => (Quotient.mk s v).out
  let step : ι → ι → Prop := fun p q => Adj p q ∨ Adj q p
  let near : ℕ → ι → Prop := fun n => Nat.rec (fun v => v = root v)
    (fun _ before v => ∃ u, before u ∧ step u v) n
  have hroot : ∀ u v, Relation.EqvGen Adj u v → root u = root v := fun u v h =>
    congrArg Quotient.out (Quotient.sound (s := s) h)
  have hrootroot : ∀ v, root v = root (root v) := fun v =>
    hroot _ _ (Relation.EqvGen.symm _ _ (Quotient.mk_out (s := s) v))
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
    (hclosed (root v) v (Quotient.mk_out (s := s) v)).1 ⟨0, hrootroot v⟩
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
  · intro a ha heq
    have := (hleaf a ha).2.1
    rw [← heq] at this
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

variable {k : ℕ} (F : Frame k)

/-- A frame has a spanning forest that avoids a set of arcs, if the ends of every arc of the set
are joined through the other arcs. -/
theorem exists_forest_avoiding (X : Set F.Arc)
    (hX : ∀ e ∈ X, Relation.EqvGen (fun x y => F.SameNode x y ∨ ∃ a, a ∉ X ∧
      SamePoint x (F.endPoint a false) ∧ SamePoint y (F.endPoint a true))
      (F.endPoint e false) (F.endPoint e true)) :
    ∃ T : Finset F.Arc, (∀ e ∈ T, e ∉ X) ∧ ({ F with tree := T } : Frame k).IsForest ∧
      ({ F with tree := T } : Frame k).IsSpanning := by
  classical
  let node : CirclePoint k → Quot F.SameNode := Quot.mk F.SameNode
  obtain ⟨T, leaf, ht, hTS, hloop, hfresh, hspan⟩ :=
    exists_rootedForest (fun e v => node (F.endPoint e v)) Xᶜ
  have hnode : ∀ x y, F.SameNode x y → node x = node y := fun x y h => Quot.sound h
  refine ⟨T, hTS, ?_, ?_⟩
  · let f : Fin T.card → ℕ := fun i => ht (T.equivFin.symm i)
    let σ := Tuple.sort f
    refine ⟨T.card, ⟨fun i => (T.equivFin.symm (σ i) : F.Arc), fun i j hij =>
      σ.injective (T.equivFin.symm.injective (Subtype.ext hij))⟩,
      fun i => leaf (T.equivFin.symm (σ i)), fun e => ⟨fun he => ?_, ?_⟩, fun a hsame => ?_,
      fun a b hba v hsame => ?_⟩
    · refine ⟨σ.symm (T.equivFin ⟨e, he⟩), ?_⟩
      show ((T.equivFin.symm (σ (σ.symm (T.equivFin ⟨e, he⟩))) : T) : F.Arc) = e
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · rintro ⟨a, rfl⟩
      exact (T.equivFin.symm (σ a)).2
    · exact hloop _ (T.equivFin.symm (σ a)).2 (hnode _ _ hsame)
    · refine hfresh _ (T.equivFin.symm (σ a)).2 _ (T.equivFin.symm (σ b)).2 ?_ ?_ v
        (hnode _ _ hsame)
      · exact fun h => hba.ne' (σ.injective (T.equivFin.symm.injective (Subtype.ext h)))
      · exact Tuple.monotone_sort f hba.le
  · let G : Frame k := { F with tree := T }
    have hback : ∀ u v, Relation.EqvGen (fun p q => ∃ a ∈ T, p = node (F.endPoint a false) ∧
        q = node (F.endPoint a true)) u v →
        ∀ x y, node x = u → node y = v → G.TreeJoined x y := by
      have same : ∀ x y, node x = node y → G.TreeJoined x y := fun x y h =>
        (Quot.eqvGen_exact h).mono fun a b hab => Or.inl hab
      intro u v h
      induction h with
      | rel p q h =>
        obtain ⟨a, ha, rfl, rfl⟩ := h
        intro x y hx hy
        refine Relation.EqvGen.trans _ _ _ (same _ _ hx) (Relation.EqvGen.trans _ _ _ ?_
          (same _ _ hy.symm))
        exact Relation.EqvGen.rel _ _ (Or.inr ⟨a, ha, SamePoint.refl _, SamePoint.refl _⟩)
      | refl p => exact fun x y hx hy => same x y (hx.trans hy.symm)
      | symm p q _ ih => exact fun x y hx hy => Relation.EqvGen.symm _ _ (ih y x hy hx)
      | trans p q r _ _ ih ih' =>
        intro x y hx hy
        obtain ⟨z, hz⟩ := Quot.exists_rep q
        exact Relation.EqvGen.trans _ _ _ (ih x z hx hz) (ih' z y hz hy)
    intro e
    refine hback _ _ (hspan _ _ ?_) _ _ rfl rfl
    by_cases he : e ∈ X
    · have hquot : ∀ x y, Relation.EqvGen (fun x y => F.SameNode x y ∨ ∃ a, a ∉ X ∧
          SamePoint x (F.endPoint a false) ∧ SamePoint y (F.endPoint a true)) x y →
          Relation.EqvGen (fun p q => ∃ a ∈ Xᶜ, p = node (F.endPoint a false) ∧
            q = node (F.endPoint a true)) (node x) (node y) := by
        intro x y h
        induction h with
        | rel p q h =>
          rcases h with h | ⟨a, ha, h1, h2⟩
          · rw [hnode p q h]
            exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _
              ⟨a, ha, hnode _ _ (Or.inl h1), hnode _ _ (Or.inl h2)⟩
        | refl p => exact Relation.EqvGen.refl _
        | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans p q r _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
      exact hquot _ _ (hX e he)
    · exact Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩

end Frame

end Diagram.Layout
