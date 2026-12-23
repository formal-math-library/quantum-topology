/-
Forests recognised by counting the classes of two equivalence relations.
-/
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Forests from two equivalence relations

Two equivalence relations `r`, `s` on a finite type make a bipartite multigraph: the vertices are
the classes of either, the edges the classes of `r ⊓ s`, the components the classes of `r ⊔ s`.
There are never fewer edges than vertices less components, and with equality it is a forest.

## Main results

* `Setoid.card_quotient_add_le_inf_add_sup`: the inequality.
* `Setoid.isAcyclic_fromRel_of_card`: with equality every graph of such classes is a forest.
* `Setoid.rel_of_card_of_rel`: in a forest two classes of one relation have at most one common
  neighbour.
-/

namespace Setoid

variable {α : Type*} [Finite α] {r s : Setoid α}

omit [Finite α] in
/-- The map to the classes of a coarser relation is onto. -/
theorem surjective_map_of_le (h : r ≤ s) :
    Function.Surjective (Quotient.map id (fun _ _ e => h e) : Quotient r → Quotient s) :=
  fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk r a, rfl⟩

/-- A coarser relation has no more classes. -/
theorem card_quotient_le_of_le (h : r ≤ s) : Nat.card (Quotient s) ≤ Nat.card (Quotient r) := by
  refine Nat.card_le_card_of_surjective (Quotient.map' id fun _ _ hxy => h hxy) ?_
  intro q
  induction q using Quotient.inductionOn' with
  | h x => exact ⟨Quotient.mk'' x, rfl⟩

/-- A coarser relation with no fewer classes is the same. -/
theorem eq_of_le_of_card_le (h : r ≤ s) (hcard : Nat.card (Quotient r) ≤ Nat.card (Quotient s)) :
    r = s := by
  refine le_antisymm h fun a b hab => Quotient.exact (s := r) ?_
  exact ((Nat.bijective_iff_surjective_and_card _).2
    ⟨surjective_map_of_le h, le_antisymm hcard (card_quotient_le_of_le h)⟩).1 (Quotient.sound hab)

/-- Refining `s` to `u` adds at least as many classes to it as to `r ⊔ s`. -/
theorem card_quotient_sup_add_le {u : Setoid α} (h : u ≤ s) :
    Nat.card (Quotient (r ⊔ u)) + Nat.card (Quotient s) ≤
      Nat.card (Quotient u) + Nat.card (Quotient (r ⊔ s)) := by
  induction hn : Nat.card (Quotient u) using Nat.strong_induction_on generalizing u with
  | _ n ih =>
  subst hn
  by_cases hs : s ≤ u
  · rw [le_antisymm h hs]; omega
  obtain ⟨x, y, hxy, hnot⟩ : ∃ x y, s x y ∧ ¬u x y := by
    simpa [Setoid.le_def] using hs
  let m : Setoid α := ⟨_, merge_equivalence u x y⟩
  have hum : u ≤ m := fun _ _ h => Or.inl h
  have hm := card_quotient_eq_add_one_of_merge u m x y hum
    (Or.inr (Or.inl ⟨u.refl x, u.refl y⟩)) hnot fun _ _ h => h
  have hms : m ≤ s := by
    rintro a b (hab | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact h hab
    · exact s.trans (h ha) (s.trans hxy (s.symm (h hb)))
    · exact s.trans (h ha) (s.trans (s.symm hxy) (s.symm (h hb)))
  have hstep : Nat.card (Quotient (r ⊔ u)) ≤ Nat.card (Quotient (r ⊔ m)) + 1 := by
    by_cases hr : (r ⊔ u) x y
    · rw [show r ⊔ m = r ⊔ u from le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left hum _)]
      · omega
      · rintro a b (hab | ⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact (le_sup_right : u ≤ _) hab
        · exact Setoid.trans' _ ((le_sup_right : u ≤ _) ha)
            (Setoid.trans' _ hr (Setoid.symm' _ ((le_sup_right : u ≤ _) hb)))
        · exact Setoid.trans' _ ((le_sup_right : u ≤ _) ha)
            (Setoid.trans' _ (Setoid.symm' _ hr) (Setoid.symm' _ ((le_sup_right : u ≤ _) hb)))
    · refine (card_quotient_eq_add_one_of_merge _ (r ⊔ m) x y (sup_le_sup_left hum _)
        ((le_sup_right : m ≤ _) (Or.inr (Or.inl ⟨u.refl x, u.refl y⟩))) hr ?_).le
      have hle : r ⊔ m ≤ ⟨_, merge_equivalence (r ⊔ u) x y⟩ :=
        sup_le (fun _ _ hab => Or.inl ((le_sup_left : r ≤ r ⊔ u) hab)) fun a b hab =>
          hab.imp (fun e => (le_sup_right : u ≤ r ⊔ u) e) (Or.imp
            (And.imp (fun e => (le_sup_right : u ≤ r ⊔ u) e) fun e => (le_sup_right : u ≤ r ⊔ u) e)
            (And.imp (fun e => (le_sup_right : u ≤ r ⊔ u) e) fun e => (le_sup_right : u ≤ r ⊔ u) e))
      exact fun a b hab => hle hab
  have := ih _ (by omega) hms rfl
  omega

/-- Vertices are at most edges and components together. -/
theorem card_quotient_add_le_inf_add_sup (r s : Setoid α) :
    Nat.card (Quotient r) + Nat.card (Quotient s) ≤
      Nat.card (Quotient (r ⊓ s)) + Nat.card (Quotient (r ⊔ s)) := by
  simpa using card_quotient_sup_add_le (r := r) (inf_le_right : r ⊓ s ≤ s)

/-- **With as many vertices as edges and components the graph of the classes is a forest.**  The
classes may be named by two maps on a set `T` of points. -/
theorem isAcyclic_fromRel_of_card
    (h : Nat.card (Quotient r) + Nat.card (Quotient s) =
      Nat.card (Quotient (r ⊓ s)) + Nat.card (Quotient (r ⊔ s)))
    {A B : Type*} (f : α → A) (g : α → B) {T : Set α}
    (hf : ∀ a ∈ T, ∀ b ∈ T, f a = f b ↔ r a b) (hg : ∀ a ∈ T, ∀ b ∈ T, g a = g b ↔ s a b) :
    (SimpleGraph.fromRel fun u v : A ⊕ B =>
      ∃ a, a ∈ T ∧ u = Sum.inl (f a) ∧ v = Sum.inr (g a)).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  suffices key : ∀ x ∈ T, ¬((SimpleGraph.fromRel fun u v : A ⊕ B =>
      ∃ a, a ∈ T ∧ u = Sum.inl (f a) ∧ v = Sum.inr (g a)).deleteEdges
        {s(Sum.inl (f x), Sum.inr (g x))}).Reachable (Sum.inl (f x)) (Sum.inr (g x)) by
    intro v w hvw
    rw [SimpleGraph.fromRel_adj] at hvw
    obtain ⟨-, ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩⟩ := hvw
    · exact key a ha
    · rw [Sym2.eq_swap]; exact key a ha
  intro x hx hreach
  -- `s` with the edge of `x` cut off its class
  let s₂ : Setoid α := s ⊓ Setoid.ker fun a => (r ⊓ s) x a
  have hne : ∀ {a b : α}, r a b → s a b → (r ⊓ s) x a = (r ⊓ s) x b := fun h₁ h₂ =>
    propext ⟨fun h' => Setoid.trans' _ h' ⟨h₁, h₂⟩,
      fun h' => Setoid.trans' _ h' ⟨r.symm h₁, s.symm h₂⟩⟩
  -- along the other edges one stays with `x`
  have hwalk : ∀ v, ((SimpleGraph.fromRel fun u v : A ⊕ B =>
      ∃ a, a ∈ T ∧ u = Sum.inl (f a) ∧ v = Sum.inr (g a)).deleteEdges
        {s(Sum.inl (f x), Sum.inr (g x))}).Reachable (Sum.inl (f x)) v →
      ∃ a ∈ T, (r ⊔ s₂) x a ∧ (v = Sum.inl (f a) ∨ ¬(r ⊓ s) x a ∧ v = Sum.inr (g a)) := by
    intro v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact ⟨x, hx, Setoid.refl' _ x, Or.inl rfl⟩
    | @tail v w _ hadj ih =>
      obtain ⟨a, ha, hxa, hv⟩ := ih
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromRel_adj, Set.mem_singleton_iff] at hadj
      obtain ⟨⟨-, hb⟩, hedge⟩ := hadj
      rcases hb with ⟨b, hb, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩
      · have hab : f a = f b := by
          rcases hv with e | ⟨-, e⟩
          · exact (Sum.inl_injective e).symm
          · exact absurd e Sum.inl_ne_inr
        refine ⟨b, hb, Setoid.trans' _ hxa ((le_sup_left : r ≤ _) ((hf a ha b hb).1 hab)),
          Or.inr ⟨fun hxb => hedge ?_, rfl⟩⟩
        rw [(hf x hx b hb).2 hxb.1, (hg x hx b hb).2 hxb.2]
      · have hxb : ¬(r ⊓ s) x b := fun hxb => hedge (by
          rw [(hf x hx b hb).2 hxb.1, (hg x hx b hb).2 hxb.2]; exact Sym2.eq_swap)
        obtain ⟨hna, e⟩ : ¬(r ⊓ s) x a ∧ Sum.inr (g b) = (Sum.inr (g a) : A ⊕ B) :=
          hv.resolve_left Sum.inr_ne_inl
        refine ⟨b, hb, Setoid.trans' _ hxa ((le_sup_right : s₂ ≤ _) ⟨?_, ?_⟩), Or.inl rfl⟩
        · exact (hg a ha b hb).1 (Sum.inr_injective e).symm
        · exact propext (iff_of_false hna hxb)
  obtain ⟨a, ha, hxa, hv⟩ := hwalk _ hreach
  obtain ⟨hna, e⟩ := hv.resolve_left Sum.inr_ne_inl
  have hsxa : s x a := (hg x hx a ha).1 (Sum.inr_injective e)
  have hnot : ¬s₂ x a := fun h' => hna (Eq.mp h'.2 (Setoid.refl' _ x))
  have hmerge : ∀ u v, s u v → s₂ u v ∨ (s₂ u x ∧ s₂ v a) ∨ (s₂ u a ∧ s₂ v x) := by
    intro u v huv
    have hin : ∀ {w}, (r ⊓ s) x w → s₂ w x := fun hw =>
      ⟨s.symm hw.2, propext (iff_of_true hw (Setoid.refl' _ x))⟩
    have hout : ∀ {w}, ¬(r ⊓ s) x w → s x w → s₂ w a := fun hw hs =>
      ⟨s.trans (s.symm hs) hsxa, propext (iff_of_false hw hna)⟩
    by_cases hu : (r ⊓ s) x u <;> by_cases hv : (r ⊓ s) x v
    · exact Or.inl ⟨huv, propext (iff_of_true hu hv)⟩
    · exact Or.inr (Or.inl ⟨hin hu, hout hv (s.trans hu.2 huv)⟩)
    · exact Or.inr (Or.inr ⟨hout hu (s.trans hv.2 (s.symm huv)), hin hv⟩)
    · exact Or.inl ⟨huv, propext (iff_of_false hu hv)⟩
  have hk := card_quotient_eq_add_one_of_merge s₂ s x a inf_le_left hsxa hnot hmerge
  have hsup : r ⊔ s₂ = r ⊔ s := by
    refine le_antisymm (sup_le_sup_left inf_le_left _) (sup_le le_sup_left fun u v huv => ?_)
    have hle : s₂ ≤ r ⊔ s₂ := le_sup_right
    rcases hmerge u v huv with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hle h'
    · exact Setoid.trans' _ (hle h₁) (Setoid.trans' _ hxa (Setoid.symm' _ (hle h₂)))
    · exact Setoid.trans' _ (hle h₁) (Setoid.trans' _ (Setoid.symm' _ hxa)
        (Setoid.symm' _ (hle h₂)))
  have hinf : r ⊓ s₂ = r ⊓ s :=
    le_antisymm (inf_le_inf_left _ inf_le_left) fun u v h' => ⟨h'.1, h'.2, hne h'.1 h'.2⟩
  have := card_quotient_add_le_inf_add_sup r s₂
  rw [hsup, hinf] at this
  omega

/-- In a forest two classes of `r` have at most one common neighbour among the classes of `s`. -/
theorem rel_of_card_of_rel
    (h : Nat.card (Quotient r) + Nat.card (Quotient s) =
      Nat.card (Quotient (r ⊓ s)) + Nat.card (Quotient (r ⊔ s)))
    {x y x' y' : α} (hx : r x x') (hy : r y y') (hxy : s x y) (hxy' : s x' y') (hne : ¬r x y) :
    s x x' := by
  have hG := isAcyclic_fromRel_of_card h (Quotient.mk r) (Quotient.mk s) (T := Set.univ)
    (fun _ _ _ _ => Quotient.eq) fun _ _ _ _ => Quotient.eq
  set G := SimpleGraph.fromRel fun u v : Quotient r ⊕ Quotient s =>
    ∃ a, a ∈ Set.univ ∧ u = Sum.inl (Quotient.mk r a) ∧ v = Sum.inr (Quotient.mk s a)
  have hadj : ∀ {a b c : α}, r a b → s b c →
      G.Adj (Sum.inl (Quotient.mk r a)) (Sum.inr (Quotient.mk s c)) := fun {a b c} hab hbc =>
    (SimpleGraph.fromRel_adj _ _ _).2
      ⟨Sum.inl_ne_inr, Or.inl ⟨b, trivial, congrArg Sum.inl (Quotient.sound hab),
        congrArg Sum.inr (Quotient.sound hbc).symm⟩⟩
  have hd : (Sum.inl (Quotient.mk r x) : Quotient r ⊕ Quotient s) ≠ Sum.inl (Quotient.mk r y) :=
    fun e => hne (Quotient.exact (Sum.inl_injective e))
  let p : G.Path (Sum.inl (Quotient.mk r x)) (Sum.inl (Quotient.mk r y)) :=
    ⟨.cons (hadj (Setoid.refl' r x) (Setoid.refl' s x))
      (.cons (hadj (Setoid.refl' r y) (Setoid.symm' s hxy)).symm .nil), by simp [hd]⟩
  let q : G.Path (Sum.inl (Quotient.mk r x)) (Sum.inl (Quotient.mk r y)) :=
    ⟨.cons (hadj hx (Setoid.refl' s x'))
      (.cons (hadj hy (Setoid.symm' s hxy')).symm .nil), by simp [hd]⟩
  have := congrArg (fun w => w.1.support) ((hG.subsingleton_path _ _).elim p q)
  simp [p, q] at this
  exact Quotient.exact this

end Setoid
