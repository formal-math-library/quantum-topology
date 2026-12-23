/-
A tree cut at one edge and glued at two legs.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutTrees
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.MarkedRotation
import Canon.Lemmas.Jacobi.Forest.Reading
import Canon.Lemmas.Jacobi.LegBound
import Canon.Lemmas.Jacobi.TreeAS
import Canon.Lemmas.Jacobi.TreeCount

/-!
# A tree cut at one edge and glued at two legs

In a tree let two legs `a`, `b` lie on the two sides of an edge.  The graph cut at that edge and
glued at `a`, `b`, with the legs `a`, `b` at the ends of the cut, is again a tree, and the words
of both trees have the same value where exchanges across the letters of `a` and `b` vanish.

## Main results

* `CutTree.not_hasCycle_of_card`: a connected graph with two more legs than vertices is a tree.
* `CutTree.not_linkedOff`: every edge of a tree is a bridge.
* `CutTree.exists_exchange`: the exchanged tree and its value.
-/

noncomputable section

namespace FiniteTypeFoundations.CutTree

open Jacobi Jacobi.Diagram ChordRoot

variable {V L : Type} [Fintype V] [Fintype L] {R : Type*} [CommRing R] {X : Type*}

/-- **A connected graph with two more legs than vertices is a tree.** -/
theorem not_hasCycle_of_card {D : Diagram V L} (hc : D.Connected)
    (h : Fintype.card V + 2 = Fintype.card L) : ¬ D.HasCycle := fun hD => by
  obtain ⟨x, hx⟩ := exists_linkedOff_of_hasCycle hD
  have := card_legs_le_of_connected _ (connected_cutAt hc hx)
  simp only [Fintype.card_sum, Fintype.card_bool] at this
  omega

/-- **Every edge of a tree is a bridge.** -/
theorem not_linkedOff {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (x : HalfEdge V L) : ¬ LinkedOff D x (vertexOf (D.pair x)) (vertexOf x) := fun hx => by
  have := card_legs_le_of_connected _ (connected_cutAt hc hx)
  have := card_add_two_eq_card hc hD
  simp only [Fintype.card_sum, Fintype.card_bool] at *
  omega

omit [Fintype V] [Fintype L] in
/-- A walk after its first half-edge avoids the edge of that half-edge. -/
theorem ne_of_transGen_step {D : Diagram V L} (hD : ¬ D.HasCycle) {x z : HalfEdge V L}
    (h : Relation.TransGen D.Step x z) : z ≠ x ∧ z ≠ D.pair x :=
  ⟨fun e => hD ⟨x, e ▸ h⟩, fun e =>
    hD (HasCycle.of_reflTransGen_of_pair_eq D h.to_reflTransGen (by rw [e, D.pair_pair]))⟩

omit [Fintype V] [Fintype L] in
/-- A half-edge reached by a step is at a trivalent vertex. -/
theorem exists_inl_of_transGen_step {D : Diagram V L} {x z : HalfEdge V L}
    (h : Relation.TransGen D.Step x z) : ∃ s, z = Sum.inl s := by
  obtain ⟨y, -, hy⟩ := Relation.TransGen.tail'_iff.mp h
  rcases z with s | l
  · exact ⟨s, rfl⟩
  · exact absurd (eq_inr_of_vertexOf_eq hy.1.symm).symm hy.2

omit [Fintype V] [Fintype L] in
/-- A leg met by a reading is linked to the far end of its first edge without that edge. -/
theorem linkedOff_of_mem_leaves {D : Diagram V L} (hD : ¬ D.HasCycle)
    {n : ℕ} {x : HalfEdge V L} {l : L} (h : l ∈ D.leaves n x) :
    LinkedOff D x (vertexOf (D.pair x)) (Sum.inr l) := by
  obtain ⟨z, hz, hzl⟩ := exists_walk_of_mem_leaves D h
  have key : ∀ y, Relation.ReflTransGen D.Step x y →
      LinkedOff D x (vertexOf (D.pair x)) (vertexOf (D.pair y)) := fun y hy => by
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y w hy hw ih =>
      obtain ⟨h₁, h₂⟩ := ne_of_transGen_step hD (Relation.TransGen.tail' hy hw)
      exact ih.tail ⟨w, h₁, h₂, hw.1, rfl⟩
  simpa [hzl, vertexOf] using key z hz

/-- A leg lies on one side of an edge. -/
theorem mem_leaves_or {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (x : HalfEdge V L) (l : L) :
    l ∈ D.leaves (Fintype.card (HalfEdge V L)) x ∨
      l ∈ D.leaves (Fintype.card (HalfEdge V L)) (D.pair x) :=
  Multiset.mem_add.mp ((edgeLeaves_eq_univ hc hD x).symm ▸ Finset.mem_univ l :
    l ∈ D.edgeLeaves x)

variable [DecidableEq X] {D D' : Diagram V L} {c : L → X}

/-- A reading in a graph which differs only behind one leg is the old one with that letter
replaced. -/
theorem word_eq_substLetter (hD : ¬ D.HasCycle) (hD' : ¬ D'.HasCycle) (hinj : Function.Injective c)
    {l : L} : ∀ (n : ℕ) (x : HalfEdge V L), D.Reads n x →
    (∀ z, Relation.ReflTransGen D.Step x z → D.pair z ≠ Sum.inr l → D'.pair z = D.pair z) →
    D'.word R c x =
      substLetter (c l) (D'.word R c (D.pair (Sum.inr l))) (D.word R c x) := by
  intro n
  induction n with
  | zero => exact fun x h => absurd h (D.not_reads_zero x)
  | succ n ih =>
    intro x hx H
    rcases hp : D.pair x with ⟨v, i⟩ | m
    · have hx' := H x Relation.ReflTransGen.refl (by simp [hp])
      rw [reads_succ_iff_of_inl _ hp] at hx
      rw [word_of_pair_eq_inl hD' c (hx'.trans hp), word_of_pair_eq_inl hD c hp, LieHom.map_lie,
        ih _ hx.1 fun z hz => H z (Relation.ReflTransGen.head (step_add_one hp) hz),
        ih _ hx.2 fun z hz => H z (Relation.ReflTransGen.head (step_add_two hp) hz)]
    · rw [word_of_pair_eq_inr D c hp]
      rcases eq_or_ne m l with rfl | hm
      · rw [substLetter_of_self, ← hp, D.pair_pair]
      · rw [substLetter_of_ne (hinj.ne hm), word_of_pair_eq_inr D' c
          ((H x Relation.ReflTransGen.refl (by simpa [hp] using hm)).trans hp)]

/-- The word read backwards from a leg, in a graph which differs only behind that leg and before
the reading. -/
theorem exists_marked_entry (hc : D.Connected) (hD : ¬ D.HasCycle) (hD' : ¬ D'.HasCycle)
    (hinj : Function.Injective c) {l : L} : ∀ (n : ℕ) (x : HalfEdge V L), D.Reads n x →
    l ∈ D.leaves n x →
    (∀ z, Relation.TransGen D.Step x z → D.pair z ≠ Sum.inr l → D'.pair z = D.pair z) →
    ∃ ρ, Marked (c l) ((D.leaves n x).map c).toFinset (D.lieWord R c n x) ρ ∧
      D'.word R c (D'.pair (D.pair (Sum.inr l))) =
        ρ (D'.word R c (Sum.elim Sum.inl (fun _ => D'.pair x) (D.pair x))) := by
  intro n
  induction n with
  | zero => exact fun x h => absurd h (D.not_reads_zero x)
  | succ n ih =>
    intro x hx hl H
    rcases hp : D.pair x with ⟨v, i⟩ | m
    · have hb := (bracketing_word (R := R) hc hD hinj (n + 1) x hx).1
      rw [reads_succ_iff_of_inl _ hp] at hx
      rw [leaves_succ_of_inl D n hp] at hl hb ⊢
      rw [lieWord_succ_of_inl D c n hp, add_comm, Multiset.map_add, Multiset.toFinset_add]
      have hne : ∀ {u}, u ∈ D.leaves n (Sum.inl (v, i + 1)) → u ∉ D.leaves n (Sum.inl (v, i + 2)) :=
        fun h => Multiset.disjoint_left.mp (Multiset.nodup_add.mp hb).2.2 h
      have hdis : Disjoint ((D.leaves n (Sum.inl (v, i + 2))).map c).toFinset
          ((D.leaves n (Sum.inl (v, i + 1))).map c).toFinset := by
        refine Finset.disjoint_left.mpr fun q hq hq' => ?_
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq)
        obtain ⟨a', ha', e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq')
        exact hne (hinj e ▸ ha') ha
      -- the two next half-edges
      have hside : ∀ j, D.Step x (Sum.inl (v, j)) → D.Reads n (Sum.inl (v, j)) →
          (l ∈ D.leaves n (Sum.inl (v, j)) → ∃ ρ, Marked (c l)
            ((D.leaves n (Sum.inl (v, j))).map c).toFinset (D.lieWord R c n (Sum.inl (v, j))) ρ ∧
            D'.word R c (D'.pair (D.pair (Sum.inr l))) =
              ρ (D'.word R c (D'.pair (Sum.inl (v, j))))) ∧
          (l ∉ D.leaves n (Sum.inl (v, j)) →
            D'.word R c (Sum.inl (v, j)) = D.lieWord R c n (Sum.inl (v, j))) := by
        refine fun j hj hr => ⟨fun hlj => ?_, fun hlj => ?_⟩
        · obtain ⟨ρ, hρ, e⟩ := ih _ hr hlj fun z hz => H z (Relation.TransGen.head hj hz)
          refine ⟨ρ, hρ, ?_⟩
          rcases hq : D.pair (Sum.inl (v, j)) with s | m
          · have h := (H _ (Relation.TransGen.single hj) (by simp [hq])).trans hq
            rw [hq, Sum.elim_inl] at e
            rwa [h]
          · rw [hq, Sum.elim_inr] at e
            exact e
        · rw [lieWord_eq_word hD c hr]
          exact word_congr c fun z hz => H z (Relation.TransGen.head' hj hz)
            fun e => hlj (mem_leaves_of_walk hr hz e)
      have hback : ∀ j, D'.pair (D'.pair (Sum.inl (v, j))) = Sum.inl (v, j) := fun j =>
        D'.pair_pair _
      simp only [Sum.elim_inl]
      rcases Multiset.mem_add.mp hl with hl | hl
      · obtain ⟨ρ, hρ, e⟩ := (hside _ (step_add_one hp) hx.1).1 hl
        refine ⟨_, Marked.right hdis (bracketing_word hc hD hinj n _ hx.2).2 hρ, ?_⟩
        rw [e, word_of_pair_eq_inl hD' c (hback _), slot_add_one_add_one, slot_add_one_add_two,
          (hside _ (step_add_two hp) hx.2).2 (hne hl), LinearMap.neg_apply, LinearMap.comp_apply,
          LieAlgebra.ad_apply, ← map_neg, lie_skew]
      · obtain ⟨ρ, hρ, e⟩ := (hside _ (step_add_two hp) hx.2).1 hl
        refine ⟨_, Marked.left hdis hρ (bracketing_word hc hD hinj n _ hx.1).2, ?_⟩
        rw [e, word_of_pair_eq_inl hD' c (hback _), slot_add_two_add_one, slot_add_two_add_two,
          (hside _ (step_add_one hp) hx.1).2 (fun h => hne h hl), LinearMap.comp_apply,
          LieAlgebra.ad_apply]
    · rw [leaves_succ_of_inr D n hp, Multiset.mem_singleton] at hl
      subst hl
      rw [leaves_succ_of_inr D n hp, lieWord_succ_of_inr D c n hp, Multiset.map_singleton,
        Multiset.toFinset_singleton]
      exact ⟨LinearMap.id, Marked.of, by rw [Sum.elim_inr, LinearMap.id_apply, ← hp, D.pair_pair]⟩

/-- **A tree cut at an edge and glued at two legs on its two sides** is a tree, with the legs at
the ends of the cut, and has the same value where exchanges across these legs vanish. -/
theorem exists_exchange [Fintype X] [DecidableEq V] [DecidableEq L] {𝔤 : Type*} [LieRing 𝔤]
    [LieAlgebra R 𝔤] {W : Type*} [AddCommGroup W] [Module R W] {t : X → X → 𝔤}
    (ht : IsInfinitesimalBraid t) (ψ : 𝔤 →ₗ[R] W) (e : L ≃ X) (hc : D.Connected)
    (hD : ¬ D.HasCycle) {p q sa sb : V × Fin 3} {a b : L}
    (hpq : D.pair (Sum.inl p) = Sum.inl q) (ha : D.pair (Sum.inr a) = Sum.inl sa)
    (hb : D.pair (Sum.inr b) = Sum.inl sb)
    (haq : LinkedOff D (Sum.inl p) (Sum.inl p.1) (Sum.inl sa.1))
    (hbp : ¬ LinkedOff D (Sum.inl p) (Sum.inl p.1) (Sum.inl sb.1))
    (hx : ∀ (S : Finset X) (U Y : FreeLieAlgebra R X), e a ∉ S → e b ∉ S → Bracketing S U →
      Bracketing (insert (e a) S)ᶜ Y →
      ψ ⁅fromRoot t (e a) U + fromRoot t (e b) U, fromRoot t (e a) Y⁆ = 0) :
    ∃ D' : Diagram V L, D'.Connected ∧ ¬ D'.HasCycle ∧
      D'.pair (Sum.inl q) = Sum.inr a ∧ D'.pair (Sum.inl p) = Sum.inr b ∧
      D'.pair (Sum.inl sa) = Sum.inl sb ∧
      (∀ z, z ≠ Sum.inl p → z ≠ Sum.inl q → z ≠ Sum.inl sa → z ≠ Sum.inl sb → z ≠ Sum.inr a →
        z ≠ Sum.inr b → D'.pair z = D.pair z) ∧
      ψ (fromRoot t (e b) (D.word R e (Sum.inr b))) =
        ψ (fromRoot t (e a) (D'.word R e (Sum.inr a))) := by
  set N := Fintype.card (HalfEdge V L)
  have hqp : D.pair (Sum.inl q) = Sum.inl p := by rw [← hpq, D.pair_pair]
  have hsa : D.pair (Sum.inl sa) = Sum.inr a := by rw [← ha, D.pair_pair]
  have hsb : D.pair (Sum.inl sb) = Sum.inr b := by rw [← hb, D.pair_pair]
  -- the legs lie on their sides
  have hleg : ∀ (l : L) (s : V × Fin 3), D.pair (Sum.inr l) = Sum.inl s →
      LinkedOff D (Sum.inl p) (Sum.inr l) (Sum.inl s.1) := fun l s h =>
    Relation.ReflTransGen.single ⟨Sum.inr l, Sum.inr_ne_inl, by rw [hpq]; exact Sum.inr_ne_inl,
      rfl, by rw [h]; rfl⟩
  have haS : a ∈ D.leaves N (Sum.inl q) := by
    rcases mem_leaves_or hc hD (Sum.inl p) a with h | h
    · have h' := linkedOff_of_mem_leaves hD h
      rw [hpq] at h'
      exact absurd ((haq.trans (hleg a sa ha).symm).trans h'.symm)
        fun h => not_linkedOff hc hD (Sum.inl p) (by rw [hpq]; exact LinkedOff.symm h)
    · rwa [hpq] at h
  have hbT : b ∈ D.leaves N (Sum.inl p) := by
    rcases mem_leaves_or hc hD (Sum.inl p) b with h | h
    · exact h
    · have h' := linkedOff_of_mem_leaves hD h
      rw [D.pair_pair] at h'
      exact absurd ((linkedOff_pair h').trans (hleg b sb hb)) hbp
  have hnd : (D.leaves N (Sum.inl p) + D.leaves N (Sum.inl q)).Nodup := by
    have h : (Finset.univ : Finset L).val.Nodup := Finset.univ.nodup
    rwa [← edgeLeaves_eq_univ hc hD (Sum.inl p), edgeLeaves, hpq] at h
  have hdisj : ∀ {u}, u ∈ D.leaves N (Sum.inl p) → u ∉ D.leaves N (Sum.inl q) := fun h =>
    Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd).2.2 h
  have hab : a ≠ b := fun h => hdisj hbT (h ▸ haS)
  have h₁ : p ≠ q := fun h => D.pair_ne (Sum.inl p) (by rw [hpq, h])
  have h₂ : sa ≠ sb := fun h => hab (Sum.inr_injective (hsa.symm.trans (h ▸ hsb)))
  have h₃ : ∀ {s : V × Fin 3} {l : L}, D.pair (Sum.inl s) = Sum.inr l → s ≠ p ∧ s ≠ q :=
    fun {s l} h => ⟨by rintro rfl; rw [hpq] at h; exact Sum.inl_ne_inr h,
      by rintro rfl; rw [hqp] at h; exact Sum.inl_ne_inr h⟩
  obtain ⟨hap, haq'⟩ := h₃ hsa
  obtain ⟨hbp', hbq⟩ := h₃ hsb
  -- the exchanged graph
  let D₁ := D.conj (Equiv.swap (Sum.inl p) (Sum.inr a))
  let D' := D₁.conj (Equiv.swap (Sum.inl sa) (Sum.inr b))
  have hq' : D'.pair (Sum.inl q) = Sum.inr a := by
    simp [D', D₁, Equiv.swap_apply_def, hqp, h₁.symm, haq'.symm, hab]
  have hp' : D'.pair (Sum.inl p) = Sum.inr b := by
    simp [D', D₁, Equiv.swap_apply_def, ha, hap, hap.symm]
  have hs' : D'.pair (Sum.inl sa) = Sum.inl sb := by
    simp [D', D₁, Equiv.swap_apply_def, hb, hab.symm, hbp', h₂.symm]
  have hsame : ∀ z, z ≠ Sum.inl p → z ≠ Sum.inl q → z ≠ Sum.inl sa → z ≠ Sum.inl sb →
      z ≠ Sum.inr a → z ≠ Sum.inr b → D'.pair z = D.pair z := fun z z₁ z₂ z₃ z₄ z₅ z₆ => by
    have hne : ∀ {w w'}, D.pair w = w' → z ≠ w' → D.pair z ≠ w := fun {w w'} h hz e =>
      hz ((D.pair_pair z).symm.trans ((congrArg D.pair e).trans h))
    simp only [D', D₁, conj_swap_pair_apply]
    rw [Equiv.swap_apply_of_ne_of_ne z₃ z₆, Equiv.swap_apply_of_ne_of_ne z₁ z₅,
      Equiv.swap_apply_of_ne_of_ne (hne hpq z₂) (hne ha z₃),
      Equiv.swap_apply_of_ne_of_ne (hne hsa z₅) (hne hb z₄)]
  -- connected
  let f : V ⊕ L → V ⊕ L :=
    Sum.elim Sum.inl fun l => if l = a then Sum.inl sa.1 else
      if l = b then Sum.inl sb.1 else Sum.inr l
  have hoff : ∀ u w, LinkedOff D (Sum.inl p) u w → D'.Linked (f u) (f w) := fun u w h => by
    induction h with
    | refl => exact Linked.refl _ _
    | tail _ h ih =>
      obtain ⟨z, z₁, z₂, rfl, rfl⟩ := h
      refine ih.trans ?_
      rw [hpq] at z₂
      by_cases z₅ : z = Sum.inr a
      · subst z₅; exact Linked.of_eq (by simp [f, vertexOf, ha])
      by_cases z₆ : z = Sum.inr b
      · subst z₆; exact Linked.of_eq (by simp [f, vertexOf, hb, hab.symm])
      by_cases z₃ : z = Sum.inl sa
      · subst z₃; exact Linked.of_eq (by simp [f, vertexOf, hsa])
      by_cases z₄ : z = Sum.inl sb
      · subst z₄; exact Linked.of_eq (by simp [f, vertexOf, hsb, hab.symm])
      have hfix : ∀ y : HalfEdge V L, y ≠ Sum.inr a → y ≠ Sum.inr b →
          f (vertexOf y) = vertexOf y := by
        rintro (⟨v, i⟩ | l) y₁ y₂
        · rfl
        · have l₁ : l ≠ a := fun e => y₁ (congrArg Sum.inr e)
          have l₂ : l ≠ b := fun e => y₂ (congrArg Sum.inr e)
          simp [f, vertexOf, l₁, l₂]
      rw [hfix z z₅ z₆, hfix _ (fun h => z₃ (by rw [← ha, ← h, D.pair_pair]))
        (fun h => z₄ (by rw [← hb, ← h, D.pair_pair]))]
      rw [← hsame z z₁ z₂ z₃ z₄ z₅ z₆]
      exact D'.linked_pair z
  have hbq' : LinkedOff D (Sum.inl p) (Sum.inl q.1) (Sum.inl sb.1) := by
    have h := linkedOff_of_mem_leaves hD hbT
    rw [hpq] at h
    exact h.trans (hleg b sb hb)
  have hpq' : D'.Linked (Sum.inl p.1) (Sum.inl q.1) := by
    have e := D'.linked_pair (Sum.inl sa)
    rw [hs'] at e
    exact ((hoff _ _ haq).trans e).trans (hoff _ _ hbq').symm
  have hall : ∀ u w, D.Linked u w → D'.Linked (f u) (f w) := fun u w h => by
    induction h with
    | refl => exact Linked.refl _ _
    | tail _ h ih =>
      obtain ⟨z, rfl, rfl⟩ := h
      refine ih.trans ?_
      by_cases z₁ : z = Sum.inl p
      · subst z₁; rw [hpq]; exact hpq'
      by_cases z₂ : z = Sum.inl q
      · subst z₂; rw [hqp]; exact hpq'.symm
      exact hoff _ _ (Relation.ReflTransGen.single ⟨z, z₁, by rwa [hpq], rfl, rfl⟩)
  have hroot : ∀ u, D'.Linked u (Sum.inl p.1) := fun u => by
    have h := hall u (Sum.inl p.1) (hc.2 _ _)
    rcases u with v | l
    · exact h
    · by_cases l₁ : l = a
      · subst l₁
        have e := D'.linked_pair (Sum.inl q)
        rw [hq'] at e
        exact e.symm.trans hpq'.symm
      by_cases l₂ : l = b
      · subst l₂
        have e := D'.linked_pair (Sum.inl p)
        rw [hp'] at e
        exact e.symm
      simpa [f, l₁, l₂] using h
  have hc' : D'.Connected := ⟨hc.1, fun u w => (hroot u).trans (hroot w).symm⟩
  have hD' : ¬ D'.HasCycle := not_hasCycle_of_card hc' (card_add_two_eq_card hc hD)
  refine ⟨D', hc', hD', hq', hp', hs', hsame, ?_⟩
  -- the readings of the two sides
  have hside : ∀ (x y : V × Fin 3) (l l' : L) (s s' : V × Fin 3),
      D.pair (Sum.inl x) = Sum.inl y → D.pair (Sum.inr l) = Sum.inl s →
      D.pair (Sum.inr l') = Sum.inl s' → l' ∉ D.leaves N (Sum.inl x) →
      (∀ z, z ≠ Sum.inl x → z ≠ Sum.inl y → z ≠ Sum.inl s → z ≠ Sum.inl s' →
        z ≠ Sum.inr l → z ≠ Sum.inr l' → D'.pair z = D.pair z) →
      ∀ z, Relation.TransGen D.Step (Sum.inl x) z → D.pair z ≠ Sum.inr l →
        D'.pair z = D.pair z := by
    intro x y l l' s s' hxy hl hl' hnot H z hz hzl
    obtain ⟨z₁, z₂⟩ := ne_of_transGen_step hD hz
    obtain ⟨r, rfl⟩ := exists_inl_of_transGen_step hz
    refine H _ z₁ (hxy ▸ z₂) (fun h => hzl (by rw [h, ← hl, D.pair_pair])) (fun h => ?_)
      Sum.inl_ne_inr Sum.inl_ne_inr
    exact hnot (mem_leaves_of_walk (reads_card hD _) hz.to_reflTransGen
      (by rw [h, ← hl', D.pair_pair]))
  have hQ := hside p q b a sb sa hpq hb ha (fun h => hdisj h haS)
    fun z z₁ z₂ z₄ z₃ z₆ z₅ => hsame z z₁ z₂ z₃ z₄ z₅ z₆
  have hP := hside q p a b sa sb hqp ha hb (hdisj hbT) fun z z₂ z₁ => hsame z z₁ z₂
  obtain ⟨ρK, hK, eK⟩ := exists_marked (R := R) hc hD e.injective N (Sum.inl p)
    (reads_card hD _) b hbT
  obtain ⟨ρJ, hJ, eJ⟩ := exists_marked_entry (R := R) hc hD hD' e.injective N (Sum.inl q)
    (reads_card hD _) haS hP
  rw [ha, hs', hqp, Sum.elim_inl, word_of_pair_eq_inr D' _ hp'] at eJ
  have hsets : ∀ {A B : Multiset L}, (A + B).Nodup →
      Disjoint (B.map e).toFinset (A.map e).toFinset := fun {A B} h => by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
    obtain ⟨u', hu', he⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx')
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp h).2.2 (e.injective he ▸ hu') hu
  have huniv : ((D.leaves N (Sum.inl q)).map e).toFinset ∪
      ((D.leaves N (Sum.inl p)).map e).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    obtain ⟨u, rfl⟩ := e.surjective x
    rcases mem_leaves_or hc hD (Sum.inl p) u with h | h
    · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem e h))
    · rw [hpq] at h
      exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem e h))
  rw [eK, hpq]
  refine (hK.apply_rotate ht ψ hx hJ (hsets hnd) huniv).trans ?_
  rw [← eJ]
  refine congrArg (fun w => ψ (fromRoot t (e a) w)) ?_
  obtain ⟨v, i⟩ := q
  have hrec : ∀ j, D.Step (Sum.inl p) (Sum.inl (v, j)) → D'.word R e (Sum.inl (v, j)) =
      substLetter (e b) (D'.word R e (Sum.inl sb)) (D.word R e (Sum.inl (v, j))) := fun j hj => by
    rw [word_eq_substLetter hD hD' e.injective N _ (reads_card hD _) fun z hz =>
      hQ z (Relation.TransGen.head' hj hz), hb]
  have hqa : D'.pair (Sum.inr a) = Sum.inl (v, i) := by rw [← hq', D'.pair_pair]
  rw [word_of_pair_eq_inl hD' _ hqa, lieWord_eq_word hD _ (reads_card hD _),
    word_of_pair_eq_inl hD _ hpq, LieHom.map_lie, hrec _ (step_add_two hpq),
    hrec _ (step_add_one hpq)]

end FiniteTypeFoundations.CutTree

end
