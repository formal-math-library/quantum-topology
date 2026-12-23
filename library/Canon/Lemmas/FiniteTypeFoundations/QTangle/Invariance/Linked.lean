import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.SameValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stack

/-!
# How the components of two diagrams link up in a stack

An arc of the upper diagram that ends at the middle line is followed by the arc of the lower
diagram that begins there, and conversely. A stack with its pieces linked in this way is
determined by its two parts up to naming its components.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.IsLinkedStack`: a stack with linked pieces.
* `FiniteTypeFoundations.QTangleDecomposition.Linkage.exists_equiv`: linked lists of the same
  pieces agree up to naming.
-/

namespace FiniteTypeFoundations

open Jacobi

namespace QTangleDecomposition

variable {X Y Z X' : Type}

/-- The points of the cuts of a walk. -/
theorem walk_head_mem (D : QTangleDecomposition X) (x : X) : (D.walk x).headD (0, 0) ∈ D.walk x := by
  rcases h : D.walk x with _ | ⟨a, l⟩
  · exact absurd h (D.walk_ne_nil x)
  · simp

theorem walk_last_mem (D : QTangleDecomposition X) (x : X) : (D.walk x).getLastD (0, 0) ∈ D.walk x := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (D.walk_ne_nil x),
    Option.getD_some]
  exact List.getLast_mem _

/-- An arc begins at the boundary place at which it enters. -/
theorem head_eq_of_entryPlace (D : QTangleDecomposition X) {x : X} (h : D.closed x = false) :
    (D.walk x).headD (0, 0) =
      (if (D.entryPlace x).1 then 0 else D.levels.length, (D.entryPlace x).2) := by
  have he := (D.walk_arc x h).1
  simp only [entryPlace, QTangleDecomposition.isUp]
  suffices key : ∀ q : ℕ × ℕ, QTangle.enters D.top D.levels q = true →
      q = (if (!QTangle.isUp D.top D.levels q) = true then 0 else D.levels.length, q.2) from
    key _ he
  intro q hq
  rcases Bool.eq_false_or_eq_true (QTangle.isUp D.top D.levels q) with hu | hu <;>
    simp [QTangle.enters, hu] at hq ⊢ <;> exact Prod.ext hq rfl

/-- An arc ends at the boundary place at which it leaves. -/
theorem last_eq_of_exitPlace (D : QTangleDecomposition X) {x : X} (h : D.closed x = false) :
    (D.walk x).getLastD (0, 0) =
      (if (D.exitPlace x).1 then 0 else D.levels.length, (D.exitPlace x).2) := by
  have he := congrArg List.getLast? (D.walk_arc x h).2
  rw [List.getLast?_map, List.getLast?_concat,
    List.getLast?_eq_getLast_of_ne_nil (D.walk_ne_nil x), Option.map_some,
    Option.some.injEq] at he
  have hl : (D.walk x).getLastD (0, 0) = (D.walk x).getLast (D.walk_ne_nil x) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (D.walk_ne_nil x),
      Option.getD_some]
  rw [← hl] at he
  have hp := (mem_points_iff.mp ((D.walk_nodup x).2 _ (D.walk_last_mem x))).1
  simp only [exitPlace, QTangleDecomposition.isUp]
  refine (fun q : ℕ × ℕ => ?_ : ∀ q : ℕ × ℕ, QTangle.next? D.top D.levels q = none →
    q.1 ≤ D.levels.length →
      q = (if QTangle.isUp D.top D.levels q = true then 0 else D.levels.length, q.2)) _ he hp
  intro he hp
  unfold QTangle.next? at he
  rcases Bool.eq_false_or_eq_true (QTangle.isUp D.top D.levels q) with hu | hu <;>
    simp [hu] at he ⊢
  · exact Prod.ext he rfl
  · exact Prod.ext (by omega) rfl

/-- Arcs entering at one place are equal. -/
theorem eq_of_entryPlace_eq (D : QTangleDecomposition X) {x y : X} (hx : D.closed x = false)
    (hy : D.closed y = false) (h : D.entryPlace x = D.entryPlace y) : x = y := by
  have hm := D.walk_head_mem y
  rw [D.head_eq_of_entryPlace hy, ← h, ← D.head_eq_of_entryPlace hx] at hm
  exact (D.covers _ ((D.walk_nodup x).2 _ (D.walk_head_mem x))).unique (D.walk_head_mem x) hm

/-- Arcs leaving at one place are equal. -/
theorem eq_of_exitPlace_eq (D : QTangleDecomposition X) {x y : X} (hx : D.closed x = false)
    (hy : D.closed y = false) (h : D.exitPlace x = D.exitPlace y) : x = y := by
  have hm := D.walk_last_mem y
  rw [D.last_eq_of_exitPlace hy, ← h, ← D.last_eq_of_exitPlace hx] at hm
  exact (D.covers _ ((D.walk_nodup x).2 _ (D.walk_last_mem x))).unique (D.walk_last_mem x) hm

variable (A : QTangleDecomposition Y) (B : QTangleDecomposition Z)

/-- The piece `t` ends on the middle line of a stack where the piece `t'` begins. -/
def Link : Y ⊕ Z → Y ⊕ Z → Prop
  | .inl y, .inr z => A.closed y = false ∧ B.closed z = false ∧
      ∃ i, A.exitPlace y = (false, i) ∧ B.entryPlace z = (true, i)
  | .inr z, .inl y => A.closed y = false ∧ B.closed z = false ∧
      ∃ i, B.exitPlace z = (true, i) ∧ A.entryPlace y = (false, i)
  | _, _ => False

/-- The piece begins on an outer line of a stack. -/
def StartsOutside : Y ⊕ Z → Prop
  | .inl y => A.closed y = false ∧ (A.entryPlace y).1 = true
  | .inr z => B.closed z = false ∧ (B.entryPlace z).1 = false

/-- The piece ends on an outer line of a stack. -/
def EndsOutside : Y ⊕ Z → Prop
  | .inl y => A.closed y = false ∧ (A.exitPlace y).1 = true
  | .inr z => B.closed z = false ∧ (B.exitPlace z).1 = false

variable {A B}

theorem Link.interval {t t' : Y ⊕ Z} (h : Link A B t t') :
    Sum.elim A.closed B.closed t = false ∧ Sum.elim A.closed B.closed t' = false := by
  rcases t with y | z <;> rcases t' with y' | z'
  · exact h.elim
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.1, h.1⟩
  · exact h.elim

theorem Link.not_startsOutside {t t' : Y ⊕ Z} (h : Link A B t t') : ¬ StartsOutside A B t' := by
  rcases t with y | z <;> rcases t' with y' | z'
  · exact h.elim
  · obtain ⟨-, -, i, -, hi⟩ := h
    simp [StartsOutside, hi]
  · obtain ⟨-, -, i, -, hi⟩ := h
    simp [StartsOutside, hi]
  · exact h.elim

theorem Link.not_endsOutside {t t' : Y ⊕ Z} (h : Link A B t t') : ¬ EndsOutside A B t := by
  rcases t with y | z <;> rcases t' with y' | z'
  · exact h.elim
  · obtain ⟨-, -, i, hi, -⟩ := h
    simp [EndsOutside, hi]
  · obtain ⟨-, -, i, hi, -⟩ := h
    simp [EndsOutside, hi]
  · exact h.elim

/-- A piece links to one piece at most. -/
theorem Link.right_unique {t t₁ t₂ : Y ⊕ Z} (h₁ : Link A B t t₁) (h₂ : Link A B t t₂) :
    t₁ = t₂ := by
  rcases t with y | z <;> rcases t₁ with u | u <;> rcases t₂ with v | v
  all_goals first | exact h₁.elim | exact h₂.elim | skip
  · obtain ⟨-, hu, i, hi, hi'⟩ := h₁
    obtain ⟨-, hv, j, hj, hj'⟩ := h₂
    obtain rfl : i = j := (Prod.mk.inj (hi.symm.trans hj)).2
    exact congrArg Sum.inr (B.eq_of_entryPlace_eq hu hv (hi'.trans hj'.symm))
  · obtain ⟨hu, -, i, hi, hi'⟩ := h₁
    obtain ⟨hv, -, j, hj, hj'⟩ := h₂
    obtain rfl : i = j := (Prod.mk.inj (hi.symm.trans hj)).2
    exact congrArg Sum.inl (A.eq_of_entryPlace_eq hu hv (hi'.trans hj'.symm))

/-- A piece is linked from one piece at most. -/
theorem left_unique_link {t₁ t₂ t : Y ⊕ Z} (h₁ : Link A B t₁ t) (h₂ : Link A B t₂ t) :
    t₁ = t₂ := by
  rcases t with y | z <;> rcases t₁ with u | u <;> rcases t₂ with v | v
  all_goals first | exact h₁.elim | exact h₂.elim | skip
  · obtain ⟨-, hu, i, hi, hi'⟩ := h₁
    obtain ⟨-, hv, j, hj, hj'⟩ := h₂
    obtain rfl : i = j := (Prod.mk.inj (hi'.symm.trans hj')).2
    exact congrArg Sum.inr (B.eq_of_exitPlace_eq hu hv (hi.trans hj.symm))
  · obtain ⟨hu, -, i, hi, hi'⟩ := h₁
    obtain ⟨hv, -, j, hj, hj'⟩ := h₂
    obtain rfl : i = j := (Prod.mk.inj (hi'.symm.trans hj')).2
    exact congrArg Sum.inl (A.eq_of_exitPlace_eq hu hv (hi.trans hj.symm))

/-- Around a chain that closes up every piece links to the next. -/
theorem link_mod {l : List (Y ⊕ Z)} {hl : l ≠ []} (hw : Link A B (l.getLast hl) (l.head hl))
    (hc : l.IsChain (Link A B)) (k : ℕ) :
    Link A B (l[k % l.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hl)))
      (l[(k + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hl))) := by
  have hpos := List.length_pos_iff.mpr hl
  have hk := Nat.mod_lt k hpos
  have hstep : (k + 1) % l.length = (k % l.length + 1) % l.length := by
    rw [Nat.mod_add_mod]
  by_cases h : k % l.length + 1 < l.length
  · have := List.isChain_iff_getElem.mp hc (k % l.length) h
    convert this using 2
    rw [hstep, Nat.mod_eq_of_lt h]
  · have e : k % l.length = l.length - 1 := by omega
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at hw
    convert hw using 2
    rw [hstep, show k % l.length + 1 = l.length by omega, Nat.mod_self]

variable (A B) in
/-- The lists `c` follow the links: the pieces of an arc lead from an outer line to an outer line,
those of a circle are one circle or close up. -/
structure Linkage (closed : X → Bool) (c : X → List (Y ⊕ Z)) : Prop where
  /-- The lists cut the skeleton. -/
  joining : IsJoining (skeletonKinds (Sum.elim A.closed B.closed)) (skeletonKinds closed) c
  /-- Every component has a piece. -/
  ne_nil : ∀ x, c x ≠ []
  /-- Consecutive pieces link. -/
  chain : ∀ x, (c x).IsChain (Link A B)
  /-- An arc begins and ends outside. -/
  arc : ∀ x, closed x = false →
    StartsOutside A B ((c x).head (ne_nil x)) ∧ EndsOutside A B ((c x).getLast (ne_nil x))
  /-- A circle closes up, unless it is one circle. -/
  circle : ∀ x, closed x = true →
    (∃ t, c x = [t] ∧ Sum.elim A.closed B.closed t = true) ∨
      Link A B ((c x).getLast (ne_nil x)) ((c x).head (ne_nil x))

/-- Two chains with one beginning that both cannot go on, except back to it, are equal. -/
theorem eq_of_isChain_link {l l' : List (Y ⊕ Z)} (hl : l ≠ []) (hl' : l' ≠ [])
    (hn : l.Nodup) (hn' : l'.Nodup) (hc : l.IsChain (Link A B)) (hc' : l'.IsChain (Link A B))
    (hh : l.head hl = l'.head hl')
    (he : ∀ u, Link A B (l.getLast hl) u → u = l.head hl)
    (he' : ∀ u, Link A B (l'.getLast hl') u → u = l'.head hl') : l = l' := by
  induction l generalizing l' with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rcases l' with _ | ⟨a', l'⟩
    · exact absurd rfl hl'
    obtain rfl : a = a' := hh
    rcases l with _ | ⟨b, l⟩ <;> rcases l' with _ | ⟨b', l'⟩
    · rfl
    · exact absurd (he b' (List.isChain_cons_cons.mp hc').1)
        fun e => (List.nodup_cons.mp hn').1 (List.mem_cons.mpr (Or.inl e.symm))
    · exact absurd (he' b (List.isChain_cons_cons.mp hc).1)
        fun e => (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl e.symm))
    · obtain ⟨h₁, hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨h₁', hc'⟩ := List.isChain_cons_cons.mp hc'
      have hb := h₁.right_unique h₁'
      subst hb
      refine congrArg (a :: ·) ?_
      by_contra hne
      rw [List.nodup_cons] at hn hn'
      -- the tails agree up to the shorter one, whose last piece links back to `a`
      clear ih
      revert hne
      suffices key : ∀ {p q : List (Y ⊕ Z)} (w : Y ⊕ Z), (w :: p).IsChain (Link A B) →
          (w :: q).IsChain (Link A B) →
          (∀ u, Link A B ((w :: p).getLast (List.cons_ne_nil _ _)) u → u = a) →
          (∀ u, Link A B ((w :: q).getLast (List.cons_ne_nil _ _)) u → u = a) →
          a ∉ p → a ∉ q → p = q by
        intro hne
        refine hne (congrArg (b :: ·) (key b hc hc' ?_ ?_ (fun h => hn.1 (List.mem_cons_of_mem _ h))
          fun h => hn'.1 (List.mem_cons_of_mem _ h)))
        · intro u hu
          exact he u (by rwa [List.getLast_cons (List.cons_ne_nil _ _)])
        · intro u hu
          exact he' u (by rwa [List.getLast_cons (List.cons_ne_nil _ _)])
      intro p
      induction p with
      | nil =>
        intro q w _ hq hp' _ _ haq
        rcases q with _ | ⟨v, q⟩
        · rfl
        · exact absurd (hp' v (List.isChain_cons_cons.mp hq).1)
            fun e => haq (List.mem_cons.mpr (Or.inl e.symm))
      | cons u p ihp =>
        intro q w hp hq hp' hq' hap haq
        rcases q with _ | ⟨v, q⟩
        · exact absurd (hq' u (List.isChain_cons_cons.mp hp).1)
            fun e => hap (List.mem_cons.mpr (Or.inl e.symm))
        · obtain ⟨g₁, hp⟩ := List.isChain_cons_cons.mp hp
          obtain ⟨g₂, hq⟩ := List.isChain_cons_cons.mp hq
          have hv := g₁.right_unique g₂
          subst hv
          refine congrArg (u :: ·) (ihp u hp hq (fun z hz => hp' z ?_) (fun z hz => hq' z ?_)
            (fun h => hap (List.mem_cons_of_mem _ h)) fun h => haq (List.mem_cons_of_mem _ h))
          · rwa [List.getLast_cons (List.cons_ne_nil _ _)]
          · rwa [List.getLast_cons (List.cons_ne_nil _ _)]

variable {closed : X → Bool} {closed' : X' → Bool} {c : X → List (Y ⊕ Z)}
  {c' : X' → List (Y ⊕ Z)}

/-- Every piece of an arc but the first has a predecessor. -/
theorem Linkage.eq_head_of_startsOutside (h : Linkage A B closed c) {x : X} {t : Y ⊕ Z}
    (ht : t ∈ c x) (hs : StartsOutside A B t) :
    closed x = false ∧ (c x).head (h.ne_nil x) = t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  obtain rfl : i = 0 := by
    by_contra h0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact (List.isChain_iff_getElem.mp (h.chain x) k hi).not_startsOutside hs
  refine ⟨?_, List.head_eq_getElem _⟩
  by_contra hx
  rw [Bool.not_eq_false] at hx
  rcases h.circle x hx with ⟨u, hu, hu'⟩ | hl
  · have h0 : Sum.elim A.closed B.closed ((c x)[0]) = false := by
      generalize (c x)[0] = w at hs
      rcases w with y | z <;> exact hs.1
    simp [hu, hu'] at h0
  · rw [List.head_eq_getElem] at hl
    exact hl.not_startsOutside hs

/-- Every piece of an arc but the last has a successor. -/
theorem Linkage.eq_last_of_endsOutside (h : Linkage A B closed c) {x : X} {t : Y ⊕ Z}
    (ht : t ∈ c x) (hs : EndsOutside A B t) :
    closed x = false ∧ (c x).getLast (h.ne_nil x) = t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  obtain rfl : i = (c x).length - 1 := by
    by_contra h0
    exact (List.isChain_iff_getElem.mp (h.chain x) i (by omega)).not_endsOutside hs
  refine ⟨?_, List.getLast_eq_getElem _⟩
  by_contra hx
  rw [Bool.not_eq_false] at hx
  rcases h.circle x hx with ⟨u, hu, hu'⟩ | hl
  · have h0 : Sum.elim A.closed B.closed ((c x)[(c x).length - 1]) = false := by
      generalize (c x)[(c x).length - 1] = w at hs
      rcases w with y | z <;> exact hs.1
    simp [hu, hu'] at h0
  · rw [List.getLast_eq_getElem] at hl
    exact hl.not_endsOutside hs

/-- **Linked lists of the same pieces agree up to naming the components.** -/
theorem Linkage.exists_equiv (h : Linkage A B closed c) (h' : Linkage A B closed' c') :
    ∃ π : X' ≃ X, ∀ x', closed (π x') = closed' x' ∧
      (skeletonKinds closed' x').SameLegs (c (π x')) (c' x') := by
  classical
  choose f hf using fun x' : X' => h.joining.toIsCutting.cover ((c' x').head (h'.ne_nil x'))
  have key : ∀ x', closed (f x') = closed' x' ∧
      (skeletonKinds closed' x').SameLegs (c (f x')) (c' x') := by
    intro x'
    have hsingle : ∀ {W : Type} {cl : W → Bool} {d : W → List (Y ⊕ Z)}, Linkage A B cl d →
        ∀ {w : W} {u : Y ⊕ Z}, u ∈ d w → Sum.elim A.closed B.closed u = true →
          d w = [u] ∧ cl w = true := by
      intro W cl d hd w u hu hu'
      rcases hd.joining.kind w with ⟨v, hv, -, hκ⟩ | ⟨hint, -⟩
      · rw [hv, List.mem_singleton] at hu
        subst hu
        refine ⟨hv, ?_⟩
        cases e : cl w <;> simp [skeletonKinds, e] at hκ ⊢
      · exact absurd (hint u hu) (by simp [skeletonKinds, hu'])
    have hnd := h.joining.toIsCutting.nodup (f x')
    have hnd' := h'.joining.toIsCutting.nodup x'
    rcases hx : closed' x' with _ | _
    · obtain ⟨hc, hh⟩ := h.eq_head_of_startsOutside (hf x') (h'.arc x' hx).1
      refine ⟨hc, SiteKind.SameLegs.of_eq _ (eq_of_isChain_link (h.ne_nil _) (h'.ne_nil _) hnd hnd'
        (h.chain _) (h'.chain _) hh (fun u hu => absurd (h.arc _ hc).2 hu.not_endsOutside)
        fun u hu => absurd (h'.arc _ hx).2 hu.not_endsOutside)⟩
    · rcases h'.circle x' hx with ⟨t, ht, ht'⟩ | hwrap
      · have htc : t ∈ c (f x') := by
          have := hf x'
          simp only [ht, List.head_cons] at this
          exact this
        obtain ⟨e, e'⟩ := hsingle h htc ht'
        exact ⟨e', by rw [e, ht]; exact SiteKind.SameLegs.refl _ _⟩
      · have hhead : Sum.elim A.closed B.closed ((c' x').head (h'.ne_nil x')) = false :=
          hwrap.interval.2
        have hcl : closed (f x') = true := by
          by_contra hc
          rw [Bool.not_eq_true] at hc
          obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem (hf x')
          -- follow the circle back to the first piece of the arc
          have back : ∀ k (hk : k < (c (f x')).length) (s : Y ⊕ Z), s ∈ c' x' →
              (c (f x'))[k] = s → False := by
            intro k
            induction k with
            | zero =>
              intro hk s hs hks
              have hout : StartsOutside A B s := by
                rw [← hks, ← List.head_eq_getElem (h.ne_nil _)]
                exact (h.arc _ hc).1
              exact absurd (h'.eq_head_of_startsOutside hs hout).1 (by simp [hx])
            | succ k ihk =>
              intro hk s hs hks
              have hl := List.isChain_iff_getElem.mp (h.chain (f x')) k hk
              rw [hks] at hl
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
              rcases j with _ | j
              · have hw := hwrap
                rw [List.head_eq_getElem] at hw
                have e := left_unique_link hl hw
                exact ihk (by omega) _ (List.getLast_mem _) e
              · exact ihk (by omega) _ (List.getElem_mem _)
                  (left_unique_link hl (List.isChain_iff_getElem.mp (h'.chain x') j hj))
          exact back i hi _ (List.head_mem _) hi'
        refine ⟨hcl, ?_⟩
        rcases h.circle _ hcl with ⟨t, ht, ht'⟩ | hwrap'
        · have := hf x'
          rw [ht, List.mem_singleton] at this
          rw [this, ht'] at hhead
          exact absurd hhead (by simp)
        · obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem (hf x')
          have hne : (c (f x')).rotate i ≠ [] := by simp [h.ne_nil]
          have hch : ((c (f x')).rotate i).IsChain (Link A B) := by
            rw [List.isChain_iff_getElem]
            intro k hk
            rw [List.length_rotate] at hk
            rw [List.getElem_rotate, List.getElem_rotate]
            have := link_mod hwrap' (h.chain (f x')) (k + i)
            convert this using 3
            rw [Nat.add_right_comm]
          have hlast : Link A B (((c (f x')).rotate i).getLast hne)
              (((c (f x')).rotate i).head hne) := by
            rw [List.getLast_eq_getElem, List.head_eq_getElem, List.getElem_rotate,
              List.getElem_rotate]
            have := link_mod hwrap' (h.chain (f x')) (((c (f x')).rotate i).length - 1 + i)
            have hlen : 0 < (c (f x')).length := by omega
            convert this using 2
            simp only [List.length_rotate]
            rw [show (c (f x')).length - 1 + i + 1 = 0 + i + (c (f x')).length by omega,
              Nat.add_mod_right]
          have hhead' : ((c (f x')).rotate i).head hne = (c' x').head (h'.ne_nil x') := by
            rw [List.head_eq_getElem, List.getElem_rotate, ← hi']
            simp [Nat.mod_eq_of_lt hi]
          have e := eq_of_isChain_link hne (h'.ne_nil x') (List.nodup_rotate.mpr hnd) hnd' hch
            (h'.chain x') hhead' (fun u hu => hu.right_unique hlast)
            fun u hu => hu.right_unique hwrap
          simp only [skeletonKinds, hx]
          exact ⟨i, e⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · by_contra hne
      have hma : (c' a).head (h'.ne_nil a) ∈ c' b := (key b).2.perm.mem_iff.mp (hab ▸ hf a)
      exact h'.joining.toIsCutting.disjoint a b hne (List.head_mem _) hma
    · obtain ⟨x', hx'⟩ := h'.joining.toIsCutting.cover ((c x).head (h.ne_nil x))
      refine ⟨x', ?_⟩
      by_contra hne
      exact h.joining.toIsCutting.disjoint _ _ hne ((key x').2.perm.mem_iff.mpr hx')
        (List.head_mem _)
  exact ⟨Equiv.ofBijective f hbij, key⟩

/-- A stack whose pieces are linked, its arcs keeping their outer ends. -/
structure IsLinkedStack (D : QTangleDecomposition X) (A : QTangleDecomposition Y) (B : QTangleDecomposition Z)
    (c : X → List (Y ⊕ Z)) : Prop
    extends D.IsStack A B c where
  /-- The pieces are linked. -/
  linkage : Linkage A B D.closed c
  /-- An arc enters where its first piece does. -/
  entry : ∀ x, D.closed x = false →
    D.entryPlace x = Sum.elim A.entryPlace B.entryPlace ((c x).head (linkage.ne_nil x))
  /-- An arc leaves where its last piece does. -/
  exit : ∀ x, D.closed x = false →
    D.exitPlace x = Sum.elim A.exitPlace B.exitPlace ((c x).getLast (linkage.ne_nil x))

end QTangleDecomposition

end FiniteTypeFoundations
