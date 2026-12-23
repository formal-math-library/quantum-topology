/-
Absorbing items of the second cell of a composite, step by step.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationLeft

/-!
# Absorption in the second cell

When items of the second cell are absorbed, the terms of a composite are matched: a term whose
blocks avoid the absorbed slots becomes a term of the new composite with the same exponent, and
the others have to vanish.  Here are the parts of this that do not depend on what is absorbed.

* `ChainFactorization.Matched`: terms that correspond, apart from some that are left out.
* `ChainFactorization.matched_distributions`: distributions with fewer rooms.
* `ChainFactorization.CellList.matched_insertAnnulus`, `glueBlocks_absorb`: one step.
* `ChainFactorization.CellList.matched_glueRight`, `glueSum_eq_of_matched`: the composite.
-/

universe w u

namespace ChainFactorization

/-- The second list is the first without some entries satisfying `K`, entry by entry related by
`R`. -/
inductive Matched {A B : Type*} (R : A → B → Prop) (K : A → Prop) : List A → List B → Prop
  | nil : Matched R K [] []
  | pair {a b l l'} : R a b → Matched R K l l' → Matched R K (a :: l) (b :: l')
  | skip {a l l'} : K a → Matched R K l l' → Matched R K (a :: l) l'

namespace Matched

variable {A B A' B' : Type*} {R : A → B → Prop} {R' : A' → B' → Prop} {K : A → Prop}
  {K' : A' → Prop}

/-- Matched lists, one after the other. -/
theorem append {l₁ l₂ : List A} {m₁ m₂ : List B} (h₁ : Matched R K l₁ m₁)
    (h₂ : Matched R K l₂ m₂) : Matched R K (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | pair h _ ih => exact .pair h ih
  | skip h _ ih => exact .skip h ih

/-- A list of entries that are left out. -/
theorem of_forall : ∀ {l : List A}, (∀ a ∈ l, K a) → Matched R K l ([] : List B)
  | [], _ => .nil
  | _ :: _, h => .skip (h _ List.mem_cons_self)
      (of_forall fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- A list against itself. -/
theorem refl {R : A → A → Prop} : ∀ {l : List A}, (∀ a ∈ l, R a a) → Matched R K l l
  | [], _ => .nil
  | _ :: _, h => .pair (h _ List.mem_cons_self)
      (refl fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Mapped lists. -/
theorem map {l : List A} {m : List B} (h : Matched R K l m) {f : A → A'} {g : B → B'}
    (hR : ∀ a ∈ l, ∀ b ∈ m, R a b → R' (f a) (g b)) (hK : ∀ a ∈ l, K a → K' (f a)) :
    Matched R' K' (l.map f) (m.map g) := by
  induction h with
  | nil => exact .nil
  | pair h _ ih =>
    exact .pair (hR _ List.mem_cons_self _ List.mem_cons_self h)
      (ih (fun a ha b hb => hR a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        fun a ha => hK a (List.mem_cons_of_mem _ ha))
  | skip h _ ih =>
    exact .skip (hK _ List.mem_cons_self h) (ih (fun a ha => hR a (List.mem_cons_of_mem _ ha))
      fun a ha => hK a (List.mem_cons_of_mem _ ha))

/-- Lists of lists. -/
theorem flatMap {l : List A} {m : List B} (h : Matched R K l m) {f : A → List A'}
    {g : B → List B'} (hR : ∀ a ∈ l, ∀ b ∈ m, R a b → Matched R' K' (f a) (g b))
    (hK : ∀ a ∈ l, K a → ∀ a' ∈ f a, K' a') : Matched R' K' (l.flatMap f) (m.flatMap g) := by
  induction h with
  | nil => exact .nil
  | pair h _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hR _ List.mem_cons_self _ List.mem_cons_self h).append
      (ih (fun a ha b hb => hR a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        fun a ha => hK a (List.mem_cons_of_mem _ ha))
  | @skip a l m h _ ih =>
    have h₂ := ih (fun a' ha => hR a' (List.mem_cons_of_mem _ ha))
      fun a' ha => hK a' (List.mem_cons_of_mem _ ha)
    rw [List.flatMap_cons, ← List.nil_append (m.flatMap g)]
    exact (of_forall (hK a List.mem_cons_self h)).append h₂

/-- A weaker relation. -/
theorem imp {l : List A} {m : List B} (h : Matched R K l m) {R'' : A → B → Prop} {K'' : A → Prop}
    (hR : ∀ a ∈ l, ∀ b ∈ m, R a b → R'' a b) (hK : ∀ a ∈ l, K a → K'' a) :
    Matched R'' K'' l m := by
  simpa using h.map (f := id) (g := id) hR hK

end Matched

/-- **Distributions with fewer rooms**: those that use only the rooms that stay correspond to the
distributions over these, and every other one has a block at a room that goes. -/
theorem matched_distributions {X E : Type*} (C : List X) (room room' keep : X → Bool)
    (h : ∀ x ∈ C, keep x = true → room' x = true → room x = true) (r : List E) :
    Matched (fun p p' => (C.filter keep).zip p' = (C.zip p).filter (fun b => keep b.1) ∧
        ∀ b ∈ C.zip p, b.2 ≠ [] → keep b.1 = true ∧ room' b.1 = true)
      (fun p => ∃ b ∈ C.zip p, b.2 ≠ [] ∧ ¬(keep b.1 = true ∧ room' b.1 = true))
      (distributions (C.map room) r) (distributions ((C.filter keep).map room') r) := by
  induction C generalizing r with
  | nil => exact Matched.refl fun p _ => by simp
  | cons x C ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hstep : ∀ (B : List E) (p : List (List E)),
        (∃ b ∈ C.zip p, b.2 ≠ [] ∧ ¬(keep b.1 = true ∧ room' b.1 = true)) →
          ∃ b ∈ (x :: C).zip (B :: p), b.2 ≠ [] ∧ ¬(keep b.1 = true ∧ room' b.1 = true) :=
      fun B p ⟨b, hb, hb'⟩ => ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
    have hempty : ∀ (p p' : List (List E)),
        ((C.filter keep).zip p' = (C.zip p).filter (fun b => keep b.1) ∧
          ∀ b ∈ C.zip p, b.2 ≠ [] → keep b.1 = true ∧ room' b.1 = true) →
        ∀ b ∈ (x :: C).zip ([] :: p), b.2 ≠ [] → keep b.1 = true ∧ room' b.1 = true :=
      fun p p' hp b hb hb' => by
        rw [List.zip_cons_cons, List.mem_cons] at hb
        rcases hb with rfl | hb
        exacts [absurd rfl hb', hp.2 b hb hb']
    by_cases hk : keep x = true ∧ room' x = true
    · have hr : room x = true := h x List.mem_cons_self hk.1 hk.2
      simp only [List.map_cons, List.filter_cons, hk.1, ↓reduceIte, hr, hk.2, distributions]
      refine (Matched.refl (R := fun i j : ℕ => i = j) (K := fun _ => False)
        fun i _ => rfl).flatMap (fun i _ j _ e => ?_) fun i _ hf => hf.elim
      subst e
      refine (ih (r.drop i)).map (fun p _ p' _ hp => ⟨?_, fun b hb hb' => ?_⟩) fun p _ => hstep _ p
      · simp [hk.1, hp.1]
      · rw [List.zip_cons_cons, List.mem_cons] at hb
        rcases hb with rfl | hb
        exacts [hk, hp.2 b hb hb']
    -- only the empty block may stay at `x`
    have hrest : ∀ r : List E, Matched
        (fun p p' => ((x :: C).filter keep).zip p' =
            ((x :: C).zip p).filter (fun b => keep b.1) ∧
          ∀ b ∈ (x :: C).zip p, b.2 ≠ [] → keep b.1 = true ∧ room' b.1 = true)
        (fun p => ∃ b ∈ (x :: C).zip p, b.2 ≠ [] ∧ ¬(keep b.1 = true ∧ room' b.1 = true))
        ((distributions (C.map room) r).map ([] :: ·))
        (distributions (((x :: C).filter keep).map room') r) := fun r => by
      by_cases hkx : keep x = true
      · have hr' : room' x = false := by simpa [hkx] using hk
        simp only [List.filter_cons, hkx, ↓reduceIte, List.map_cons, hr', distributions]
        exact (ih r).map (fun p _ p' _ hp => ⟨by simp [hkx, hp.1],
          hempty p p' hp⟩) fun p _ => hstep _ p
      · simp only [List.filter_cons, hkx]
        simpa only [List.map_id, Bool.false_eq_true, ↓reduceIte] using
          (ih r).map (f := ([] :: ·)) (g := id)
            (R' := fun p p' => (C.filter keep).zip p' =
                ((x :: C).zip p).filter (fun b => keep b.1) ∧
              ∀ b ∈ (x :: C).zip p, b.2 ≠ [] → keep b.1 = true ∧ room' b.1 = true)
            (K' := fun p => ∃ b ∈ (x :: C).zip p,
              b.2 ≠ [] ∧ ¬(keep b.1 = true ∧ room' b.1 = true))
            (fun p _ p' _ hp => ⟨by simp [hkx, hp.1], hempty p p' hp⟩) fun p _ => hstep _ p
    cases hr : room x with
    | false => simpa [hr, distributions] using hrest r
    | true =>
      simp only [List.map_cons, hr, distributions, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      rw [← List.append_nil (distributions (((x :: C).filter keep).map room') r)]
      refine Matched.append (by simpa using hrest r) (Matched.of_forall fun p hp => ?_)
      obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨(x, r.take (i + 1)), by simp, fun e => ?_, hk⟩
      have := congrArg List.length e
      simp only [List.length_take, List.length_nil, List.mem_range] at this hi
      omega

variable {L : Type u} {W CI OI OO : Type}

/-- The branes of a chain of corners are not changed by leaving out corners without blocks and
renaming the others. -/
theorem lookup_cornerLabels_filter {keep : ℕ → Bool} {ρ : ℕ → ℕ} (cur : Option L)
    {blocks : List (ℕ × List (ℕ × Option L))} (hb : ∀ b ∈ blocks, keep b.1 = false → b.2 = [])
    {x : ℕ} (hx : keep x = true)
    (hρ : ∀ b ∈ blocks, keep b.1 = true → ρ b.1 = ρ x → b.1 = x) :
    (cornerLabels cur ((blocks.filter fun b => keep b.1).map (Prod.map ρ id))).lookup (ρ x) =
      (cornerLabels cur blocks).lookup x := by
  induction blocks generalizing cur with
  | nil => rfl
  | cons b blocks ih =>
    obtain ⟨y, B⟩ := b
    have ih := fun cur => ih cur (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
      fun b hb' => hρ b (List.mem_cons_of_mem _ hb')
    cases hk : keep y with
    | false =>
      obtain rfl : B = [] := hb (y, B) List.mem_cons_self hk
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, cornerLabels,
        List.lookup_cons, beq_false_of_ne (show x ≠ y from fun e => by simp [e, hk] at hx)]
      simpa using ih cur
    | true =>
      simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons, Prod.map_apply, id_eq,
        cornerLabels, List.lookup_cons]
      by_cases e : x = y
      · simp [e]
      · rw [beq_false_of_ne e,
          beq_false_of_ne fun h => e (hρ (y, B) List.mem_cons_self hk h.symm).symm]
        exact ih _

/-- An insertion into a list with renamed slots. -/
theorem insertAfter_modifyWord_map (d : ℤ) {σ : ℕ → ℕ} {x : ℕ} {B : List (ℕ × Option L)}
    (hB : ∀ z ∈ B, σ z.1 = z.1) {g : List (CellItem L W CI OI OO)}
    (hσ : ∀ y ∈ g, ∀ z ∈ y.word, σ z.1 = σ x → z.1 = x) :
    insertAfter d (σ x) B (g.map (CellItem.modifyWord (List.map (Prod.map σ id)))) =
      ((insertAfter d x B g).1,
        (insertAfter d x B g).2.map (CellItem.modifyWord (List.map (Prod.map σ id)))) := by
  induction g with
  | nil => rfl
  | cons y g ih =>
    have ih := ih fun z hz => hσ z (List.mem_cons_of_mem _ hz)
    have hword : (y.modifyWord (List.map (Prod.map σ id))).word =
        y.word.map (Prod.map σ id) := by
      cases y <;> simp [CellItem.word, CellItem.modifyWord]
    have hmem : ∀ w : List (ℕ × Option L), (∀ z ∈ w, σ z.1 = σ x → z.1 = x) →
        (σ x ∈ (w.map (Prod.map σ id)).map Prod.fst ↔ x ∈ w.map Prod.fst) := fun w hw => by
      simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
        exact ⟨z, hz, hw z hz e⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨p, l, q, hw, hp⟩ := exists_split hy
      rw [List.map_cons, insertAfter_cons_split d B g hw hp,
        insertAfter_cons_split d _ _ (a := p.map (Prod.map σ id)) (c := q.map (Prod.map σ id))
          (l := l) (by rw [hword, hw]; simp) fun h => hp ((hmem p fun z hz =>
            hσ y List.mem_cons_self z (by rw [hw]; simp [hz])).1 h)]
      have hB' : B.map (Prod.map σ id) = B := by
        conv_rhs => rw [← List.map_id B]
        exact List.map_congr_left fun z hz => Prod.ext (hB z hz) rfl
      refine Prod.ext (by simp) ?_
      cases y <;> simp [CellItem.modifyWord, hB']
    · rw [List.map_cons, insertAfter_cons_of_notMem d B g hy,
        insertAfter_cons_of_notMem d _ _ (by
          rwa [hword, hmem _ fun z => hσ y List.mem_cons_self z]), ih]
      simp [CellItem.degree_modifyWord_map]

/-- An insertion after a slot that is present adds the slots of the block. -/
theorem slots_insertAfter_of_mem (d : ℤ) {x : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (hx : ∃ y ∈ g, x ∈ y.word.map Prod.fst) :
    ((insertAfter d x B g).2.flatMap fun y => y.word.map Prod.fst).Perm
      (B.map Prod.fst ++ g.flatMap fun y => y.word.map Prod.fst) := by
  induction g with
  | nil => simp at hx
  | cons y g ih =>
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨a, l, c, hw, ha⟩ := exists_split hy
      rw [insertAfter_cons_split d B g hw ha, List.flatMap_cons, List.flatMap_cons,
        CellItem.word_modifyWord (by rw [hw]; simp), hw, ← List.append_assoc]
      refine List.Perm.append_right _ ?_
      rw [← List.map_append]
      refine List.Perm.map _ ?_
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (List.perm_append_comm (l₁ := a ++ [(x, l)]) (l₂ := B)).append_right c
    · obtain ⟨v, hv, hxv⟩ := hx
      rw [insertAfter_cons_of_notMem d B g hy, List.flatMap_cons, List.flatMap_cons]
      refine ((ih ⟨v, (List.mem_cons.1 hv).resolve_left fun e => hy (e ▸ hxv), hxv⟩).append_left
        _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-- An insertion at a slot outside a middle part of equal degree does not see that part. -/
theorem exists_insertAfter_absorb (d : ℤ) {σ : ℕ → ℕ} {x : ℕ} {B : List (ℕ × Option L)}
    (hB : ∀ z ∈ B, σ z.1 = z.1) {P D D' Q : List (CellItem L W CI OI OO)}
    (hD : itemsDegree d D' = itemsDegree d D) (hx : ∃ y ∈ P ++ Q, x ∈ y.word.map Prod.fst)
    (hxD : ∀ y ∈ D, x ∉ y.word.map Prod.fst) (hxD' : ∀ y ∈ D', σ x ∉ y.word.map Prod.fst)
    (hσ : ∀ y ∈ P ++ Q, ∀ z ∈ y.word, σ z.1 = σ x → z.1 = x) :
    ∃ e P' Q', insertAfter d x B (P ++ D ++ Q) = (e, P' ++ D ++ Q') ∧
      insertAfter d (σ x) B (P.map (CellItem.modifyWord (List.map (Prod.map σ id))) ++ D' ++
          Q.map (CellItem.modifyWord (List.map (Prod.map σ id)))) =
        (e, P'.map (CellItem.modifyWord (List.map (Prod.map σ id))) ++ D' ++
          Q'.map (CellItem.modifyWord (List.map (Prod.map σ id)))) ∧
      ((P' ++ Q').flatMap fun y => y.word.map Prod.fst).Perm
        (B.map Prod.fst ++ (P ++ Q).flatMap fun y => y.word.map Prod.fst) := by
  set F := CellItem.modifyWord (L := L) (W := W) (CI := CI) (OI := OI) (OO := OO)
    (List.map (Prod.map σ id))
  have hword : ∀ y : CellItem L W CI OI OO, (F y).word = y.word.map (Prod.map σ id) := fun y => by
    cases y <;> simp [F, CellItem.word, CellItem.modifyWord]
  have hσP := fun y hy => hσ y (List.mem_append_left _ hy)
  have hσQ := fun y hy => hσ y (List.mem_append_right _ hy)
  have hslot : ∀ {g : List (CellItem L W CI OI OO)} (_ : ∀ y ∈ g, ∀ z ∈ y.word,
      σ z.1 = σ x → z.1 = x) {y}, y ∈ g → σ x ∈ (F y).word.map Prod.fst →
        x ∈ y.word.map Prod.fst := fun {g} hg {y} hy h => by
    rw [hword, List.map_map] at h
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨z, hz, hg y hy z hz e⟩
  by_cases hP : ∃ y ∈ P, x ∈ y.word.map Prod.fst
  · refine ⟨(insertAfter d x B P).1, (insertAfter d x B P).2, Q, ?_, ?_, ?_⟩
    · rw [List.append_assoc, insertAfter_append_left d B hP, ← List.append_assoc]
    · obtain ⟨y, hy, hxy⟩ := hP
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxy
      rw [List.append_assoc, insertAfter_append_left d B ⟨F y, List.mem_map_of_mem hy, by
          rw [hword]; exact List.mem_map.2 ⟨_, List.mem_map_of_mem hz, rfl⟩⟩,
        insertAfter_modifyWord_map d hB hσP, ← List.append_assoc]
    · simp only [List.flatMap_append]
      rw [← List.append_assoc]
      exact (slots_insertAfter_of_mem d B hP).append_right _
  · have hP' : ∀ y ∈ P, x ∉ y.word.map Prod.fst := fun y hy h => hP ⟨y, hy, h⟩
    have hQ : ∃ y ∈ Q, x ∈ y.word.map Prod.fst := by
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨y, (List.mem_append.1 hy).resolve_left fun h => hP' y h hxy, hxy⟩
    refine ⟨(B.length : ℤ) * itemsDegree d (P ++ D) + (insertAfter d x B Q).1, P,
      (insertAfter d x B Q).2, ?_, ?_, ?_⟩
    · rw [insertAfter_append_right d B fun y hy => (List.mem_append.1 hy).elim (hP' y) (hxD y)]
    · rw [insertAfter_append_right d B fun y hy => ?_, insertAfter_modifyWord_map d hB hσQ]
      · simp [itemsDegree, List.map_map, Function.comp_def, F, CellItem.degree_modifyWord_map]
          at hD ⊢
        exact .inl hD
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          exact fun h => hP' z hz (hslot hσP hz h)
        · exact hxD' y hy
    · simp only [List.flatMap_append]
      refine ((slots_insertAfter_of_mem d B hQ).append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

namespace CellList

variable {α β γ : OpenClosedBoundary L} {r r' : CellList β γ}

/-- The term of one step of gluing with given blocks at the corners. -/
def glueBlocks (d : ℤ) (c : Fin β.numClosed) (s : ℕ) (first : ℕ × Option L)
    (blocks : List (ℕ × List (ℕ × Option L))) (g : List (PairItem α β γ)) :
    ℤ × List (PairItem α β γ) :=
  let inserted := blocks.foldr
    (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (0, g)
  (inserted.1, (inserted.2.filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c)).map
    (CellItem.modifyWord (List.map fun z : ℕ × Option L =>
      match (cornerLabels first.2 blocks).lookup z.1 with
      | some l => (if z.1 = s then first.1 else z.1, l)
      | none => z)))

/-- Whether a corner of the second cell has room. -/
def hasCornerRoom (r : CellList β γ) (x : ℕ) : Bool :=
  (pairList ([] : CellList α β) r).any fun y => y.isStable && y.word.any fun z => z.1 = x

/-- **One step of gluing under a first return**: the terms of the two cells are matched. -/
theorem matched_insertAnnulus {d : ℤ} {c : Fin β.numClosed} {s : ℕ}
    (hs : ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (.inr c) =
      some s)
    (hs' : ((pairList ([] : CellList α β) r').filterMap CellItem.closedInIndex).lookup (.inr c) =
      some s)
    {keep : ℕ → Bool} {ρ : ℕ → ℕ}
    (hC : circleCorners (pairList ([] : CellList α β) r') s =
      ((circleCorners (pairList ([] : CellList α β) r) s).filter keep).map ρ)
    (hroom : ∀ x ∈ circleCorners (pairList ([] : CellList α β) r) s, keep x = true →
      hasCornerRoom (α := α) r' (ρ x) = true → hasCornerRoom (α := α) r x = true)
    {first : ℕ × Option L} {rest : List (ℕ × Option L)} {g g' : List (PairItem α β γ)}
    {R : ℤ × List (PairItem α β γ) → ℤ × List (PairItem α β γ) → Prop}
    {K : ℤ × List (PairItem α β γ) → Prop}
    (hR : ∀ blocks : List (ℕ × List (ℕ × Option L)),
      blocks.map Prod.fst = circleCorners (pairList ([] : CellList α β) r) s →
      (∀ z ∈ blocks.flatMap Prod.snd, z ∈ rest) →
      (∀ b ∈ blocks, b.2 ≠ [] →
        keep b.1 = true ∧ hasCornerRoom (α := α) r' (ρ b.1) = true ∧
          hasCornerRoom (α := α) r b.1 = true) →
      R (glueBlocks d c s first blocks g)
        (glueBlocks d c s first ((blocks.filter fun b => keep b.1).map (Prod.map ρ id)) g'))
    (hK : ∀ blocks : List (ℕ × List (ℕ × Option L)),
      blocks.map Prod.fst = circleCorners (pairList ([] : CellList α β) r) s →
      (∀ z ∈ blocks.flatMap Prod.snd, z ∈ rest) →
      (∀ b ∈ blocks, b.2 ≠ [] → hasCornerRoom (α := α) r b.1 = true) →
      (∃ b ∈ blocks, b.2 ≠ [] ∧ ¬(keep b.1 = true ∧ hasCornerRoom (α := α) r' (ρ b.1) = true)) →
      K (glueBlocks d c s first blocks g)) :
    Matched R K (insertAnnulus d (pairList ([] : CellList α β) r) c (first :: rest) g)
      (insertAnnulus d (pairList ([] : CellList α β) r') c (first :: rest) g') := by
  simp only [insertAnnulus, hs, hs', hC, List.map_map]
  set C := circleCorners (pairList ([] : CellList α β) r) s with hCdef
  have hfacts : ∀ p ∈ distributions (C.map fun x => hasCornerRoom (α := α) r x) rest,
      (C.zip p).map Prod.fst = C ∧ (∀ z ∈ (C.zip p).flatMap Prod.snd, z ∈ rest) ∧
        ∀ b ∈ C.zip p, b.2 ≠ [] → hasCornerRoom (α := α) r b.1 = true := fun p hp => by
    obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
    have hlen := length_of_mem_distributions hp
    rw [List.length_map] at hlen
    refine ⟨List.map_fst_zip hlen.ge, fun z hz => ?_, fun b hb hb' => by_contra fun hb'' => hb' ?_⟩
    · rwa [List.flatMap_def, List.map_snd_zip hlen.le, hflat] at hz
    · refine List.forall₂_zip hfit (a := hasCornerRoom (α := α) r b.1) ?_ (by simpa using hb'')
      rw [List.zip_map_left]
      exact List.mem_map.2 ⟨b, hb, rfl⟩
  refine (matched_distributions C (fun x => hasCornerRoom (α := α) r x)
    (fun x => hasCornerRoom (α := α) r' (ρ x)) keep hroom rest).map
    (fun p hp p' _ h => ?_) fun p hp h => ?_
  · obtain ⟨h₁, h₂, h₃⟩ := hfacts p hp
    have := hR (C.zip p) h₁ h₂ fun b hb hb' => ⟨(h.2 b hb hb').1, (h.2 b hb hb').2, h₃ b hb hb'⟩
    rw [← h.1, ← List.zip_map_left] at this
    exact this
  · obtain ⟨h₁, h₂, h₃⟩ := hfacts p hp
    exact hK (C.zip p) h₁ h₂ h₃ h

/-- **A step away from the absorbed part**: the insertions do not see it and the corners are
renamed along. -/
theorem glueBlocks_absorb {d : ℤ} {c : Fin β.numClosed} {s : ℕ} {first : ℕ × Option L}
    {σ σ' : ℕ → ℕ} {keep : ℕ → Bool} {ρ : ℕ → ℕ} {P D D' Q : List (PairItem α β γ)}
    (hD : itemsDegree d D' = itemsDegree d D)
    (hDc : ∀ y ∈ D ++ D', y.closedInIndex = none)
    {ok ok' : ℕ → Prop} (hPQ : ∀ y ∈ P ++ Q, ∀ z ∈ y.word, ok z.1)
    {blocks : List (ℕ × List (ℕ × Option L))}
    (hblock : ∀ z ∈ blocks.flatMap Prod.snd, ok z.1 ∧ σ z.1 = z.1)
    (hb : ∀ b ∈ blocks, b.2 ≠ [] → keep b.1 = true ∧ ρ b.1 = σ b.1 ∧
      (∃ y ∈ P ++ Q, b.1 ∈ y.word.map Prod.fst) ∧ (∀ y ∈ D, b.1 ∉ y.word.map Prod.fst) ∧
      (∀ y ∈ D', σ b.1 ∉ y.word.map Prod.fst) ∧ ∀ n, ok n → σ n = σ b.1 → n = b.1)
    {f f' : ℕ × Option L → ℕ × Option L}
    (hf : ∀ z, f z = match (cornerLabels first.2 blocks).lookup z.1 with
      | some l => (if z.1 = s then first.1 else z.1, l)
      | none => z)
    (hf' : ∀ z, f' z = match (cornerLabels first.2
        ((blocks.filter fun b => keep b.1).map (Prod.map ρ id))).lookup z.1 with
      | some l => (if z.1 = s then first.1 else z.1, l)
      | none => z)
    (hcompat : ∀ z : ℕ × Option L, ok z.1 →
      f' (Prod.map σ id z) = Prod.map σ' id (f z) ∧ ok' (f z).1) :
    ∃ e P' Q', glueBlocks d c s first blocks (P ++ D ++ Q) =
        (e, P' ++ D.map (CellItem.modifyWord (List.map f)) ++ Q') ∧
      glueBlocks d c s first ((blocks.filter fun b => keep b.1).map (Prod.map ρ id))
          (P.map (CellItem.modifyWord (List.map (Prod.map σ id))) ++ D' ++
            Q.map (CellItem.modifyWord (List.map (Prod.map σ id)))) =
        (e, P'.map (CellItem.modifyWord (List.map (Prod.map σ' id))) ++
          D'.map (CellItem.modifyWord (List.map f')) ++
            Q'.map (CellItem.modifyWord (List.map (Prod.map σ' id)))) ∧
      ∀ y ∈ P' ++ Q', ∀ z ∈ y.word, ok' z.1 := by
  set F : PairItem α β γ → PairItem α β γ := CellItem.modifyWord (List.map (Prod.map σ id))
    with hF
  have hfold : ∀ bs : List (ℕ × List (ℕ × Option L)), (∀ b ∈ bs, b ∈ blocks) →
      ∃ e P' Q', bs.foldr
          (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
            (0, P ++ D ++ Q) = (e, P' ++ D ++ Q') ∧
        ((bs.filter fun b => keep b.1).map (Prod.map ρ id)).foldr
          (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
            (0, P.map F ++ D' ++ Q.map F) = (e, P'.map F ++ D' ++ Q'.map F) ∧
        ((P' ++ Q').flatMap fun y => y.word.map Prod.fst).Perm
          ((bs.flatMap Prod.snd).map Prod.fst ++
            (P ++ Q).flatMap fun y => y.word.map Prod.fst) := by
    intro bs hbs
    induction bs with
    | nil => exact ⟨0, P, Q, rfl, rfl, List.Perm.refl _⟩
    | cons b bs ih =>
      obtain ⟨e, P', Q', e₁, e₂, hp⟩ := ih fun a ha => hbs a (List.mem_cons_of_mem _ ha)
      have hbmem := hbs b List.mem_cons_self
      by_cases hb0 : b.2 = []
      · refine ⟨e, P', Q', ?_, ?_, by simpa [hb0] using hp⟩
        · rw [List.foldr_cons, e₁]
          simp [hb0, insertAfter_nil]
        · cases hk : keep b.1
          · rw [List.filter_cons_of_neg (by simp [hk]), e₂]
          · rw [List.filter_cons_of_pos (by simp [hk]), List.map_cons, List.foldr_cons, e₂]
            simp [hb0, insertAfter_nil]
      obtain ⟨hk, hρ, ⟨y, hy, hby⟩, hbD, hbD', hσ⟩ := hb b hbmem hb0
      have hok : ∀ v ∈ P' ++ Q', ∀ z ∈ v.word, ok z.1 := fun v hv z hz => by
        have := hp.subset (List.mem_flatMap.2 ⟨v, hv, List.mem_map_of_mem hz⟩)
        rcases List.mem_append.1 this with h | h
        · obtain ⟨z', hz', e⟩ := List.mem_map.1 h
          obtain ⟨a, ha, hza⟩ := List.mem_flatMap.1 hz'
          exact e ▸ (hblock z' (List.mem_flatMap.2
            ⟨a, hbs a (List.mem_cons_of_mem _ ha), hza⟩)).1
        · obtain ⟨v', hv', h⟩ := List.mem_flatMap.1 h
          obtain ⟨z', hz', e⟩ := List.mem_map.1 h
          exact e ▸ hPQ v' hv' z' hz'
      have hex : ∃ v ∈ P' ++ Q', b.1 ∈ v.word.map Prod.fst := List.mem_flatMap.1
        (hp.symm.subset (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, hby⟩)))
      obtain ⟨e', P'', Q'', k₁, k₂, hp'⟩ := exists_insertAfter_absorb d (σ := σ) (B := b.2)
        (fun z hz => (hblock z (List.mem_flatMap.2 ⟨b, hbmem, hz⟩)).2) hD hex hbD hbD'
        fun v hv z hz h => hσ z.1 (hok v hv z hz) h
      refine ⟨e + e', P'', Q'', ?_, ?_, hp'.trans ((hp.append_left _).trans (by simp))⟩
      · rw [List.foldr_cons, e₁]
        simp only [k₁]
      · rw [List.filter_cons_of_pos (by simp [hk]), List.map_cons, List.foldr_cons, e₂]
        simp only [Prod.map_fst, Prod.map_snd, id_eq, hρ, hF, k₂]
  obtain ⟨e, P', Q', e₁, e₂, hp⟩ := hfold blocks fun _ h => h
  have hok : ∀ v ∈ P' ++ Q', ∀ z ∈ v.word, ok z.1 := fun v hv z hz => by
    have := hp.subset (List.mem_flatMap.2 ⟨v, hv, List.mem_map_of_mem hz⟩)
    rcases List.mem_append.1 this with h | h
    · obtain ⟨z', hz', e⟩ := List.mem_map.1 h
      exact e ▸ (hblock z' hz').1
    · obtain ⟨v', hv', h⟩ := List.mem_flatMap.1 h
      obtain ⟨z', hz', e⟩ := List.mem_map.1 h
      exact e ▸ hPQ v' hv' z' hz'
  set keepC : PairItem α β γ → Bool :=
    fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c) with hkeepC
  refine ⟨e, (P'.filter keepC).map (CellItem.modifyWord (List.map f)),
    (Q'.filter keepC).map (CellItem.modifyWord (List.map f)), ?_, ?_, fun v hv z hz => ?_⟩
  · rw [glueBlocks]
    simp only [e₁, ← hkeepC, List.filter_append, List.map_append, ← funext hf]
    rw [List.filter_eq_self.2 (show ∀ v ∈ D, keepC v = true from fun v hv => by
      simp [hkeepC, hDc v (List.mem_append_left _ hv)]; rfl)]
  · rw [glueBlocks]
    simp only [e₂, ← hkeepC, List.filter_append, List.map_append, ← funext hf']
    rw [List.filter_eq_self.2 (show ∀ v ∈ D', keepC v = true from fun v hv => by
      simp [hkeepC, hDc v (List.mem_append_right _ hv)]; rfl)]
    have key : ∀ g : List (PairItem α β γ), (∀ v ∈ g, ∀ z ∈ v.word, ok z.1) →
        ((g.map F).filter keepC).map (CellItem.modifyWord (List.map f')) =
          ((g.filter keepC).map (CellItem.modifyWord (List.map f))).map
            (CellItem.modifyWord (List.map (Prod.map σ' id))) := fun g hg => by
      rw [List.filter_map, show keepC ∘ F = keepC from funext fun v => by
        cases v <;> rfl, List.map_map, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      have h := fun z hz => (hcompat z (hg v (List.mem_filter.1 hv).1 z hz)).1
      cases v <;> simp only [Function.comp_apply, hF, CellItem.modifyWord, List.map_map] <;>
        congr 1 <;> exact List.map_congr_left h
    rw [key _ fun v hv => hok v (List.mem_append_left _ hv),
      key _ fun v hv => hok v (List.mem_append_right _ hv)]
  · rw [← List.map_append, ← List.filter_append] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
    cases v₀ <;> simp only [CellItem.modifyWord, CellItem.word, List.not_mem_nil] at hz <;>
    · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
      exact (hcompat z₀ (hok _ (List.mem_filter.1 hv₀).1 z₀ hz₀)).2

/-- **The terms on the side of the second cell** are matched if those of each step are. -/
theorem matched_glueRight {d : ℤ} {V : Fin β.numClosed → List (ℕ × Option L)}
    {Pair : List (Fin β.numClosed) → List (PairItem α β γ) → List (PairItem α β γ) → Prop}
    {Kill : List (PairItem α β γ) → Prop}
    (hdeg : ∀ cs g g', Pair cs g g' → itemsDegree d g' = itemsDegree d g)
    (hstep : ∀ c cs g g', c ∉ cs → Pair (c :: cs) g g' →
      Matched (fun u u' => u.1 = u'.1 ∧ Pair cs u.2 u'.2) (fun u => Kill u.2)
        (insertAnnulus d (pairList ([] : CellList α β) r) c (V c) g)
        (insertAnnulus d (pairList ([] : CellList α β) r') c (V c) g'))
    (hkill : ∀ c g, Kill g →
      ∀ u ∈ insertAnnulus d (pairList ([] : CellList α β) r) c (V c) g, Kill u.2)
    {cs : List (Fin β.numClosed)} (hcs : cs.Nodup)
    (h₀ : Pair cs (joinOpen (pairList ([] : CellList α β) r))
      (joinOpen (pairList ([] : CellList α β) r'))) :
    Matched (fun t t' => t.1 = t'.1 ∧ Pair [] t.2 t'.2) (fun t => Kill t.2)
      (glueRight (α := α) d r V cs) (glueRight (α := α) d r' V cs) := by
  have key : ∀ (cs : List (Fin β.numClosed)) (ts ts' : List (ℤ × List (PairItem α β γ))),
      cs.Nodup → Matched (fun t t' => t.1 = t'.1 ∧ Pair cs t.2 t'.2) (fun t => Kill t.2) ts ts' →
        Matched (fun t t' => t.1 = t'.1 ∧ Pair [] t.2 t'.2) (fun t => Kill t.2)
          (cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts)
          (cs.foldl (fun ts c => ts.flatMap (rightStep d r' V c)) ts') := by
    intro cs
    induction cs with
    | nil => exact fun ts ts' _ h => h
    | cons c cs ih =>
      intro ts ts' hn h
      rw [List.nodup_cons] at hn
      refine ih _ _ hn.2 (h.flatMap (fun t _ t' _ ht => ?_) fun t _ ht u hu => ?_)
      · refine (hstep c cs _ _ hn.1 ht.2).map (fun u _ u' _ hu => ⟨?_, hu.2⟩) fun u _ hu => hu
        rw [hdeg _ _ _ ht.2, ht.1, hu.1]
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        exact hkill c _ ht v hv
  exact key cs _ _ hcs (.pair ⟨rfl, h₀⟩ .nil)

variable {K : Type w} [CommRing K] {d : ℤ}

/-- **The composites agree** if their terms are matched with equal chains and the others
vanish. -/
theorem glueSum_eq_of_matched {l : CellList α β} (hl : l.IsNodal) (hr : r.IsNodal)
    (hr' : r'.IsNodal) (hslot : inSlot r' = inSlot r)
    (h : Matched (fun t t' => t.1 = t'.1 ∧
        chainClass K d
            (t.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ) =
          chainClass K d (t'.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r))))
      (fun t => chainClass K d
        (t.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ) = 0)
      (glueRight d r (pairWord l) (List.finRange β.numClosed))
      (glueRight d r' (pairWord l) (List.finRange β.numClosed))) :
    glueSum K d l r = glueSum K d l r' := by
  rw [glueSum_eq K d hl hr, glueSum_eq K d hl hr', hslot]
  congr 1
  generalize glueRight d r (pairWord l) (List.finRange β.numClosed) = ts at h
  generalize glueRight d r' (pairWord l) (List.finRange β.numClosed) = ts' at h
  induction h with
  | nil => rfl
  | pair h _ ih => rw [signedSum_cons, signedSum_cons, ih, h.1, h.2]
  | skip h _ ih =>
    rw [signedSum_cons, ih, h]
    rw [smul_zero (M := K) (A := SurfaceChains K d α γ)]
    exact zero_add _

end CellList

end ChainFactorization
