/-
Reordering lists of items, and insertions.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface
import Mathlib.Algebra.Ring.Parity

/-!
# Reordering and insertions

Exchanges of neighbours, rotations of discs and reversals of edges, with their exponents, are
carried along by insertions: the exponents of the two insertions make up the difference.

* `ChainFactorization.ReorderRel`: the moves and their composites.
* `ChainFactorization.ReorderRel.insertAfter`: an insertion carries a move along.
* `ChainFactorization.ReorderRel.insertAnnulus`: so does gluing a closed boundary.
-/

universe u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

/-- A component with room gains a block of markers in degree. -/
theorem degree_modifyWord_split (d : ℤ) {y : CellItem L W CI OI OO} (hy : y.isStable = true)
    {a c : List (ℕ × Option L)} {z : ℕ × Option L} (hw : y.word = a ++ z :: c)
    (B : List (ℕ × Option L)) :
    (y.modifyWord fun _ => a ++ z :: (B ++ c)).degree d = y.degree d + B.length := by
  cases y <;> simp [CellItem.isStable] at hy <;> simp [CellItem.word] at hw <;> subst hw <;>
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.modifyWord] at hy ⊢
  · omega
  · ring

/-- Two lists differ by exchanges of neighbours, rotations of discs and reversals of edges, the
exponent being `k`. -/
inductive ReorderRel (d : ℤ) :
    List (CellItem L W CI OI OO) → ℤ → List (CellItem L W CI OI OO) → Prop
  | refl (g) : ReorderRel d g 0 g
  | swap (pre post) (x y) : ReorderRel d (pre ++ x :: y :: post) (x.degree d * y.degree d)
      (pre ++ y :: x :: post)
  | turn (pre post) (h : ℕ × Option L) (t : List (ℕ × Option L)) :
      ReorderRel d (pre ++ .disc (h :: t) :: post) (((h :: t).length - 3 : ℕ) : ℤ)
        (pre ++ .disc (t ++ [h]) :: post)
  | flip (pre post) (a b : ℕ) : ReorderRel d (pre ++ .edge a b :: post) d (pre ++ .edge b a :: post)
  | trans {g g' g'' : List (CellItem L W CI OI OO)} {k k' : ℤ} :
      ReorderRel d g k g' → ReorderRel d g' k' g'' → ReorderRel d g (k + k') g''

namespace ReorderRel

variable {d k : ℤ} {g g' : List (CellItem L W CI OI OO)}

/-- A reordering keeps the slots. -/
theorem slots_perm (h : ReorderRel d g k g') :
    (g.flatMap fun y => y.word.map Prod.fst).Perm (g'.flatMap fun y => y.word.map Prod.fst) := by
  induction h with
  | refl g => exact .refl _
  | swap pre post x y => exact ((List.Perm.swap y x post).flatMap_right _ |>.append_left _
      |> fun h => by simpa only [List.flatMap_append] using h)
  | turn pre post h t =>
    simp only [List.flatMap_append, List.flatMap_cons, CellItem.word]
    exact (((List.perm_append_singleton h t).map _).symm.append_right _).append_left _
  | flip pre post a b => simp [CellItem.word]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A reordering keeps the degree. -/
theorem itemsDegree_eq (h : ReorderRel d g k g') : itemsDegree d g = itemsDegree d g' := by
  induction h with
  | refl g => rfl
  | swap pre post x y => simp [itemsDegree]; ring
  | turn pre post h t =>
    simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | flip pre post a b =>
    simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A reordering keeps stable slots. -/
theorem isStableSlot (h : ReorderRel d g k g') {x : ℕ} (hx : IsStableSlot g x) :
    IsStableSlot g' x := by
  induction h with
  | refl g => exact hx
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hx)
  | swap pre post a b =>
    have hm : ∀ z, z ∈ pre ++ b :: a :: post ↔ z ∈ pre ++ a :: b :: post := fun z =>
      ((List.Perm.swap a b post).append_left pre).mem_iff
    obtain ⟨⟨z, hz, hxz⟩, hst⟩ := hx
    exact ⟨⟨z, (hm z).2 hz, hxz⟩, fun z hz => hst z ((hm z).1 hz)⟩
  | turn pre post a t =>
    obtain ⟨⟨z, hz, hxz⟩, hst⟩ := hx
    simp only [IsStableSlot, List.mem_append, List.mem_cons] at hz hst ⊢
    have hw : ∀ u : ℕ, u ∈ (t ++ [a]).map Prod.fst ↔ u ∈ (a :: t).map Prod.fst := fun u =>
      ((List.perm_append_singleton a t).map _).mem_iff
    refine ⟨?_, fun z hz hxz => ?_⟩
    · rcases hz with hz | rfl | hz
      exacts [⟨z, .inl hz, hxz⟩, ⟨_, .inr (.inl rfl), (hw x).2 hxz⟩, ⟨z, .inr (.inr hz), hxz⟩]
    · rcases hz with hz | rfl | hz
      exacts [hst z (.inl hz) hxz,
        by simpa [CellItem.isStable] using hst (.disc (a :: t)) (.inr (.inl rfl)) ((hw x).1 hxz),
        hst z (.inr (.inr hz)) hxz]
  | flip pre post a b =>
    obtain ⟨⟨z, hz, hxz⟩, hst⟩ := hx
    simp only [IsStableSlot, List.mem_append, List.mem_cons] at hz hst ⊢
    refine ⟨?_, fun z hz hxz => ?_⟩
    · rcases hz with hz | rfl | hz
      exacts [⟨z, .inl hz, hxz⟩, by simp [CellItem.word] at hxz, ⟨z, .inr (.inr hz), hxz⟩]
    · rcases hz with hz | rfl | hz
      exacts [hst z (.inl hz) hxz, by simp [CellItem.word] at hxz, hst z (.inr (.inr hz)) hxz]

/-- A block of slots of a disc goes to its end. -/
theorem turn_block (pre post : List (CellItem L W CI OI OO)) (p q : List (ℕ × Option L)) :
    ReorderRel d (pre ++ .disc (p ++ q) :: post)
      ((p.length : ℤ) * (((p ++ q).length - 3 : ℕ) : ℤ)) (pre ++ .disc (q ++ p) :: post) := by
  induction p generalizing q with
  | nil => simpa using refl _
  | cons a p ih =>
    have hk : ((a :: p).length : ℤ) * (((a :: p ++ q).length - 3 : ℕ) : ℤ) =
        ((((a :: (p ++ q)).length - 3 : ℕ)) : ℤ) +
          (p.length : ℤ) * (((p ++ (q ++ [a])).length - 3 : ℕ) : ℤ) := by
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
        Nat.zero_add]
      rw [show p.length + (q.length + 1) - 3 = p.length + q.length + 1 - 3 by omega]
      push_cast
      ring
    rw [hk, show q ++ a :: p = q ++ [a] ++ p by simp, List.cons_append]
    exact (turn pre post a (p ++ q)).trans (by simpa using ih (q ++ [a]))

/-- A map of items that keeps discs, edges and degrees carries a reordering along. -/
theorem map {W' CI' OI' OO' : Type} (h : ReorderRel d g k g')
    (φ : CellItem L W CI OI OO → CellItem L W' CI' OI' OO') (F : ℕ × Option L → ℕ × Option L)
    (f : ℕ → ℕ) (hdeg : ∀ x, (φ x).degree d = x.degree d)
    (hdisc : ∀ w, φ (.disc w) = .disc (w.map F))
    (hedge : ∀ a b, φ (.edge a b) = .edge (f a) (f b)) :
    ReorderRel d (g.map φ) k (g'.map φ) := by
  induction h with
  | refl g => exact .refl _
  | swap pre post x y =>
    simp only [List.map_append, List.map_cons]
    convert swap (d := d) _ _ (φ x) (φ y) using 1
    rw [hdeg, hdeg]
  | turn pre post a t =>
    simp only [List.map_append, List.map_cons, hdisc, List.map_nil]
    simpa using turn (d := d) (pre.map φ) (post.map φ) (F a) (t.map F)
  | flip pre post a b =>
    simp only [List.map_append, List.map_cons, hedge]
    exact .flip _ _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Leaving out items of degree zero carries a reordering along. -/
theorem filter (h : ReorderRel d g k g') {p : CellItem L W CI OI OO → Bool}
    (hdeg : ∀ y, p y = false → y.degree d = 0) (hdisc : ∀ w, p (.disc w) = true)
    (hedge : ∀ a b, p (.edge a b) = true) : ReorderRel d (g.filter p) k (g'.filter p) := by
  induction h with
  | refl g => exact .refl _
  | swap pre post x y =>
    simp only [List.filter_append, List.filter_cons]
    cases hx : p x <;> cases hy : p y <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [hdeg x hx, zero_mul]; exact .refl _
    · rw [hdeg x hx, zero_mul]; exact .refl _
    · rw [hdeg y hy, mul_zero]; exact .refl _
    · exact .swap _ _ _ _
  | turn pre post a t =>
    simp only [List.filter_append, List.filter_cons, hdisc, ↓reduceIte]
    exact .turn _ _ _ _
  | flip pre post a b =>
    simp only [List.filter_append, List.filter_cons, hedge, ↓reduceIte]
    exact .flip _ _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Where an insertion in a list takes place, seen from a part in front. -/
private theorem insertAfter_pre {x : ℕ} (B : List (ℕ × Option L))
    (pre : List (CellItem L W CI OI OO)) :
    (∃ e pre', ∀ Y, ChainFactorization.insertAfter d x B (pre ++ Y) = (e, pre' ++ Y)) ∨
      ((∀ z ∈ pre, x ∉ z.word.map Prod.fst) ∧ ∀ Y,
        ChainFactorization.insertAfter d x B (pre ++ Y) =
          ((B.length : ℤ) * itemsDegree d pre + (ChainFactorization.insertAfter d x B Y).1,
            pre ++ (ChainFactorization.insertAfter d x B Y).2)) := by
  by_cases h : ∃ z ∈ pre, x ∈ z.word.map Prod.fst
  · exact .inl ⟨_, _, fun Y => insertAfter_append_left d B h⟩
  · have h' : ∀ z ∈ pre, x ∉ z.word.map Prod.fst := fun z hz hx => h ⟨z, hz, hx⟩
    exact .inr ⟨h', fun Y => insertAfter_append_right d B h'⟩

/-- An insertion carries an exchange along. -/
private theorem insertAfter_swap {x : ℕ} (B : List (ℕ × Option L))
    (pre post : List (CellItem L W CI OI OO)) (u v : CellItem L W CI OI OO)
    (hc : ((pre ++ u :: v :: post).flatMap fun y => y.word.map Prod.fst).count x ≤ 1)
    (hx : IsStableSlot (pre ++ u :: v :: post) x) :
    ∃ k', ReorderRel d (ChainFactorization.insertAfter d x B (pre ++ u :: v :: post)).2 k'
        (ChainFactorization.insertAfter d x B (pre ++ v :: u :: post)).2 ∧
      Even ((ChainFactorization.insertAfter d x B (pre ++ u :: v :: post)).1 +
        (ChainFactorization.insertAfter d x B (pre ++ v :: u :: post)).1 +
          u.degree d * v.degree d + k') := by
  rcases insertAfter_pre (d := d) (x := x) B pre with ⟨e, pre', h⟩ | ⟨-, h⟩
  · rw [h, h]
    exact ⟨_, .swap pre' post u v, e + u.degree d * v.degree d, by ring⟩
  rw [h, h]
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hc
  by_cases hu : x ∈ u.word.map Prod.fst
  · have hv : x ∉ v.word.map Prod.fst := fun hv => by
      have := List.count_pos_iff.2 hu
      have := List.count_pos_iff.2 hv
      omega
    obtain ⟨a, l, c, hw, ha⟩ := exists_split hu
    rw [insertAfter_cons_split d B _ hw ha, insertAfter_cons_of_notMem d B _ hv,
      insertAfter_cons_split d B _ hw ha]
    refine ⟨_, .swap pre post _ v, ?_⟩
    rw [degree_modifyWord_split d (hx.2 u (by simp) hu) hw]
    exact ⟨(B.length : ℤ) * itemsDegree d pre + B.length * (a.length + 1) +
      B.length * v.degree d + u.degree d * v.degree d, by ring⟩
  by_cases hv : x ∈ v.word.map Prod.fst
  · obtain ⟨a, l, c, hw, ha⟩ := exists_split hv
    rw [insertAfter_cons_of_notMem d B _ hu, insertAfter_cons_split d B _ hw ha,
      insertAfter_cons_split d B _ hw ha]
    refine ⟨_, .swap pre post u _, ?_⟩
    rw [degree_modifyWord_split d (hx.2 v (by simp) hv) hw]
    exact ⟨(B.length : ℤ) * itemsDegree d pre + B.length * (a.length + 1) +
      B.length * u.degree d + u.degree d * v.degree d, by ring⟩
  · rw [insertAfter_cons_of_notMem d B _ hu, insertAfter_cons_of_notMem d B _ hv,
      insertAfter_cons_of_notMem d B _ hv, insertAfter_cons_of_notMem d B _ hu]
    exact ⟨_, .swap pre _ u v, (B.length : ℤ) * itemsDegree d pre +
      B.length * (u.degree d + v.degree d) + (ChainFactorization.insertAfter d x B post).1 +
        u.degree d * v.degree d, by ring⟩

/-- An insertion carries a rotation along. -/
private theorem insertAfter_turn {x : ℕ} (B : List (ℕ × Option L))
    (pre post : List (CellItem L W CI OI OO)) (z : ℕ × Option L) (t : List (ℕ × Option L))
    (hc : ((pre ++ .disc (z :: t) :: post).flatMap fun y => y.word.map Prod.fst).count x ≤ 1)
    (hx : IsStableSlot (pre ++ .disc (z :: t) :: post) x) :
    ∃ k', ReorderRel d (ChainFactorization.insertAfter d x B (pre ++ .disc (z :: t) :: post)).2 k'
        (ChainFactorization.insertAfter d x B (pre ++ .disc (t ++ [z]) :: post)).2 ∧
      Even ((ChainFactorization.insertAfter d x B (pre ++ .disc (z :: t) :: post)).1 +
        (ChainFactorization.insertAfter d x B (pre ++ .disc (t ++ [z]) :: post)).1 +
          (((z :: t).length - 3 : ℕ) : ℤ) + k') := by
  rcases insertAfter_pre (d := d) (x := x) B pre with ⟨e, pre', h⟩ | ⟨-, h⟩
  · rw [h, h]
    exact ⟨_, .turn pre' post z t, e + (((z :: t).length - 3 : ℕ) : ℤ), by ring⟩
  rw [h, h]
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append, CellItem.word,
    List.map_cons] at hc
  by_cases hz : z.1 = x
  · have h3 : 3 ≤ (z :: t).length := by
      simpa [CellItem.isStable] using hx.2 (.disc (z :: t)) (by simp) (by simp [CellItem.word, hz])
    have ht : x ∉ t.map Prod.fst := fun ht => by
      rw [hz, List.count_cons_self] at hc
      have := List.count_pos_iff.2 ht
      omega
    obtain ⟨z₁, l⟩ := z
    subst hz
    rw [insertAfter_cons_split d B post (a := []) (c := t) (l := l) rfl (by simp),
      insertAfter_cons_split d B post (a := t) (c := []) (l := l) rfl ht]
    refine ⟨((((z₁, l) :: B).length : ℕ) : ℤ) * (((((z₁, l) :: B) ++ t).length - 3 : ℕ) : ℤ),
      by simpa [CellItem.modifyWord] using turn_block pre post ((z₁, l) :: B) t, ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self (B.length : ℤ)
    simp only [List.length_cons, List.length_append, List.length_nil] at hm ⊢
    rw [show B.length + 1 + t.length - 3 = B.length + m by omega,
      show t.length + 1 - 3 = m by omega, show t.length = m + 2 by omega]
    push_cast
    exact ⟨(B.length : ℤ) * itemsDegree d pre + (B.length : ℤ) * m + 2 * B.length + m + j, by
      linear_combination hj⟩
  by_cases ht : x ∈ t.map Prod.fst
  · obtain ⟨a, l, c, rfl, ha⟩ := exists_split ht
    have h3 : 3 ≤ (z :: (a ++ (x, l) :: c)).length := by
      simpa [CellItem.isStable] using hx.2 (.disc (z :: (a ++ (x, l) :: c))) (by simp)
        (by simp [CellItem.word])
    rw [insertAfter_cons_split d B post (a := z :: a) (c := c) (l := l) rfl
        (by rw [List.map_cons, List.mem_cons, not_or]; exact ⟨Ne.symm hz, ha⟩),
      insertAfter_cons_split d B post (a := a) (c := c ++ [z]) (l := l)
        (by simp [CellItem.word]) ha]
    refine ⟨(((z :: (a ++ (x, l) :: (B ++ c))).length - 3 : ℕ) : ℤ),
      by simpa [CellItem.modifyWord] using turn pre post z (a ++ (x, l) :: (B ++ c)), ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h3
    simp only [List.length_cons, List.length_append] at hm ⊢
    rw [show a.length + (B.length + c.length + 1) + 1 - 3 = B.length + m by omega,
      show a.length + (c.length + 1) + 1 - 3 = m by omega]
    push_cast
    exact ⟨(B.length : ℤ) * itemsDegree d pre + (B.length : ℤ) * a.length + 2 * B.length + m, by
      ring⟩
  · rw [insertAfter_cons_of_notMem d B _ (by
        rw [CellItem.word, List.map_cons, List.mem_cons, not_or]; exact ⟨Ne.symm hz, ht⟩),
      insertAfter_cons_of_notMem d B _ (by
        rw [CellItem.word, List.map_append, List.mem_append, not_or]
        exact ⟨ht, by simpa using Ne.symm hz⟩)]
    refine ⟨_, .turn pre _ z t, (B.length : ℤ) * itemsDegree d pre +
      B.length * (CellItem.disc (z :: t) : CellItem L W CI OI OO).degree d +
        (ChainFactorization.insertAfter d x B post).1 + (((z :: t).length - 3 : ℕ) : ℤ), ?_⟩
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    ring

/-- **An insertion after a slot that occurs once carries a reordering along.** -/
theorem insertAfter (h : ReorderRel d g k g') {x : ℕ} (B : List (ℕ × Option L))
    (hc : (g.flatMap fun y => y.word.map Prod.fst).count x ≤ 1) (hx : IsStableSlot g x) :
    ∃ k', ReorderRel d (ChainFactorization.insertAfter d x B g).2 k'
        (ChainFactorization.insertAfter d x B g').2 ∧
      Even ((ChainFactorization.insertAfter d x B g).1 +
        (ChainFactorization.insertAfter d x B g').1 + k + k') := by
  induction h with
  | refl g => exact ⟨0, .refl _, (ChainFactorization.insertAfter d x B g).1, by ring⟩
  | swap pre post u v => exact insertAfter_swap B pre post u v hc hx
  | turn pre post z t => exact insertAfter_turn B pre post z t hc hx
  | flip pre post a b =>
    rcases insertAfter_pre (d := d) (x := x) B pre with ⟨e, pre', h⟩ | ⟨-, h⟩
    · rw [h, h]
      exact ⟨_, .flip pre' post a b, e + d, by ring⟩
    · rw [h, h, insertAfter_cons_of_notMem d B _ (by simp [CellItem.word]),
        insertAfter_cons_of_notMem d B _ (by simp [CellItem.word])]
      refine ⟨_, .flip pre _ a b, (B.length : ℤ) * itemsDegree d pre - B.length * d +
        (ChainFactorization.insertAfter d x B post).1 + d, ?_⟩
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
      ring
  | @trans g₁ g₂ g₃ k₁ k₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨k₁', r₁, j₁, e₁⟩ := ih₁ hc hx
    obtain ⟨k₂', r₂, j₂, e₂⟩ := ih₂ (h₁.slots_perm.count_eq x ▸ hc) (h₁.isStableSlot hx)
    exact ⟨_, r₁.trans r₂, j₁ + j₂ - (ChainFactorization.insertAfter d x B g₂).1,
      by linear_combination e₁ + e₂⟩

/-- A family of insertions carries a reordering along. -/
theorem foldr_insertAfter (h : ReorderRel d g k g') (blocks : List (ℕ × List (ℕ × Option L)))
    (hb : ∀ b ∈ blocks, b.2 = [] ∨ IsStableSlot g b.1)
    (hc : ∀ b ∈ blocks, (g.flatMap fun y => y.word.map Prod.fst).count b.1 ≤ 1)
    (hk : ∀ b ∈ blocks, b.1 ∉ (blocks.flatMap Prod.snd).map Prod.fst) :
    ∃ k', ReorderRel d
        (blocks.foldr (fun b acc => let r := ChainFactorization.insertAfter d b.1 b.2 acc.2;
          (acc.1 + r.1, r.2)) (0, g)).2 k'
        (blocks.foldr (fun b acc => let r := ChainFactorization.insertAfter d b.1 b.2 acc.2;
          (acc.1 + r.1, r.2)) (0, g')).2 ∧
      Even ((blocks.foldr (fun b acc => let r := ChainFactorization.insertAfter d b.1 b.2 acc.2;
          (acc.1 + r.1, r.2)) (0, g)).1 +
        (blocks.foldr (fun b acc => let r := ChainFactorization.insertAfter d b.1 b.2 acc.2;
          (acc.1 + r.1, r.2)) (0, g')).1 + k + k') := by
  induction blocks with
  | nil => exact ⟨k, h, k, by simp⟩
  | cons b blocks ih =>
    have hb' := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have hk' : ∀ c ∈ blocks, c.1 ∉ (blocks.flatMap Prod.snd).map Prod.fst := fun c hc hm =>
      hk c (List.mem_cons_of_mem _ hc) (by
        rw [List.flatMap_cons, List.map_append]; exact List.mem_append_right _ hm)
    obtain ⟨k₁, r₁, j₁, e₁⟩ := ih hb' (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) hk'
    simp only [List.foldr_cons]
    rcases hb b List.mem_cons_self with h₀ | h₀
    · simp only [h₀, insertAfter_nil, add_zero]
      exact ⟨k₁, r₁, j₁, e₁⟩
    · have hcount : ((blocks.foldr
          (fun b acc => let r := ChainFactorization.insertAfter d b.1 b.2 acc.2;
            (acc.1 + r.1, r.2)) (0, g)).2.flatMap fun y => y.word.map Prod.fst).count b.1 ≤ 1 := by
        rw [(slots_foldr_insertAfter d blocks 0 hb').count_eq, List.count_append,
          List.count_eq_zero.2 fun hm => hk b List.mem_cons_self (by
            rw [List.flatMap_cons, List.map_append]; exact List.mem_append_right _ hm),
          Nat.zero_add]
        exact hc b List.mem_cons_self
      obtain ⟨k₂, r₂, j₂, e₂⟩ := r₁.insertAfter b.2 hcount
        ((degree_foldr_insertAfter d blocks 0 hb').2 _ h₀)
      exact ⟨k₂, r₂, j₁ + j₂ - k₁, by linear_combination e₁ + e₂⟩

/-- A reordering keeps the ends. -/
theorem ends_perm (h : ReorderRel d g k g') :
    (g.flatMap CellItem.ends).Perm (g'.flatMap CellItem.ends) := by
  induction h with
  | refl g => exact .refl _
  | swap pre post x y => exact ((List.Perm.swap y x post).append_left pre).flatMap_right _
  | turn pre post h t => simp [CellItem.ends]
  | flip pre post a b =>
    simp only [List.flatMap_append, List.flatMap_cons, CellItem.ends]
    exact ((List.Perm.swap b a []).append_right _).append_left _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A reordering keeps the next slots. -/
theorem nextSlot_eq (h : ReorderRel d g k g') (hn : (CellItem.itemSlots g).Nodup) :
    CellItem.nextSlot g' = CellItem.nextSlot g := by
  induction h with
  | refl g => rfl
  | swap pre post x y =>
    rw [CellItem.nextSlot_eq, CellItem.nextSlot_eq]
    exact (prod_formPerm_perm (((List.Perm.swap y x post).append_left pre).map _)
      (CellItem.itemSlots_eq_flatten (g := pre ++ x :: y :: post) ▸ hn)).symm
  | turn pre post h t =>
    rw [CellItem.nextSlot_eq, CellItem.nextSlot_eq]
    simp only [List.map_append, List.map_cons, CellItem.word]
    have hn' : (h.1 :: t.map Prod.fst).Nodup := by
      refine List.Nodup.sublist ?_ hn
      simp [CellItem.itemSlots, CellItem.word]
    simpa using prod_formPerm_rotate (pre.map fun x => x.word.map Prod.fst)
      (post.map fun x => x.word.map Prod.fst) h.1 (t.map Prod.fst) hn'
  | flip pre post a b => simp [CellItem.nextSlot, CellItem.word]
  | @trans g₁ g₂ g₃ k₁ k₂ h₁ h₂ ih₁ ih₂ =>
    have hn₂ : (CellItem.itemSlots g₂).Nodup := by
      rw [CellItem.itemSlots, List.map_flatMap] at hn ⊢
      exact h₁.slots_perm.nodup_iff.1 hn
    rw [ih₂ hn₂, ih₁ hn]

/-- A reordering keeps the other ends. -/
theorem oppositeEnd_eq (h : ReorderRel d g k g') (hn : (g.flatMap CellItem.ends).Nodup) :
    CellItem.oppositeEnd g' = CellItem.oppositeEnd g := by
  induction h with
  | refl g => rfl
  | swap pre post x y =>
    rw [CellItem.oppositeEnd_eq, CellItem.oppositeEnd_eq]
    exact (prod_formPerm_perm (((List.Perm.swap y x post).append_left pre).map _)
      (by rwa [← List.flatMap_def])).symm
  | turn pre post h t => simp [CellItem.oppositeEnd, CellItem.flip]
  | flip pre post a b => simp [CellItem.oppositeEnd, CellItem.flip, Equiv.swap_comm a b]
  | trans h₁ h₂ ih₁ ih₂ => rw [ih₂ (h₁.ends_perm.nodup_iff.1 hn), ih₁ hn]

/-- A reordering keeps the items other than discs and edges. -/
theorem filterMap_perm (h : ReorderRel d g k g') {A : Type*} (φ : CellItem L W CI OI OO → Option A)
    (hdisc : ∀ w, φ (.disc w) = none) (hedge : ∀ a b, φ (.edge a b) = none) :
    (g.filterMap φ).Perm (g'.filterMap φ) := by
  induction h with
  | refl g => exact .refl _
  | swap pre post x y => exact ((List.Perm.swap y x post).append_left pre).filterMap _
  | turn pre post h t => simp [hdisc]
  | flip pre post a b => simp [hedge]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A reordering keeps the slots on components with room. -/
theorem any_isStable_eq (h : ReorderRel d g k g') (u : ℕ) :
    (g'.any fun y => y.isStable && y.word.any fun z => z.1 = u) =
      g.any fun y => y.isStable && y.word.any fun z => z.1 = u := by
  induction h with
  | refl g => rfl
  | swap pre post x y => exact (((List.Perm.swap y x post).append_left pre).any_eq).symm
  | turn pre post h t =>
    rw [List.any_append, List.any_append, List.any_cons, List.any_cons]
    congr 2
    refine congrArg₂ (· && ·) (by simp [CellItem.isStable]) ?_
    simp only [CellItem.word]
    exact (List.perm_append_singleton h t).any_eq
  | flip pre post a b => simp [CellItem.isStable]
  | trans _ _ ih₁ ih₂ => rw [ih₂, ih₁]

/-- A reordering may be undone. -/
theorem exists_symm (h : ReorderRel d g k g') : ∃ k', ReorderRel d g' k' g := by
  induction h with
  | refl g => exact ⟨0, .refl _⟩
  | swap pre post x y => exact ⟨_, .swap pre post y x⟩
  | turn pre post h t => exact ⟨_, by simpa using turn_block (d := d) pre post t [h]⟩
  | flip pre post a b => exact ⟨_, .flip pre post b a⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨k₁, r₁⟩ := ih₁
    obtain ⟨k₂, r₂⟩ := ih₂
    exact ⟨_, r₂.trans r₁⟩

variable {α β γ : OpenClosedBoundary L}

/-- A reordering keeps the corners along every circle. -/
theorem circleCorners_eq {g g' : List (CellList.PairItem α β γ)} (h : ReorderRel d g k g')
    (hs : (CellItem.itemSlots g).Nodup) (he : (g.flatMap CellItem.ends).Nodup) (s : ℕ) :
    CellList.circleCorners g' s = CellList.circleCorners g s := by
  have hlen : (g'.flatMap CellItem.word).length = (g.flatMap CellItem.word).length := by
    have := h.slots_perm.length_eq
    simpa [← List.map_flatMap] using this.symm
  unfold CellList.circleCorners
  rw [h.nextSlot_eq hs, h.oppositeEnd_eq he, hlen]

/-- Gluing reads only the circle of the glued boundary and its room. -/
theorem insertAnnulus_congr {g₀ g₀' : List (CellList.PairItem α β γ)} {c : Fin β.numClosed}
    (hlookup : (g₀'.filterMap CellItem.closedInIndex).lookup (.inr c) =
      (g₀.filterMap CellItem.closedInIndex).lookup (.inr c))
    (hcorners : ∀ s, CellList.circleCorners g₀' s = CellList.circleCorners g₀ s)
    (hroom : ∀ x : ℕ, (g₀'.any fun y => y.isStable && y.word.any fun z => z.1 = x) =
      g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x)
    (w : List (ℕ × Option L)) (g : List (CellList.PairItem α β γ)) :
    CellList.insertAnnulus d g₀' c w g = CellList.insertAnnulus d g₀ c w g := by
  simp only [CellList.insertAnnulus, hlookup, hcorners, hroom]

open CellList in
/-- **Gluing a closed boundary carries a reordering along**, if its corners with room are slots of
stable components that occur once and none of them is a marker of the annulus. -/
theorem insertAnnulus {g₀ g g' : List (CellList.PairItem α β γ)} {c : Fin β.numClosed}
    (h : ReorderRel d g k g') {w : List (ℕ × Option L)}
    (hcorner : ∀ s, (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      ∀ x ∈ circleCorners g₀ s,
        ((g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true → IsStableSlot g x) ∧
          (g.flatMap fun y => y.word.map Prod.fst).count x ≤ 1 ∧ x ∉ w.tail.map Prod.fst) :
    List.Forall₂ (fun u u' => ∃ k', ReorderRel d u.2 k' u'.2 ∧ Even (u.1 + u'.1 + k + k'))
      (CellList.insertAnnulus d g₀ c w g) (CellList.insertAnnulus d g₀ c w g') := by
  unfold CellList.insertAnnulus
  split
  case h_2 => exact .nil
  rename_i s first rest hl
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun pieces hp => ?_
  obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
  have hblocks : ∀ b ∈ (circleCorners g₀ s).zip pieces, b.2 = [] ∨ IsStableSlot g b.1 := by
    rintro ⟨x, B⟩ hb
    by_cases hx : (g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true
    · exact .inr ((hcorner s hl x (List.of_mem_zip hb).1).1 hx)
    · refine .inl (List.forall₂_zip hfit (a := g₀.any fun y => y.isStable &&
        y.word.any fun z => z.1 = x) ?_ (by simpa using hx))
      rw [List.zip_map_left]
      exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
  have hlen := length_of_mem_distributions hp
  rw [List.length_map] at hlen
  have hsnd : ((circleCorners g₀ s).zip pieces).flatMap Prod.snd = rest := by
    rw [List.flatMap_def, List.map_snd_zip hlen.le, hflat]
  obtain ⟨k', r₁, e⟩ := h.foldr_insertAfter _ hblocks
    (fun b hb => (hcorner s hl b.1 (List.of_mem_zip hb).1).2.1)
    fun b hb hm => (hcorner s hl b.1 (List.of_mem_zip hb).1).2.2 (by rwa [hsnd] at hm)
  refine ⟨k', ((r₁.filter (fun y hy => ?_) (fun w => ?_) fun a b => ?_).map _ _ id
    (fun y => y.degree_modifyWord_map d _) (fun _ => rfl) fun _ _ => rfl), e⟩
  · cases y with
    | closedIn c a => simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    | _ => exact absurd hy Bool.noConfusion
  · rfl
  · rfl

end ReorderRel

end ChainFactorization
