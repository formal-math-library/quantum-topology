import Canon.Lemmas.Cluster.MutationFinite.FaceTable

/-!
# Block decomposition of the signed adjacency matrix

The signed adjacency matrix of every ideal triangulation has a block decomposition.
-/

namespace Surface.IdealTriangulation

open Cluster.Quiv

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The one edge that stands for an edge in the signed adjacency matrix. -/
noncomputable def standIn (a : E) : E :=
  (Finset.card_eq_one.1 (T.card_enclosingEdges a)).choose

/-- The edges that stand for an edge form a singleton. -/
theorem enclosingEdges_eq_standIn (a : E) : enclosingEdges T.side a = {T.standIn a} :=
  (Finset.card_eq_one.1 (T.card_enclosingEdges a)).choose_spec

/-- An edge stands for another one exactly when it is that edge itself, not folded, or the loop
around it. -/
theorem eq_standIn_iff {a e : E} : e = T.standIn a ↔
    (∃ f k, T.side f k = a ∧ T.side f (k + 1) = a ∧ T.side f (k + 2) = e) ∨
      ((∀ f k, T.side f k = a → T.side f (k + 1) ≠ a) ∧ e = a) := by
  rw [← mem_enclosingEdges, enclosingEdges_eq_standIn, Finset.mem_singleton]

/-- The signed count of the corners of one face between two edges, reversed. -/
def faceTerm (f : F) (e e' : E) : ℤ :=
  -∑ k : Fin 3, ((if T.side f k = e ∧ T.side f (k + 1) = e' then 1 else 0) -
    (if T.side f k = e' ∧ T.side f (k + 1) = e then 1 else 0))

/-- The signed adjacency matrix as a sum over the faces. -/
theorem signedAdjacency_eq_sum (a b : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.signedAdjacency a b = ∑ f, T.faceTerm f (T.standIn a.1) (T.standIn b.1) := by
  simp [signedAdjacency, enclosingEdges_eq_standIn, skewAdjacency_eq, Surface.skewAdjacency,
    faceTerm]

omit [Fintype F] in
/-- A self-folded face contributes nothing. -/
theorem faceTerm_eq_zero {f : F} (h : ¬ Function.Injective (T.side f)) (e e' : E) :
    T.faceTerm f e e' = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, T.side f k = T.side f (k + 1) := by
    by_contra hno
    push Not at hno
    exact h (injective_of_forall_ne_add_one hno)
  rw [faceTerm, Fin.sum_univ_three]
  have h1 : (0 : Fin 3) + 1 = 1 := rfl
  have h2 : (1 : Fin 3) + 1 = 2 := rfl
  have h3 : (2 : Fin 3) + 1 = 0 := rfl
  rw [h1, h2, h3]
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl <;>
    simp only [h1, h2, h3] at hk <;> grind

omit [Fintype F] [DecidableEq E] in
/-- Two uses of one edge by two different sides leave no third use. -/
theorem eq_or_eq_of_side_eq {e : E} {p q r : F × Fin 3} (hpq : p ≠ q)
    (hp : T.side p.1 p.2 = e) (hq : T.side q.1 q.2 = e) (hr : T.side r.1 r.2 = e) :
    r = p ∨ r = q := by
  rcases T.side_le_two p q r (hp.trans hq.symm) (hq.trans hr.symm) with h | h | h
  · exact absurd h hpq
  · exact Or.inr h.symm
  · exact Or.inl h.symm

/-- At most two faces without a fold have a given side, and at most one if the edge is the loop of
a folded one. -/
theorem card_faces_le (e : E) : (Finset.univ.filter fun f =>
      Function.Injective (T.side f) ∧ ∃ k, T.side f k = e).card ≤
    if ∃ g k, T.side g k = T.side g (k + 1) ∧ T.side g (k + 2) = e then 1 else 2 := by
  set Φ := Finset.univ.filter fun f => Function.Injective (T.side f) ∧ ∃ k, T.side f k = e
  split_ifs with hg
  · obtain ⟨g, k, hk, hl⟩ := hg
    have hgΦ : ∀ f ∈ Φ, f ≠ g := by
      rintro f hf rfl
      have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
      exact h3 k ((Finset.mem_filter.1 hf).2.1 hk)
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    obtain ⟨ka, hka⟩ := (Finset.mem_filter.1 ha).2.2
    obtain ⟨kb, hkb⟩ := (Finset.mem_filter.1 hb).2.2
    rcases T.eq_or_eq_of_side_eq (p := (a, ka)) (q := (g, k + 2)) (r := (b, kb))
      (fun h => hgΦ a ha (congrArg Prod.fst h)) hka hl hkb with h | h
    · exact hab (congrArg Prod.fst h).symm
    · exact hgΦ b hb (congrArg Prod.fst h)
  · by_contra hc
    rw [not_le, Finset.two_lt_card_iff] at hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := hc
    obtain ⟨ka, hka⟩ := (Finset.mem_filter.1 ha).2.2
    obtain ⟨kb, hkb⟩ := (Finset.mem_filter.1 hb).2.2
    obtain ⟨kc, hkc⟩ := (Finset.mem_filter.1 hc').2.2
    rcases T.eq_or_eq_of_side_eq (p := (a, ka)) (q := (b, kb)) (r := (c, kc))
      (fun h => hab (congrArg Prod.fst h)) hka hkb hkc with h | h
    · exact hac (congrArg Prod.fst h).symm
    · exact hbc (congrArg Prod.fst h).symm

variable [Finite E]

/-- The arcs for which an edge stands. -/
noncomputable def standFor (e : E) : List {e : E // ¬ T.IsBoundaryEdge e} :=
  haveI : Fintype {e : E // ¬ T.IsBoundaryEdge e} := Fintype.ofFinite _
  (Finset.univ.filter fun a : {e : E // ¬ T.IsBoundaryEdge e} => T.standIn a.1 = e).toList

/-- An arc is in the list of an edge exactly when the edge stands for it. -/
theorem mem_standFor {e : E} {a : {e : E // ¬ T.IsBoundaryEdge e}} :
    a ∈ T.standFor e ↔ T.standIn a.1 = e := by
  simp [standFor]

/-- A side of a face without a fold stands for at most two arcs, and for two only if it is the
loop of a folded edge. -/
theorem length_standFor {f : F} (hf : Function.Injective (T.side f)) {k : Fin 3} {e : E}
    (he : T.side f k = e) :
    (T.standFor e).length ≤ 2 ∧
      ((T.standFor e).length = 2 → ∃ g l, T.side g l = T.side g (l + 1) ∧ T.side g (l + 2) = e) :=
    by
  classical
  let _ : Fintype {e : E // ¬ T.IsBoundaryEdge e} := Fintype.ofFinite _
  set Q := Finset.univ.filter fun a : {e : E // ¬ T.IsBoundaryEdge e} => T.standIn a.1 = e
  have hlen : (T.standFor e).length = Q.card := Finset.length_toList _
  have hinner : ∀ a ∈ Q, a.1 ≠ e →
      ∃ g l, T.side g l = a.1 ∧ T.side g (l + 1) = a.1 ∧ T.side g (l + 2) = e := by
    intro a ha hne
    rcases T.eq_standIn_iff.1 (Finset.mem_filter.1 ha).2.symm with h | ⟨-, h⟩
    · exact h
    · exact absurd h.symm hne
  constructor
  · rw [hlen]
    by_contra hc
    rw [not_le, Finset.two_lt_card_iff] at hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := hc
    obtain ⟨x, y, hx, hy, hxy, hxe, hye⟩ :
        ∃ x y, x ∈ Q ∧ y ∈ Q ∧ x ≠ y ∧ x.1 ≠ e ∧ y.1 ≠ e := by
      by_cases h1 : a.1 = e
      · exact ⟨b, c, hb, hc', hbc, fun h => hab (Subtype.ext (h1.trans h.symm)),
          fun h => hac (Subtype.ext (h1.trans h.symm))⟩
      · by_cases h2 : b.1 = e
        · exact ⟨a, c, ha, hc', hac, h1, fun h => hbc (Subtype.ext (h2.trans h.symm))⟩
        · exact ⟨a, b, ha, hb, hab, h1, h2⟩
    obtain ⟨g, l, hg1, hg2, hg3⟩ := hinner x hx hxe
    obtain ⟨g', l', hg1', hg2', hg3'⟩ := hinner y hy hye
    have h3 : ∀ l : Fin 3, l ≠ l + 1 := by decide
    have hgf : g ≠ f := by
      rintro rfl
      exact h3 l (hf (hg1.trans hg2.symm))
    have hgf' : g' ≠ f := by
      rintro rfl
      exact h3 l' (hf (hg1'.trans hg2'.symm))
    rcases T.eq_or_eq_of_side_eq (p := (f, k)) (q := (g, l + 2)) (r := (g', l' + 2))
      (fun h => hgf (congrArg Prod.fst h).symm) he hg3 hg3' with h | h
    · exact hgf' (congrArg Prod.fst h)
    · obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
      obtain rfl : l' = l := add_right_cancel h2
      exact hxy (Subtype.ext (hg1.symm.trans hg1'))
  · rw [hlen]
    intro h2
    obtain ⟨a, b, hab, hQ⟩ := Finset.card_eq_two.1 h2
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ Q, x.1 ≠ e := by
      by_cases ha : a.1 = e
      · exact ⟨b, by simp [hQ], fun h => hab (Subtype.ext (ha.trans h.symm))⟩
      · exact ⟨a, by simp [hQ], ha⟩
    obtain ⟨g, l, h1, h2, h3⟩ := hinner x hx hxe
    exact ⟨g, l, h1.trans h2.symm, h3⟩

/-- The arcs at the sides of a face, side by side. -/
noncomputable def faceArcs (f : F) : List {e : E // ¬ T.IsBoundaryEdge e} :=
  T.standFor (T.side f 0) ++ T.standFor (T.side f 1) ++ T.standFor (T.side f 2)

/-- The blocks of a face. -/
noncomputable def faceBlocks (f : F) : List (Block {e : E // ¬ T.IsBoundaryEdge e}) :=
  open Classical in
  if Function.Injective (T.side f) then
    match T.faceArcs f with
    | [] => []
    | d :: _ => (labelBlocks (faceTable (T.standFor (T.side f 0)).length
        (T.standFor (T.side f 1)).length (T.standFor (T.side f 2)).length)).map
          (Block.map (pick (T.faceArcs f) d))
  else []

/-- The blocks of a face are valid, add up to its contribution and use its arcs as allotted. -/
theorem faceBlocks_spec (f : F) :
    (∀ b ∈ T.faceBlocks f, b.Valid) ∧
      (∀ a b, blockSum (T.faceBlocks f) a b = T.faceTerm f (T.standIn a.1) (T.standIn b.1)) ∧
      ∀ a, slotSum (T.faceBlocks f) a ≤
        if Function.Injective (T.side f) ∧ ∃ k, T.side f k = T.standIn a.1 then
          (if (T.standFor (T.standIn a.1)).length = 2 then 2 else 1) else 0 := by
  classical
  by_cases hf : Function.Injective (T.side f)
  swap
  · refine ⟨by simp [faceBlocks, hf], fun a b => ?_, fun a => ?_⟩
    · simp [faceBlocks, hf, blockSum, T.faceTerm_eq_zero hf]
    · simp [faceBlocks, hf, slotSum]
  set s : Fin 3 → ℕ := fun k => (T.standFor (T.side f k)).length with hs
  set u := T.faceArcs f with hu_def
  have hlenu : u.length = s 0 + s 1 + s 2 := by simp [hu_def, faceArcs, hs, add_assoc]
  have hmem : ∀ a, a ∈ u ↔ ∃ k, T.side f k = T.standIn a.1 := by
    intro a
    simp [hu_def, faceArcs, mem_standFor, Fin.exists_fin_succ, eq_comm]
  have hnd : u.Nodup := by
    have hdis : ∀ k l : Fin 3, k ≠ l → ∀ a ∈ T.standFor (T.side f k),
        a ∉ T.standFor (T.side f l) := fun k l hkl a hk hl =>
      hkl (hf ((T.mem_standFor.1 hk).symm.trans (T.mem_standFor.1 hl)))
    have hn : ∀ k, (T.standFor (T.side f k)).Nodup := fun k => by
      unfold standFor; exact Finset.nodup_toList _
    rw [hu_def, faceArcs, List.nodup_append, List.nodup_append]
    refine ⟨⟨hn 0, hn 1, fun a ha b hb h => hdis 0 1 (by decide) a ha (h ▸ hb)⟩, hn 2, ?_⟩
    intro a ha b hb h
    rcases List.mem_append.1 ha with ha | ha
    · exact hdis 0 2 (by decide) a ha (h ▸ hb)
    · exact hdis 1 2 (by decide) a ha (h ▸ hb)
  have hpart : ∀ i, (hi : i < u.length) →
      T.standIn u[i].1 = T.side f (facePart (s 0) (s 1) i) := by
    intro i hi
    apply T.mem_standFor.1
    simp only [hu_def, faceArcs, facePart, hs]
    by_cases h1 : i < (T.standFor (T.side f 0)).length
    · rw [if_pos h1, List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      exact List.getElem_mem _
    · by_cases h2 : i < (T.standFor (T.side f 0)).length + (T.standFor (T.side f 1)).length
      · rw [if_neg h1, if_pos h2, List.getElem_append_left (by simpa using h2),
          List.getElem_append_right (by omega)]
        exact List.getElem_mem _
      · rw [if_neg h1, if_neg h2, List.getElem_append_right (by simp; omega)]
        exact List.getElem_mem _
  have hterm : ∀ k l, T.faceTerm f (T.side f k) (T.side f l) = faceArrow k l := by
    intro k l
    simp only [faceTerm, faceArrow, hf.eq_iff, Fin.sum_univ_three]
    fin_cases k <;> fin_cases l <;> decide
  have hnot : ∀ e, (∀ k, T.side f k ≠ e) → ∀ e',
      T.faceTerm f e e' = 0 ∧ T.faceTerm f e' e = 0 := fun e he e' => by simp [faceTerm, he]
  have hspec := faceOK (s 0) (by have := (T.length_standFor hf (k := 0) rfl).1; simp only [hs]; omega)
    (s 1) (by have := (T.length_standFor hf (k := 1) rfl).1; simp only [hs]; omega)
    (s 2) (by have := (T.length_standFor hf (k := 2) rfl).1; simp only [hs]; omega)
  obtain ⟨h1, h2, h3⟩ := hspec
  cases hcases : u with
  | nil =>
    have hno : ∀ a : {e : E // ¬ T.IsBoundaryEdge e}, ¬ ∃ k, T.side f k = T.standIn a.1 :=
        fun a => by
      rw [← hmem, hcases]; simp
    have hB : T.faceBlocks f = [] := by
      simp only [faceBlocks, hf, if_true]
      rw [show T.faceArcs f = [] from hcases]
    refine ⟨by simp [hB], fun a b => ?_, fun a => by simp [hB, slotSum]⟩
    rw [(hnot _ (fun k hk => hno a ⟨k, hk⟩) _).1]
    simp [hB, blockSum]
  | cons d t =>
    have hB : T.faceBlocks f = (labelBlocks (faceTable (s 0) (s 1) (s 2))).map
        (Block.map (pick u d)) := by
      simp only [faceBlocks, hf, if_true, hs, hu_def]
      rw [show T.faceArcs f = d :: t from hcases]
    have hinj : ∀ x < u.length, ∀ y < u.length, pick u d x = pick u d y → x = y := by
      intro x hx y hy h
      rw [pick_eq u d hx, pick_eq u d hy] at h
      exact hnd.getElem_inj_iff.1 h
    set L := labelBlocks (faceTable (s 0) (s 1) (s 2))
    have hlt : ∀ b ∈ L, ∀ x ∈ b.vert, x < u.length := fun b hb x hx => hlenu ▸ (h1 b hb).2 x hx
    have key : ∀ i < u.length, ∀ b ∈ L, ∀ x ∈ b.vert, pick u d x = pick u d i → x = i :=
      fun i hi b hb x hx => hinj x (hlt b hb x hx) i hi
    have houtside : ∀ a, a ∉ u → ∀ b ∈ L.map (Block.map (pick u d)), a ∉ b.vert := by
      intro a ha b hb hab
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hab
      exact ha (by rw [pick_eq u d (hlt b₀ hb₀ x hx)]; exact List.getElem_mem _)
    refine ⟨fun b hb => ?_, fun a b => ?_, fun a => ?_⟩
    · rw [hB] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      exact (h1 b₀ hb₀).1.map fun x hx y hy => hinj x (hlt b₀ hb₀ x hx) y (hlt b₀ hb₀ y hy)
    · rw [hB]
      by_cases ha : a ∈ u
      · by_cases hb : b ∈ u
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
          rw [hpart i hi, hpart j hj, hterm, ← pick_eq u d hi, ← pick_eq u d hj,
            blockSum_map _ (key i hi) (key j hj)]
          exact h3 i (hlenu ▸ hi) j (hlenu ▸ hj)
        · rw [blockSum_eq_zero_right (houtside b hb)]
          exact ((hnot _ (fun k hk => hb ((hmem b).2 ⟨k, hk⟩)) _).2).symm
      · rw [blockSum_eq_zero_left (houtside a ha)]
        exact ((hnot _ (fun k hk => ha ((hmem a).2 ⟨k, hk⟩)) _).1).symm
    · rw [hB]
      by_cases ha : a ∈ u
      · rw [if_pos ⟨hf, (hmem a).1 ha⟩]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        rw [hpart i hi, ← pick_eq u d hi, slotSum_map _ (key i hi)]
        have := h2 i (hlenu ▸ hi)
        have hcase : ∀ k : Fin 3, ![s 0, s 1, s 2] k = s k := fun k => by fin_cases k <;> rfl
        rwa [hcase] at this
      · rw [slotSum_eq_zero (houtside a ha)]
        exact Nat.zero_le _

/-- **The signed adjacency matrix of an ideal triangulation is block decomposable.** -/
theorem decomposable_signedAdjacency : Decomposable T.signedAdjacency := by
  classical
  refine ⟨(Finset.univ : Finset F).toList.flatMap T.faceBlocks, ⟨?_, fun a => ?_, fun a b => ?_⟩⟩
  · intro b hb
    obtain ⟨f, -, hb⟩ := List.mem_flatMap.1 hb
    exact (T.faceBlocks_spec f).1 b hb
  · have hflat : ∀ M : List F,
        slotSum (M.flatMap T.faceBlocks) a = (M.map fun f => slotSum (T.faceBlocks f) a).sum :=
      fun M => by induction M <;> simp_all [slotSum]
    rw [hflat, Finset.sum_map_toList]
    refine (Finset.sum_le_sum fun f _ => (T.faceBlocks_spec f).2.2 a).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hc := T.card_faces_le (T.standIn a.1)
    split_ifs at hc with hg <;> split_ifs with hl
    · omega
    · omega
    · obtain ⟨f₀, hf₀⟩ | hempty := (Finset.univ.filter fun f =>
          Function.Injective (T.side f) ∧ ∃ k, T.side f k = T.standIn a.1).eq_empty_or_nonempty.symm
      rotate_left
      · rw [hempty]; simp
      · obtain ⟨hf, k, hk⟩ := (Finset.mem_filter.1 hf₀).2
        exact absurd ((T.length_standFor hf hk).2 hl) hg
    · omega
  · have hflat : ∀ M : List F, blockSum (M.flatMap T.faceBlocks) a b =
        (M.map fun f => blockSum (T.faceBlocks f) a b).sum :=
      fun M => by induction M <;> simp_all [blockSum]
    rw [hflat, Finset.sum_map_toList, T.signedAdjacency_eq_sum]
    exact Finset.sum_congr rfl fun f _ => ((T.faceBlocks_spec f).2.1 a b).symm

end Surface.IdealTriangulation
