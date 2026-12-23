/-
A disc with two slots in the second cell of a composite.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.AbsorbCorners
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Absorption
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Rename

/-!
# Absorbing a disc with two slots in the second cell

The slots of a disc with two slots at an edge from `y` have no room, and every other slot keeps
its place along the circles, `b` standing for `y`; so the terms of the composite correspond one to
one, and each is absorbed by the same relation.

* `ChainFactorization.chainClass_absorb_swap`: the relation, renamed.
* `ChainFactorization.CellList.matched_step_absorbBivalent`: one step of gluing.
* `ChainFactorization.CellList.glueSum_absorbBivalent`: the composites agree.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

/-- The renaming of a slot `y` to `B`. -/
def renameSlot (y B n : ℕ) : ℕ := if n = y then B else n

/-- The slots of a disc with two slots and the edge at it meet no other item. -/
theorem CellList.IsNodal.ne_of_mem_bivalent {P Q : CellList α β} {a b y : ℕ} {la lb : Option L}
    (h : CellList.IsNodal (P ++ .disc [(a, la), (b, lb)] :: .edge y a :: Q : CellList α β))
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hx : x ∈ P ++ Q) :
    (∀ z ∈ x.word, z.1 ≠ a ∧ z.1 ≠ b) ∧ ∀ n ∈ x.ends, n ≠ y := by
  have hs := h.nodup_slots
  have he := h.nodup_ends
  simp only [CellList.slots, List.flatMap_append, List.flatMap_cons, CellItem.word,
    List.map_append, List.map_cons, List.nil_append, List.cons_append] at hs
  simp only [List.map_append, List.map_cons, CellItem.ends, List.flatten_append,
    List.flatten_cons, List.nil_append, List.cons_append] at he
  rw [List.nodup_append, List.nodup_cons, List.nodup_cons] at hs he
  simp only [List.mem_cons] at hs he
  constructor
  · intro z hz
    rcases List.mem_append.1 hx with hx | hx <;>
      have hz' := List.mem_map_of_mem (f := Prod.fst) (List.mem_flatMap.2 ⟨x, hx, hz⟩)
    · exact ⟨hs.2.2 z.1 hz' a (.inl rfl), hs.2.2 z.1 hz' b (.inr (.inl rfl))⟩
    · exact ⟨fun e => hs.2.1.1 (.inr (e ▸ hz')), fun e => hs.2.1.2.1 (e ▸ hz')⟩
  · intro n hn
    rcases List.mem_append.1 hx with hx | hx <;>
      have hn' := List.mem_flatten.2 ⟨x.ends, List.mem_map_of_mem hx, hn⟩
    · exact he.2.2 n hn' y (.inl rfl)
    · exact fun e => he.2.1.1 (.inr (e ▸ hn'))

/-- Renaming `y` in the words and `b` at the ends, against renaming `y` in the words alone. -/
theorem CellItem.mapSlots_swap_mapEnds {W CI OI OO : Type} {y b : ℕ}
    {x : CellItem L W CI OI OO} (hy : ∀ n ∈ x.ends, n ≠ y) :
    (x.mapEnds fun n => if n = b then y else n).mapSlots (Equiv.swap y b) =
      x.modifyWord (List.map (Prod.map (Equiv.swap y b) id)) := by
  have key : ∀ n, n ≠ y → Equiv.swap y b (if n = b then y else n) = n := fun n hn => by
    split
    · next h => rw [h, Equiv.swap_apply_left]
    · next h => exact Equiv.swap_apply_of_ne_of_ne hn h
  cases x with
  | edge p q =>
    simp only [CellItem.mapEnds, CellItem.mapSlots, CellItem.modifyWord]
    rw [key p (hy p (by simp [CellItem.ends])), key q (hy q (by simp [CellItem.ends]))]
  | closedIn c p =>
    simp only [CellItem.mapEnds, CellItem.mapSlots, CellItem.modifyWord]
    rw [key p (hy p (by simp [CellItem.ends]))]
  | openIn c p =>
    simp only [CellItem.mapEnds, CellItem.mapSlots, CellItem.modifyWord]
    rw [key p (hy p (by simp [CellItem.ends]))]
  | openOut c p =>
    simp only [CellItem.mapEnds, CellItem.mapSlots, CellItem.modifyWord]
    rw [key p (hy p (by simp [CellItem.ends]))]
  | _ => rfl

/-- A disc with two slots and an edge at it are absorbed, the far end of the edge taking the name
of the other slot of the disc. -/
theorem chainClass_absorb_swap {P Q : CellList α β} {a b y : ℕ} {la lb : Option L} (hyb : y ≠ b)
    (h : CellList.IsNodal (P ++ .disc [(a, la), (b, lb)] :: .edge y a :: Q : CellList α β)) :
    chainClass K d (P ++ .disc [(a, la), (b, lb)] :: .edge y a :: Q : CellList α β) =
      chainClass K d
        ((P ++ Q).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id)))) := by
  have hrel := CellRelation.absorbBivalent (d := d) P Q a b y la lb hyb
  have h₁ := hrel.isNodal h one_ne_zero
  rw [chainClass_eq_of_relation K d h hrel,
    chainClass_eq_of_relation K d h₁ (.rename _ (Equiv.swap y b)), Int.cast_one]
  rw [one_smul K (α := SurfaceChains K d α β), one_smul K (α := SurfaceChains K d α β),
    List.map_map]
  exact congrArg _ (List.map_congr_left fun x hx =>
    CellItem.mapSlots_swap_mapEnds (h.ne_of_mem_bivalent hx).2)

namespace CellList

/-- A corner with room in the second cell is a slot of a stable item of it. -/
theorem hasCornerRoom_iff (r : CellList β γ) (n : ℕ) :
    hasCornerRoom (α := α) r n = true ↔
      ∃ x ∈ r, x.isStable = true ∧ ∃ z ∈ x.word, n = 2 * z.1 + 1 := by
  simp only [hasCornerRoom, pairList, List.map_nil, List.append_nil, List.any_map, List.any_eq_true,
    Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex, CellItem.word, CellItem.isStable,
    eq_comm] <;> aesop

/-- Every key of a chain of corners gets a brane. -/
theorem lookup_cornerLabels_ne_none {cur : Option L} {blocks : List (ℕ × List (ℕ × Option L))}
    {n : ℕ} (hn : n ∈ blocks.map Prod.fst) : (cornerLabels cur blocks).lookup n ≠ none := by
  induction blocks generalizing cur with
  | nil => simp at hn
  | cons b blocks ih =>
    rw [cornerLabels, List.lookup_cons]
    by_cases e : n = b.1
    · simp [e]
    · simp only [List.map_cons, List.mem_cons] at hn
      rw [beq_false_of_ne e]
      exact ih (hn.resolve_left e)

/-- Two lists that differ by a disc with two slots at an edge: the slots away from it are not
`2 * a + 1` or `2 * b + 1`, and the disc has lost the latter only if its circle is glued. -/
def IsBivalentSplit (r : CellList β γ) (a b y : ℕ) (cs : List (Fin β.numClosed))
    (g g' : List (PairItem α β γ)) : Prop :=
  ∃ (P Q : List (PairItem α β γ)) (B : ℕ) (la' lb' : Option L),
    g = P ++ [.disc [(2 * a + 1, la'), (B, lb')], .edge (2 * y + 1) (2 * a + 1)] ++ Q ∧
    g' = P.map (CellItem.modifyWord (List.map (Prod.map (renameSlot (2 * y + 1) B) id))) ++ [] ++
      Q.map (CellItem.modifyWord (List.map (Prod.map (renameSlot (2 * y + 1) B) id))) ∧
    (∀ x ∈ P ++ Q, ∀ z ∈ x.word, z.1 ≠ 2 * a + 1 ∧ z.1 ≠ 2 * b + 1) ∧
    (B = 2 * b + 1 ∨ Even B ∧ ∀ c ∈ cs, ∀ s,
      ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (.inr c) =
        some s → 2 * y + 1 ∉ circleCorners (pairList ([] : CellList α β) r) s)

/-- Two states that differ by a disc with two slots at an edge. -/
def IsBivalentPair (r : CellList β γ) (a b y : ℕ) (cs : List (Fin β.numClosed))
    (g g' : List (PairItem α β γ)) : Prop :=
  IsRightState r cs g ∧ IsBivalentSplit r a b y cs g g'

variable {pre post : CellList β γ} {a b y : ℕ} {la lb : Option L}

/-- The rooms after the absorption, at the corners that stay. -/
theorem hasCornerRoom_absorbBivalent
    (hr : CellList.IsNodal (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post : CellList β γ))
    (p : ℕ) :
    hasCornerRoom (α := α) (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post : CellList β γ)
        (2 * p + 1) = true ↔
      (p ≠ a ∧ p ≠ b ∧ hasCornerRoom (α := α)
        ((pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id))) :
          CellList β γ) (renameSlot (2 * y + 1) (2 * b + 1) (2 * p + 1)) = true) := by
  have hρ : ∀ q, q ≠ b → renameSlot (2 * y + 1) (2 * b + 1) (2 * q + 1) =
      2 * Equiv.swap y b q + 1 := fun q hq => by
    by_cases e : q = y
    · simp [renameSlot, e]
    · rw [Equiv.swap_apply_of_ne_of_ne e hq, renameSlot, if_neg (by omega)]
  rw [hasCornerRoom_iff, hasCornerRoom_iff]
  constructor
  · rintro ⟨x, hx, hst, z, hz, e⟩
    have hx' : x ∈ pre ++ post := by
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | rfl | rfl | hx
      · exact .inl hx
      · simp [CellItem.isStable] at hst
      · simp [CellItem.word] at hz
      · exact .inr hx
    obtain rfl : p = z.1 := by omega
    obtain ⟨hza, hzb⟩ := (hr.ne_of_mem_bivalent hx').1 z hz
    refine ⟨hza, hzb, _, List.mem_map_of_mem hx', ?_, Prod.map (Equiv.swap y b) id z, ?_, ?_⟩
    · cases x <;> simp_all [CellItem.isStable, CellItem.modifyWord]
    · cases x <;> simp only [CellItem.word, List.not_mem_nil] at hz <;>
        exact List.mem_map_of_mem hz
    · rw [hρ _ hzb]
      rfl
  · rintro ⟨hpa, hpb, x', hx', hst, z', hz', e⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ x.word, z' = Prod.map (Equiv.swap y b) id z := by
      cases x <;> simp only [CellItem.word, CellItem.modifyWord, List.not_mem_nil] at hz' <;>
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz' <;> exact ⟨z, hz, rfl⟩
    rw [hρ p hpb, Prod.map_fst] at e
    obtain rfl : p = z.1 := (Equiv.swap y b).injective (by omega)
    refine ⟨x, ?_, ?_, z, hz, rfl⟩
    · simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
    · cases x <;> simp_all [CellItem.isStable, CellItem.modifyWord]

/-- Renaming along the absorption commutes with the branes of the corners and the marked point. -/
theorem relabel_absorbBivalent {s₀ B : ℕ} (hsy : s₀ ≠ y) (hsa : s₀ ≠ a) (hyb : y ≠ b)
    (hB : B = 2 * b + 1 ∨ Even B) {first : ℕ × Option L} (hfirst : Even first.1)
    {blocks : List (ℕ × List (ℕ × Option L))} (hodd : ∀ x ∈ blocks, Odd x.1)
    (hBy : 2 * y + 1 ∈ blocks.map Prod.fst → B = 2 * b + 1)
    (hstart : s₀ = b → 2 * y + 1 ∈ blocks.map Prod.fst)
    (hempty : ∀ x ∈ blocks, decide (x.1 ≠ 2 * a + 1 ∧ x.1 ≠ 2 * b + 1) = false → x.2 = [])
    {f f' : ℕ × Option L → ℕ × Option L}
    (hf : ∀ z, f z = match (cornerLabels first.2 blocks).lookup z.1 with
      | some l => (if z.1 = 2 * s₀ + 1 then first.1 else z.1, l)
      | none => z)
    (hf' : ∀ z, f' z = match (cornerLabels first.2
        ((blocks.filter fun x => decide (x.1 ≠ 2 * a + 1 ∧ x.1 ≠ 2 * b + 1)).map
          (Prod.map (renameSlot (2 * y + 1) (2 * b + 1)) id))).lookup z.1 with
      | some l => (if z.1 = 2 * s₀ + 1 then first.1 else z.1, l)
      | none => z)
    {z : ℕ × Option L} (hz : z.1 ≠ 2 * a + 1 ∧ z.1 ≠ 2 * b + 1) :
    f' (Prod.map (renameSlot (2 * y + 1) B) id z) =
        Prod.map (renameSlot (2 * y + 1) (if B = 2 * s₀ + 1 then first.1 else B)) id (f z) ∧
      ((f z).1 ≠ 2 * a + 1 ∧ (f z).1 ≠ 2 * b + 1) := by
  obtain ⟨n, m⟩ := z
  obtain ⟨hna, hnb⟩ := hz
  have hev : ∀ k, first.1 ≠ 2 * k + 1 := fun k h =>
    Nat.not_even_iff_odd.2 (h ▸ odd_two_mul_add_one k) hfirst
  by_cases hnC : n ∈ blocks.map Prod.fst
  · have hσρ : renameSlot (2 * y + 1) B n = renameSlot (2 * y + 1) (2 * b + 1) n := by
      simp only [renameSlot]
      split
      · next e => exact hBy (e ▸ hnC)
      · rfl
    have hlook := lookup_cornerLabels_filter
      (keep := fun x => decide (x ≠ 2 * a + 1 ∧ x ≠ 2 * b + 1))
      (ρ := renameSlot (2 * y + 1) (2 * b + 1)) first.2 (blocks := blocks) hempty (x := n)
      (by simp [hna, hnb]) fun x hx hk e => by
        simp at hk
        simp only [renameSlot] at e
        split_ifs at e <;> omega
    obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1
      (lookup_cornerLabels_ne_none (cur := first.2) hnC)
    simp only [hf, hf', Prod.map_apply, hσρ, hlook, hm', id_eq]
    by_cases hny : n = 2 * y + 1
    · subst hny
      simp only [renameSlot, hBy hnC, ↓reduceIte]
      rw [if_neg (show ¬ 2 * y + 1 = 2 * s₀ + 1 by omega)]
      simp at hna hnb ⊢
      simp [hna, hnb]
    · simp only [renameSlot, hny, ↓reduceIte]
      split
      · simp [hev]
      · simp [hna, hnb]
  · have hnone := cornerLabels_lookup_eq_none (cur := first.2) hnC
    have hnone' : (cornerLabels first.2
        ((blocks.filter fun x => decide (x.1 ≠ 2 * a + 1 ∧ x.1 ≠ 2 * b + 1)).map
          (Prod.map (renameSlot (2 * y + 1) (2 * b + 1)) id))).lookup
          (renameSlot (2 * y + 1) B n) = none := by
      refine cornerLabels_lookup_eq_none fun h => ?_
      rw [List.map_map] at h
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      obtain ⟨hx, hk⟩ := List.mem_filter.1 hx
      simp at hk
      have hxC : x.1 ∈ blocks.map Prod.fst := List.mem_map_of_mem hx
      simp only [Function.comp_apply, Prod.map_fst, renameSlot] at e
      by_cases hny : n = 2 * y + 1
      · rw [if_pos hny] at e
        split at e
        · next h => exact hnC (hny ▸ h ▸ hxC)
        · rcases hB with rfl | hB
          · exact hk.2 e
          · exact Nat.not_even_iff_odd.2 (e ▸ hodd x hx) hB
      · rw [if_neg hny] at e
        split at e
        · exact hnb e.symm
        · exact hnC (e ▸ hxC)
    have hσ' : renameSlot (2 * y + 1) (if B = 2 * s₀ + 1 then first.1 else B) n =
        renameSlot (2 * y + 1) B n := by
      simp only [renameSlot]
      split
      · next e =>
        refine if_neg fun hBs => hnC (e ▸ hstart ?_)
        rcases hB with rfl | hB
        · omega
        · exact absurd (hBs ▸ hB) (Nat.not_even_iff_odd.2 (odd_two_mul_add_one _))
      · rfl
    simp only [hf, hf', Prod.map_apply, id_eq, hnone, hnone']
    simp [hσ', hna, hnb]

/-- **One step of gluing** matches the states of the two cells. -/
theorem matched_step_absorbBivalent (hyb : y ≠ b)
    (hr : CellList.IsNodal (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post : CellList β γ))
    (hr' : CellList.IsNodal
      ((pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id))) :
        CellList β γ))
    {c : Fin β.numClosed} {cs : List (Fin β.numClosed)} (hc : c ∉ cs)
    {g g' : List (PairItem α β γ)} {w : List (ℕ × Option L)} (hw : ∀ z ∈ w, Even z.1)
    (h : IsBivalentPair (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) a b y (c :: cs)
      g g') :
    Matched (fun u u' => u.1 = u'.1 ∧
        IsBivalentPair (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) a b y cs u.2 u'.2)
      (fun _ => False)
      (insertAnnulus d (pairList ([] : CellList α β)
        (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post)) c w g)
      (insertAnnulus d (pairList ([] : CellList α β)
        ((pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id))))) c w
          g') := by
  set r : CellList β γ := pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post with hrdef
  set r' : CellList β γ :=
    (pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id))) with hr'def
  obtain ⟨hst, P, Q, B, la', lb', hg, hg', hPQ, hB⟩ := h
  suffices Matched (fun u u' => u.1 = u'.1 ∧ IsBivalentSplit r a b y cs u.2 u'.2) (fun _ => False)
      (insertAnnulus d (pairList ([] : CellList α β) r) c w g)
      (insertAnnulus d (pairList ([] : CellList α β) r') c w g') from
    this.imp (fun u hu _ _ h => ⟨h.1, hst.of_mem_insertAnnulus hr hc hw hu, h.2⟩) fun _ _ h => h
  have hindex : r'.filterMap CellItem.closedInIndex = r.filterMap CellItem.closedInIndex := by
    rw [hr'def, hrdef, List.filterMap_map,
      show CellItem.closedInIndex ∘ CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id)) =
        CellItem.closedInIndex from funext fun x => by cases x <;> rfl]
    simp [List.filterMap_cons, CellItem.closedInIndex]
  have hlookup : ((pairList ([] : CellList α β) r').filterMap CellItem.closedInIndex).lookup
      (Sum.inr c) =
        ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (Sum.inr c) := by
    rw [lookup_closedInIndex_pairList, lookup_closedInIndex_pairList, hindex]
  cases hl₀ : ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup
      (Sum.inr c) with
  | none =>
    simp only [insertAnnulus, hlookup, hl₀]
    exact .nil
  | some s =>
  cases w with
  | nil =>
    simp only [insertAnnulus, hlookup, hl₀]
    exact .nil
  | cons first rest =>
  obtain ⟨s₀, rfl, hs₀⟩ := exists_of_lookup_closedInIndex _ r hl₀
  have hedge : CellItem.edge y a ∈ r := by simp [hrdef]
  obtain ⟨hsy, hsa⟩ : s₀ ≠ y ∧ s₀ ≠ a := by
    obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.1 hs₀
    cases x <;> simp [CellItem.closedInIndex] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    constructor <;> intro e <;> exact absurd (hr.eq_of_mem_ends hx hedge
      (List.mem_singleton_self _) (by simp [CellItem.ends, e])) (by simp)
  have hcirc : circleCorners (pairList ([] : CellList α β) r') (2 * s₀ + 1) =
      ((circleCorners (pairList ([] : CellList α β) r) (2 * s₀ + 1)).filter
        fun n => decide (n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1)).map
          (renameSlot (2 * y + 1) (2 * b + 1)) :=
    circleCorners_absorbBivalent hyb hr hr' hs₀
  set C := circleCorners (pairList ([] : CellList α β) r) (2 * s₀ + 1) with hC
  have hoddC : ∀ x ∈ C, ∃ k, x = 2 * k + 1 := fun x hx =>
    let ⟨k, hk, _⟩ := exists_of_mem_circleCorners _ r hx
    ⟨k, hk⟩
  have hBy : 2 * y + 1 ∈ C → B = 2 * b + 1 := fun h =>
    hB.resolve_right fun h' => h'.2 c List.mem_cons_self _ hl₀ h
  have hB' : B = 2 * b + 1 ∨ Even B := hB.imp id And.left
  have hBne : ∀ k, k ≠ b → B ≠ 2 * k + 1 := fun k hk => by
    rcases hB' with rfl | hev
    · omega
    · exact fun e => Nat.not_even_iff_odd.2 (e ▸ odd_two_mul_add_one k) hev
  have hstart : s₀ = b → 2 * y + 1 ∈ C := fun hsb => by
    have hhead : 2 * s₀ + 1 ∈ circleCorners (pairList ([] : CellList α β) r') (2 * s₀ + 1) :=
      List.mem_cons_self
    rw [hcirc] at hhead
    obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hhead
    obtain ⟨hx, hk⟩ := List.mem_filter.1 hx
    simp at hk
    simp only [renameSlot] at hxs
    split at hxs
    · next h => exact h ▸ hx
    · omega
  have hfirst : Even first.1 := hw first List.mem_cons_self
  refine matched_insertAnnulus hl₀ (hlookup.trans hl₀) hcirc (fun x hx hk hx' => ?_)
    (fun blocks hkeys hsub hne => ?_) fun blocks hkeys hsub hne ⟨x, hx, hxne, hbad⟩ => ?_
  · obtain ⟨p, rfl⟩ := hoddC x hx
    simp at hk
    exact (hasCornerRoom_absorbBivalent hr p).2 ⟨hk.1, hk.2, hx'⟩
  · have hCmem : ∀ x ∈ blocks, x.1 ∈ C := fun x hx => by
      rw [hC, ← hkeys]
      exact List.mem_map_of_mem hx
    have hodd : ∀ x ∈ blocks, Odd x.1 := fun x hx => by
      obtain ⟨k, hk⟩ := hoddC x.1 (hCmem x hx)
      exact hk ▸ odd_two_mul_add_one k
    have hempty : ∀ x ∈ blocks,
        decide (x.1 ≠ 2 * a + 1 ∧ x.1 ≠ 2 * b + 1) = false → x.2 = [] :=
      fun x hx hk => by_contra fun hne' => Bool.false_ne_true (hk ▸ (hne x hx hne').1)
    let f : ℕ × Option L → ℕ × Option L := fun z =>
      match (cornerLabels first.2 blocks).lookup z.1 with
      | some l => (if z.1 = 2 * s₀ + 1 then first.1 else z.1, l)
      | none => z
    let f' : ℕ × Option L → ℕ × Option L := fun z =>
      match (cornerLabels first.2
          ((blocks.filter fun x => decide (x.1 ≠ 2 * a + 1 ∧ x.1 ≠ 2 * b + 1)).map
            (Prod.map (renameSlot (2 * y + 1) (2 * b + 1)) id))).lookup z.1 with
      | some l => (if z.1 = 2 * s₀ + 1 then first.1 else z.1, l)
      | none => z
    have heven : ∀ z ∈ blocks.flatMap Prod.snd, ∀ k, z.1 ≠ 2 * k + 1 := fun z hz k h =>
      Nat.not_even_iff_odd.2 (h ▸ odd_two_mul_add_one k) (hw z (List.mem_cons_of_mem _ (hsub z hz)))
    obtain ⟨e, P', Q', h₁, h₂, hok⟩ := glueBlocks_absorb (d := d) (c := c) (s := 2 * s₀ + 1)
      (first := first) (σ := renameSlot (2 * y + 1) B)
      (σ' := renameSlot (2 * y + 1) (if B = 2 * s₀ + 1 then first.1 else B))
      (keep := fun n => decide (n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1))
      (ρ := renameSlot (2 * y + 1) (2 * b + 1))
      (P := P) (D := [.disc [(2 * a + 1, la'), (B, lb')], .edge (2 * y + 1) (2 * a + 1)])
      (D' := []) (Q := Q)
      (by simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
      (by simp [CellItem.closedInIndex])
      (ok := fun n => n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1)
      (ok' := fun n => n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1) hPQ (blocks := blocks)
      (fun z hz => ⟨⟨heven z hz a, heven z hz b⟩, if_neg (heven z hz y)⟩)
      (fun x hx hxne => by
        obtain ⟨hk, -, hroom⟩ := hne x hx hxne
        obtain ⟨k, hk'⟩ := hoddC x.1 (hCmem x hx)
        obtain ⟨v, hv, hxv⟩ := (hst.stable c List.mem_cons_self _ hl₀ x.1 (hCmem x hx) hroom).1
        simp at hk
        have hxB : x.1 ≠ B := hk' ▸ (hBne k (by omega)).symm
        refine ⟨by simp [hk.1, hk.2], ?_, ⟨v, ?_, hxv⟩, ?_, by simp, fun n hn e => ?_⟩
        · simp only [renameSlot]
          split
          · next h => exact (hBy (h ▸ hCmem x hx)).symm
          · rfl
        · rw [hg] at hv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
          rcases hv with (hv | rfl | rfl) | hv
          · exact .inl hv
          · simp [CellItem.word, hk.1, hxB] at hxv
          · simp [CellItem.word] at hxv
          · exact .inr hv
        · simp [CellItem.word, hk.1, hxB]
        · simp only [renameSlot] at e
          split_ifs at e with h₁ h₂ h₂
          · omega
          · exact absurd e.symm hxB
          · exact absurd (e.trans (hBy (h₂ ▸ hCmem x hx))) hn.2
          · exact e)
      (f := f) (f' := f') (fun z => rfl) (fun z => rfl) fun z hz =>
        relabel_absorbBivalent hsy hsa hyb hB' hfirst hodd (hkeys ▸ hBy) (hkeys ▸ hstart) hempty
          (fun _ => rfl) (fun _ => rfl) hz
    rw [hg, hg']
    refine ⟨(congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm, P', Q',
      if B = 2 * s₀ + 1 then first.1 else B, (f (2 * a + 1, la')).2, (f (B, lb')).2, ?_, ?_, hok,
      ?_⟩
    · have hA : (f (2 * a + 1, la')).1 = 2 * a + 1 := by
        simp only [f]
        split <;> simp [Ne.symm hsa]
      have hfB : (f (B, lb')).1 = if B = 2 * s₀ + 1 then first.1 else B := by
        simp only [f]
        split
        · rfl
        · next hnone =>
          rw [if_neg fun e => ?_]
          refine lookup_cornerLabels_ne_none (cur := first.2) ?_ hnone
          rw [hkeys, e]
          exact List.mem_cons_self
      rw [h₁]
      simp only [List.map_cons, List.map_nil, CellItem.modifyWord]
      rw [show f (2 * a + 1, la') = (2 * a + 1, (f (2 * a + 1, la')).2) from Prod.ext hA rfl,
        show f (B, lb') = (if B = 2 * s₀ + 1 then first.1 else B, (f (B, lb')).2) from
          Prod.ext hfB rfl]
    · rw [h₂]
      rfl
    · by_cases hBs : B = 2 * s₀ + 1
      · refine .inr ⟨by simpa [hBs] using hfirst, fun c' hc' s' hs' hy' => hc ?_⟩
        have hsb : s₀ = b := by_contra fun h => hBne s₀ h hBs
        obtain rfl : c = c' := eq_of_mem_circleCorners _ hr hl₀ hs' (hstart hsb) hy'
        exact hc'
      · simp only [if_neg hBs]
        exact hB.imp id fun h => ⟨h.1, fun c' hc' => h.2 c' (List.mem_cons_of_mem _ hc')⟩
  · have hxC : x.1 ∈ C := by rw [hC, ← hkeys]; exact List.mem_map_of_mem hx
    obtain ⟨p, hp⟩ := hoddC x.1 hxC
    have h := (hasCornerRoom_absorbBivalent hr p).1 (hp ▸ hne x hx hxne)
    exact hbad ⟨by simp [hp, h.1, h.2.1], hp ▸ h.2.2⟩

/-- The second cells alone are a pair of states. -/
theorem isBivalentPair_joinOpen
    (hr : CellList.IsNodal (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post : CellList β γ))
    (cs : List (Fin β.numClosed)) :
    IsBivalentPair (α := α) (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) a b y cs
      (joinOpen (pairList ([] : CellList α β)
        (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post)))
      (joinOpen (pairList ([] : CellList α β)
        ((pre ++ post).map
          (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id)))))) := by
  refine ⟨isRightState_joinOpen hr _,
    (pre.filter fun x => x.openInIndex.isNone).map fun x =>
      (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl,
    (post.filter fun x => x.openInIndex.isNone).map fun x =>
      (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl,
    2 * b + 1, la, lb, ?_, ?_, fun x hx z hz => ?_, .inl rfl⟩
  · rw [joinOpen_pairList_nil_eq_map]
    simp [CellItem.openInIndex, CellItem.mapSlots, CellItem.mapIndex]
  · rw [joinOpen_pairList_nil_eq_map, List.filter_map,
      show (fun x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen)
          (Fin γ.numOpen) => x.openInIndex.isNone) ∘
        CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id)) =
          fun x => x.openInIndex.isNone from funext fun x => by cases x <;> rfl]
    simp only [List.filter_append, List.map_append, List.append_nil, List.map_map]
    congr 1 <;>
    · refine List.map_congr_left fun x hx => ?_
      have hx' := (List.mem_filter.1 hx).1
      have := fun z hz => ((hr.ne_of_mem_bivalent (x := x) (by simp [hx'])).1 z hz).2
      have key : ∀ n, n ≠ b → 2 * Equiv.swap y b n + 1 =
          renameSlot (2 * y + 1) (2 * b + 1) (2 * n + 1) := fun n hn => by
        by_cases h : n = y
        · simp [renameSlot, h]
        · rw [Equiv.swap_apply_of_ne_of_ne h hn, renameSlot, if_neg (by omega)]
      cases x <;> simp only [Function.comp_apply, CellItem.mapSlots, CellItem.mapIndex,
        CellItem.modifyWord, List.map_map]
      all_goals
        congr 1
        exact List.map_congr_left fun z hz => Prod.ext (key z.1 (this z hz)) rfl
  · rw [← List.map_append, ← List.filter_append] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    have hv' := hr.ne_of_mem_bivalent (x := v) (List.mem_filter.1 hv).1
    cases v <;> simp only [CellItem.mapSlots, CellItem.mapIndex, CellItem.word,
      List.not_mem_nil] at hz <;>
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz <;>
      have := hv'.1 n hn <;> simp at this ⊢ <;> omega

variable (K d) in
/-- **A disc with two slots in the second cell**: the composite is that of the cell in which `b`
takes the place of `y`. -/
theorem glueSum_absorbBivalent_swap {l : CellList α β} (hl : l.IsNodal) (hyb : y ≠ b)
    (hr : CellList.IsNodal (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post : CellList β γ))
    (hr' : CellList.IsNodal
      ((pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id))) :
        CellList β γ)) :
    glueSum K d l (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) =
      glueSum K d l
        ((pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id)))) := by
  have hmatch := matched_glueRight (α := α) (d := d) (V := pairWord l)
    (Pair := IsBivalentPair (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) a b y)
    (Kill := fun _ => False)
    (fun cs g g' ⟨_, P, Q, B, la', lb', hg, hg', _⟩ => by
      subst hg hg'
      simp only [itemsDegree, List.map_append, List.map_map, Function.comp_def,
        CellItem.degree_modifyWord_map, List.map_nil]
      simp only [List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
      rw [show (CellItem.disc [(2 * a + 1, la'), (B, lb')] : PairItem α β γ).degree d = d by
          simp [CellItem.degree, CellItem.cellDim, CellItem.detCount],
        show (CellItem.edge (2 * y + 1) (2 * a + 1) : PairItem α β γ).degree d = -d by
          simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]]
      ring)
    (fun c cs g g' hc => matched_step_absorbBivalent hyb hr hr' hc fun z hz =>
      even_of_mem_pairWord hz)
    (fun _ _ hf => hf.elim) (List.nodup_finRange β.numClosed) (isBivalentPair_joinOpen hr _)
  refine glueSum_eq_of_matched hl hr hr' (funext fun o => ?_) ?_
  · rw [inSlot, inSlot, List.filterMap_map, show CellItem.openInIndex ∘
      CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id)) = CellItem.openInIndex from
        funext fun x => by cases x <;> rfl]
    simp [List.filterMap_cons, CellItem.openInIndex]
  refine hmatch.imp (fun t ht t' ht' h => ⟨h.1, ?_⟩) fun t _ hf => hf.elim
  obtain ⟨hst, P, Q, B, la', lb', hg, hg', hPQ, hB⟩ := h.2
  have hsurf := isNodal_glueTerms hl hr d (mem_glueTerms d hl hr ht)
  set S := l.filterMap (glueLeftItem (γ := γ)
    (inSlot (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post))) with hS
  have hlow : ∀ g : List (PairItem α β γ),
      (g.map (CellItem.modifyWord (List.map (Prod.map (renameSlot (2 * y + 1) B) id)))).filterMap
          lowerItem =
        (g.filterMap lowerItem).map
          (CellItem.modifyWord (List.map (Prod.map (renameSlot (2 * y + 1) B) id))) := fun g => by
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | annulus c w => cases c <;> rfl
    | closedIn c a => cases c <;> rfl
    | openIn c a => cases c <;> rfl
    | openOut c a => cases c <;> rfl
    | _ => rfl
  have hne : 2 * y + 1 ≠ B := by
    rcases hB with rfl | ⟨hev, -⟩
    · omega
    · exact fun e => Nat.not_even_iff_odd.2 (e ▸ odd_two_mul_add_one y) hev
  simp only [hg, hg', List.filterMap_append, List.filterMap_cons, lowerItem,
    List.append_assoc, List.cons_append, List.nil_append, hlow] at hsurf ⊢
  rw [chainClass_absorb_swap hne hsurf]
  refine congrArg _ ?_
  simp only [List.map_append]
  have hswap : ∀ x ∈ P.filterMap lowerItem ++ (Q.filterMap lowerItem ++ S),
      x.modifyWord (List.map (Prod.map (Equiv.swap (2 * y + 1) B) id)) =
        x.modifyWord (List.map (Prod.map (renameSlot (2 * y + 1) B) id)) := fun x hx => by
    have h := (hsurf.ne_of_mem_bivalent hx).1
    have key : ∀ z ∈ x.word, Prod.map (Equiv.swap (2 * y + 1) B) id z =
        Prod.map (renameSlot (2 * y + 1) B) id z := fun z hz => by
      refine Prod.ext ?_ rfl
      simp only [Prod.map_fst, renameSlot]
      split
      · next e => rw [e, Equiv.swap_apply_left]
      · next e => rw [Equiv.swap_apply_of_ne_of_ne e (h z hz).2]
    cases x <;> simp only [CellItem.modifyWord] <;> congr 1 <;> exact List.map_congr_left key
  rw [List.map_congr_left fun x hx => hswap x (List.mem_append_left _ hx),
    List.map_congr_left fun x hx =>
      hswap x (List.mem_append_right _ (List.mem_append_left _ hx)),
    List.map_congr_left fun x hx =>
      hswap x (List.mem_append_right _ (List.mem_append_right _ hx))]
  congr 2
  -- the items of the first cell have even slots
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
  obtain ⟨v, -, hv⟩ := List.mem_filterMap.1 hx
  have key : ∀ w : List (ℕ × Option L),
      (w.map (Prod.map (2 * ·) id)).map (Prod.map (renameSlot (2 * y + 1) B) id) =
        w.map (Prod.map (2 * ·) id) := fun w => by
    rw [List.map_map]
    exact List.map_congr_left fun z _ => Prod.ext (if_neg (by simp; omega)) rfl
  cases v <;> simp only [glueLeftItem, reduceCtorEq, Option.some.injEq,
    Option.map_eq_some_iff] at hv <;>
    first
      | (obtain ⟨n, -, rfl⟩ := hv; rfl)
      | (subst hv; first | rfl | exact congrArg _ (key _))

variable (K d) in
/-- **Absorbing a disc with two slots in the second cell** does not change the composite. -/
theorem glueSum_absorbBivalent {l : CellList α β} (hl : l.IsNodal) (hyb : y ≠ b)
    (hr : CellList.IsNodal (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post
      : CellList β γ)) :
    glueSum K d l (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) =
      glueSum K d l
        ((pre ++ post).map (CellItem.mapEnds fun x => if x = b then y else x)) := by
  have hrel := CellRelation.absorbBivalent (d := d) pre post a b y la lb hyb
  have h₁ := hrel.isNodal hr one_ne_zero
  have e : ((pre ++ post).map (CellItem.mapEnds fun x => if x = b then y else x)).map
      (CellItem.mapSlots (Equiv.swap y b)) =
        (pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id))) := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx =>
      CellItem.mapSlots_swap_mapEnds (hr.ne_of_mem_bivalent hx).2
  rw [glueSum_absorbBivalent_swap K d hl hyb hr (e ▸ h₁.map_slots _),
    glueSum_rename K d hl h₁ (Equiv.swap y b)]
  exact congrArg _ e.symm

end CellList

end ChainFactorization
