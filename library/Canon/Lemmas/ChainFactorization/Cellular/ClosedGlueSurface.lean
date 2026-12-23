/-
The composite of two surfaces is a combination of surfaces.
-/
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueTerm
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor
import Canon.Lemmas.ChainFactorization.Cellular.PairSurface

/-!
# The composite of two surfaces consists of surfaces

While the closed boundaries of the middle object are glued one by one, the list of items stays
well formed, the circles still to be glued keep their corners, and the boundaries that stay keep
their branes.  So every term of a composite of surfaces is a surface, of the sum of the degrees.

* `ChainFactorization.CellList.IsGlueState`: what stays true during gluing.
* `ChainFactorization.CellList.IsGlueState.of_mem_glueClosed`: one step keeps it.
* `ChainFactorization.CellList.isNodal_glueTerms`: the terms are surfaces.
* `ChainFactorization.CellList.degree_glueTerms`: their degree is the sum.
-/

universe u

namespace ChainFactorization

open List CellItem

variable {L : Type u}

/-- A list split at the only entry with a given value. -/
theorem exists_split_index {A B : Type*} (φ : A → Option B) {g : List A} {v : B}
    (hn : (g.filterMap φ).Nodup) (hv : v ∈ g.filterMap φ) :
    ∃ P x Q, g = P ++ x :: Q ∧ φ x = some v ∧ ∀ y ∈ P ++ Q, φ y ≠ some v := by
  obtain ⟨x, hx, hxv⟩ := List.mem_filterMap.1 hv
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hx
  refine ⟨P, x, Q, rfl, hxv, fun y hy e => ?_⟩
  rw [List.filterMap_append, List.filterMap_cons_some hxv, List.nodup_middle,
    List.nodup_cons] at hn
  exact hn.1 (by rw [← List.filterMap_append]; exact List.mem_filterMap.2 ⟨y, hy, e⟩)

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- What is true while the closed boundaries `cs` of a pair are still to be glued. -/
structure IsGlueState (l : CellList α β) (r : CellList β γ) (cs : List (Fin β.numClosed))
    (g : List (PairItem α β γ)) : Prop where
  wellFormed : IsWellFormed g
  annulus_perm : (g.filterMap CellItem.annulusIndex).Perm
    ((List.finRange γ.numClosed).map Sum.inl ++ cs.map Sum.inr)
  closedIn_perm : ((g.filterMap CellItem.closedInIndex).map Prod.fst).Perm
    ((List.finRange α.numClosed).map Sum.inl ++ cs.map Sum.inr)
  openIn_perm : ((g.filterMap CellItem.openInIndex).map Prod.fst).Perm
    ((List.finRange α.numOpen).map Sum.inl)
  openOut_perm : ((g.filterMap CellItem.openOutIndex).map Prod.fst).Perm
    ((List.finRange γ.numOpen).map Sum.inl)
  annulus_mem : ∀ c w, CellItem.annulus (.inr c) w ∈ g →
    CellItem.annulus (.inr c) w ∈ pairList l r
  closedIn_mem : ∀ c a, CellItem.closedIn (.inr c) a ∈ g →
    CellItem.closedIn (.inr c) a ∈ pairList l r
  openIn_labels : ∀ o a, CellItem.openIn (.inl o) a ∈ g →
    braneBefore g a = some (α.src o) ∧ braneAfter g a = some (α.tgt o)
  openOut_labels : ∀ o a, CellItem.openOut (.inl o) a ∈ g →
    braneBefore g a = some (γ.tgt o) ∧ braneAfter g a = some (γ.src o)
  circle : ∀ c ∈ cs, ∀ s,
    ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      IsCircleList (boundaryStep g) s (circleCorners (pairList l r) s)
  stable : ∀ c ∈ cs, ∀ s,
    ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      ∀ x ∈ circleCorners (pairList l r) s,
        ((pairList l r).any fun y => y.isStable && y.word.any fun z => z.1 = x) = true →
          IsStableSlot g x

variable {l : CellList α β} {r : CellList β γ}

/-- The annuli of the first cell of a pair have even slots. -/
theorem even_of_annulus_pairList {c : Fin β.numClosed} {w : List (ℕ × Option L)}
    (h : CellItem.annulus (.inr c) w ∈ pairList l r) {a : ℕ} (ha : a ∈ w.map Prod.fst) :
    Even a := by
  rcases List.mem_append.1 h with h | h <;> obtain ⟨x, -, hx⟩ := List.mem_map.1 h <;>
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hx
  obtain ⟨-, rfl⟩ := hx
  simp only [List.map_map, List.mem_map] at ha
  obtain ⟨z, -, rfl⟩ := ha
  exact even_two_mul _

/-- The corners of a glued circle of a pair are odd. -/
theorem odd_of_mem_circleCorners {c : Fin β.numClosed} {s x : ℕ}
    (hs : ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s)
    (hx : x ∈ circleCorners (pairList l r) s) : Odd x := by
  obtain ⟨a, rfl, -⟩ := exists_of_lookup_closedInIndex l r hs
  obtain ⟨b, rfl, -⟩ := exists_of_mem_circleCorners l r hx
  exact odd_two_mul_add_one b

/-- The glued closed boundary of a pair is found at its slot. -/
theorem lookup_of_mem_closedIn (hr : r.IsNodal) {c : Fin β.numClosed} {a : ℕ}
    (h : CellItem.closedIn (.inr c) a ∈ pairList l r) :
    ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some a := by
  obtain ⟨x, hx, hxa⟩ : ∃ x ∈ r, (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr
      Sum.inl = (CellItem.closedIn (.inr c) a : PairItem α β γ) := by
    rcases List.mem_append.1 h with h | h <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    · exact ⟨x, hx, e⟩
    · cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at e
  cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxa
  obtain ⟨rfl, rfl⟩ := hxa
  rw [lookup_closedInIndex_pairList, lookup_eq_some_of_mem
    (hr.closedIn_perm.nodup_iff.2 (List.nodup_finRange _)) (List.mem_filterMap.2 ⟨_, hx, rfl⟩)]
  rfl

namespace IsGlueState

variable {cs : List (Fin β.numClosed)} {g : List (PairItem α β γ)} (h : IsGlueState l r cs g)
include h

/-- A boundary still to be glued is an item. -/
theorem closedIn_of_lookup (hr : r.IsNodal) {c : Fin β.numClosed} (hc : c ∈ cs) {s : ℕ}
    (hs : ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s) :
    CellItem.closedIn (.inr c) s ∈ g := by
  obtain ⟨p, hp, hpc⟩ := List.mem_map.1 (h.closedIn_perm.mem_iff.2
    (List.mem_append_right _ (List.mem_map_of_mem (f := Sum.inr) hc)))
  obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
  cases x <;> simp [CellItem.closedInIndex] at hxp
  subst hxp
  simp only at hpc
  subst hpc
  obtain rfl := Option.some.inj ((lookup_of_mem_closedIn hr (h.closedIn_mem _ _ hx)).symm.trans hs)
  exact hx

/-- The corners still to be glued are slots. -/
theorem corner_mem_slots (hr : r.IsNodal) {c : Fin β.numClosed} (hc : c ∈ cs) {s x : ℕ}
    (hs : ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s)
    (hx : x ∈ circleCorners (pairList l r) s) : x ∈ itemSlots g :=
  (h.circle c hc s hs).forall_mem
    (h.wellFormed.end_mem_slots (h.closedIn_of_lookup hr hc hs) List.mem_cons_self)
    (fun _ => h.wellFormed.boundaryStep_mem) x hx

end IsGlueState

/-- **Gluing a closed boundary keeps the state**, and the degree. -/
theorem IsGlueState.of_mem_glueClosed (hr : r.IsNodal) {d : ℤ} {c : Fin β.numClosed}
    {cs : List (Fin β.numClosed)} {t t' : ℤ × List (PairItem α β γ)}
    (h : IsGlueState l r (c :: cs) t.2) (hcs : (c :: cs).Nodup)
    (ht : t' ∈ glueClosed d (pairList l r) c t) :
    IsGlueState l r cs t'.2 ∧ itemsDegree d t'.2 = itemsDegree d t.2 := by
  obtain ⟨e, g⟩ := t
  simp only at h ⊢
  obtain ⟨hc, -⟩ := List.nodup_cons.1 hcs
  have hnd : ∀ n : ℕ, ((List.finRange n).map Sum.inl ++ (c :: cs).map Sum.inr :
      List (Fin n ⊕ Fin β.numClosed)).Nodup := fun n =>
    List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
      (hcs.map Sum.inr_injective) fun x hx hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, -, e⟩ := List.mem_map.1 hy
        simp at e
  -- the annulus
  obtain ⟨pre, x, post, hg, hxc, hpp⟩ := exists_split_index CellItem.annulusIndex
    (h.annulus_perm.nodup_iff.2 (hnd _))
    (h.annulus_perm.mem_iff.2 (List.mem_append_right _ (List.mem_cons_self (a := Sum.inr c))))
  obtain ⟨w, rfl⟩ : ∃ w, CellItem.annulus (.inr c) w = x := by
    cases x <;> simp [CellItem.annulusIndex] at hxc
    exact ⟨_, by rw [hxc]⟩
  subst hg
  have hann : CellItem.annulus (.inr c) w ∈ pre ++ CellItem.annulus (.inr c) w :: post := by simp
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, w = first :: rest :=
    List.exists_cons_of_ne_nil (h.wellFormed.annulus_ne_nil _ _ hann)
  have heven : ∀ a ∈ (first :: rest).map Prod.fst, Even a :=
    fun a ha => even_of_annulus_pairList (h.annulus_mem _ _ hann) ha
  cases hs : ((pairList l r).filterMap CellItem.closedInIndex).lookup (Sum.inr c) with
  | none => simp [glueClosed, hs] at ht
  | some s =>
  -- the closed boundary and the other items
  set G₀ := pre ++ CellItem.annulus (Sum.inr c) (first :: rest) :: post with hG₀
  have hclosed := h.closedIn_of_lookup hr List.mem_cons_self hs
  obtain ⟨P, y, Q, hPQ, hyc, hPQc⟩ := exists_split_index
    (fun x : PairItem α β γ => x.closedInIndex.map Prod.fst) (g := pre ++ post) (v := Sum.inr c)
    (by
      refine (List.map_filterMap ▸ (h.closedIn_perm.nodup_iff.2 (hnd _))).sublist ?_
      exact (List.Sublist.append (List.Sublist.refl pre) (List.sublist_cons_self _ _)).filterMap _)
    (List.mem_filterMap.2 ⟨CellItem.closedIn (.inr c) s, by
      rcases List.mem_append.1 hclosed with hm | hm
      · exact List.mem_append_left _ hm
      · rcases List.mem_cons.1 hm with hm | hm
        · cases hm
        · exact List.mem_append_right _ hm, rfl⟩)
  set R := (pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c)
    with hRdef
  have hR : R = P ++ Q := by
    rw [hRdef, hPQ, List.filter_append,
      List.filter_cons_of_neg (by simp [(bne_some_inr_false _ _).2 hyc]),
      List.filter_eq_self.2 fun a ha => (bne_some_inr _ _).2 (hPQc a (List.mem_append_left _ ha)),
      List.filter_eq_self.2 fun a ha => (bne_some_inr _ _).2 (hPQc a (List.mem_append_right _ ha))]
  have hy : y = CellItem.closedIn (.inr c) s := by
    have hym : y ∈ G₀ := by
      have : y ∈ pre ++ post := by rw [hPQ]; simp
      rcases List.mem_append.1 this with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
    cases y <;> simp [CellItem.closedInIndex] at hyc
    subst hyc
    obtain rfl := Option.some.inj
      ((lookup_of_mem_closedIn hr (h.closedIn_mem _ _ hym)).symm.trans hs)
    rfl
  subst hy
  set G := withCircle (Sum.inr c) first rest (Sum.inr c) s R with hG
  have hperm : G₀.Perm G := by
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [hPQ, hR]
    exact List.perm_middle
  obtain ⟨hnext, hopp, hafter⟩ := h.wellFormed.perm_data hperm
  have hstep : boundaryStep G = boundaryStep G₀ := by
    rw [boundaryStep, boundaryStep, hnext, hopp]
  have hbefore : braneBefore G = braneBefore G₀ :=
    funext fun a => by rw [braneBefore, braneBefore, hnext, hafter]
  have hcirc := h.circle c List.mem_cons_self s hs
  have hdis : ∀ x ∈ circleCorners (pairList l r) s, x ∉ (first :: rest).map Prod.fst :=
    fun x hx hm => Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs hx) (heven x hm)
  have hn : (itemSlots (pre ++ post)).Nodup := by
    refine List.Nodup.sublist ?_ h.wellFormed.nodup_slots
    exact (((List.Sublist.append (List.Sublist.refl pre)
      (List.sublist_cons_self _ post)).flatMap _).map _)
  -- the term
  have hmem := List.mem_map_of_mem (f := Prod.snd) ht
  rw [hG₀, map_snd_glueClosed d hs (fun y hy => hpp y (List.mem_append_left _ hy)) hcirc.nodup
    (fun x hx hm => hdis x hx (List.mem_cons_of_mem _ hm)) hn] at hmem
  obtain ⟨pieces, hp, hterm⟩ := List.mem_map.1 hmem
  have hlen : pieces.length = (circleCorners (pairList l r) s).length := by
    rw [length_of_mem_distributions hp, List.length_map]
  set blocks := (circleCorners (pairList l r) s).zip pieces with hblocks
  have hkeys : blocks.map Prod.fst = circleCorners (pairList l r) s := List.map_fst_zip hlen.ge
  have hins : IsCircleInsertion (Sum.inr c) first rest (Sum.inr c) s R blocks := by
    refine ⟨h.wellFormed.perm hperm, ?_, ?_, ?_⟩
    · rw [← hG, hstep, hkeys]
      exact hcirc
    · rw [hblocks, List.flatMap, List.map_snd_zip hlen.le, (mem_distributions.1 hp).2]
    · rw [hkeys]
      exact hdis
  rw [← hRdef] at hterm
  have hother : ∀ c' ∈ cs, ∀ s',
      ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c') = some s' →
      ∀ x ∈ circleCorners (pairList l r) s', x ∉ blocks.map Prod.fst ∧ x ∈ itemSlots R := by
    intro c' hc' s' hs' x hx
    have hxk : x ∉ blocks.map Prod.fst := by
      rw [hkeys]
      exact fun hx' => hc (eq_of_mem_circleCorners l hr hs' hs hx hx' ▸ hc')
    refine ⟨hxk, ?_⟩
    have hxG := h.corner_mem_slots hr (List.mem_cons_of_mem _ hc') hs' hx
    replace hxG : x ∈ itemSlots G :=
      ((hperm.flatMap_right CellItem.word).map Prod.fst).mem_iff.1 hxG
    rw [hG, IsCircleInsertion.itemSlots_before] at hxG
    exact (List.mem_append.1 hxG).resolve_left fun hm =>
      Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs' hx) (heven x hm)
  have hidx : ∀ {B : Type} (φ : PairItem α β γ → Option B),
      (∀ f x, φ (x.modifyWord f) = φ x) →
      t'.2.filterMap φ = R.filterMap φ := fun φ hφ => by
    rw [← hterm, insertCircle, List.filterMap_map]
    exact List.filterMap_congr fun x _ => hφ _ x
  have hlift : ∀ {y}, y ∈ t'.2 → ∃ x ∈ R, x ∈ G₀ ∧
      x.modifyWord (fun w => w.flatMap (expandSlot s first blocks)) = y := fun {y} hy => by
    rw [← hterm] at hy
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hy
    exact ⟨x, hx, hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), e⟩
  have hone : ∀ {B : Type} (φ : PairItem α β γ → Option B) {M : List B},
      (G₀.filterMap φ).Perm M →
      φ (CellItem.annulus (.inr c) (first :: rest)) = none →
      φ (CellItem.closedIn (.inr c) s) = none → (R.filterMap φ).Perm M := fun φ _ hM h₁ h₂ => by
    have := ((hperm.filterMap φ).symm.trans hM)
    rwa [hG, withCircle, List.filterMap_cons_none h₁, List.filterMap_cons_none h₂] at this
  refine ⟨⟨hterm ▸ hins.isWellFormed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hidx _ fun f x => by cases x <;> rfl]
    have := (hperm.filterMap CellItem.annulusIndex).symm.trans h.annulus_perm
    rw [hG, withCircle, List.filterMap_cons, List.filterMap_cons, List.map_cons] at this
    simp only [CellItem.annulusIndex] at this
    exact (this.trans List.perm_middle).cons_inv
  · rw [List.map_filterMap, hidx _ fun f x => by cases x <;> rfl]
    have := (hperm.filterMap CellItem.closedInIndex).map Prod.fst |>.symm.trans h.closedIn_perm
    rw [hG, withCircle, List.filterMap_cons, List.filterMap_cons] at this
    simp only [CellItem.closedInIndex, List.map_cons, List.map_filterMap] at this
    exact (this.trans List.perm_middle).cons_inv
  · rw [List.map_filterMap, hidx _ fun f x => by cases x <;> rfl]
    exact hone _ (by simpa only [List.map_filterMap] using h.openIn_perm) rfl rfl
  · rw [List.map_filterMap, hidx _ fun f x => by cases x <;> rfl]
    exact hone _ (by simpa only [List.map_filterMap] using h.openOut_perm) rfl rfl
  · intro c' w' hw'
    obtain ⟨x, -, hxG, hxy⟩ := hlift hw'
    cases x <;> simp [CellItem.modifyWord] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    have hmem' := h.annulus_mem _ _ hxG
    convert hmem' using 2
    refine (List.flatMap_congr fun z hz => ?_).trans (List.flatMap_singleton' _)
    refine IsCircleInsertion.expandSlot_of_notMem fun hk => ?_
    exact Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs (hkeys ▸ hk))
      (even_of_annulus_pairList hmem' (List.mem_map_of_mem hz))
  · intro c' a ha
    obtain ⟨x, -, hxG, hxy⟩ := hlift ha
    cases x <;> simp [CellItem.modifyWord] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    exact h.closedIn_mem _ _ hxG
  · intro o a ha
    obtain ⟨x, hx, hxG, hxy⟩ := hlift ha
    cases x <;> simp [CellItem.modifyWord] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨h₁, h₂⟩ := hins.brane_eq_of_ends hx rfl
    rw [← hterm, h₁, h₂, ← hG, hbefore, hafter]
    exact h.openIn_labels _ _ hxG
  · intro o a ha
    obtain ⟨x, hx, hxG, hxy⟩ := hlift ha
    cases x <;> simp [CellItem.modifyWord] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨h₁, h₂⟩ := hins.brane_eq_of_ends hx rfl
    rw [← hterm, h₁, h₂, ← hG, hbefore, hafter]
    exact h.openOut_labels _ _ hxG
  · intro c' hc' s' hs'
    have hC := h.circle c' (List.mem_cons_of_mem _ hc') s' hs'
    refine ⟨hC.head, hC.nodup, fun x hx => ?_⟩
    obtain ⟨hxk, hxR⟩ := hother c' hc' s' hs' x hx
    rw [← hterm, boundaryStep_apply, hins.nextSlot_off hxR hxk,
      IsCircleInsertion.oppositeEnd_insertCircle (e := Sum.inr c) (rest := rest) (ci := Sum.inr c),
      ← boundaryStep_apply, ← hG, hstep]
    exact hC.step x hx
  · intro c' hc' s' hs' x hx hroom
    obtain ⟨hxk, hxR⟩ := hother c' hc' s' hs' x hx
    obtain ⟨i, hi, hix⟩ := CellItem.mem_itemSlots.1 hxR
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hix
    have hist : i.isStable = true :=
      (h.stable c' (List.mem_cons_of_mem _ hc') s' hs' z.1 hx hroom).2 i
        (hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))) hix
    have hi' : i.modifyWord (fun w => w.flatMap (expandSlot s first blocks)) ∈ t'.2 :=
      hterm ▸ List.mem_map_of_mem hi
    have hzi : z.1 ∈ (i.modifyWord
        fun w => w.flatMap (expandSlot s first blocks)).word.map Prod.fst := by
      rw [word_modifyWord_flatMap]
      exact List.mem_map_of_mem (List.mem_flatMap.2
        ⟨z, hz, by rw [IsCircleInsertion.expandSlot_of_notMem hxk]; simp⟩)
    refine ⟨⟨_, hi', hzi⟩, fun y hy hyx => ?_⟩
    have hnd' : (t'.2.flatMap fun x => x.word.map Prod.fst).Nodup := by
      have := hins.nodup_itemSlots
      rwa [hterm, itemSlots, List.map_flatMap] at this
    obtain rfl := eq_of_mem_word hnd' hy hi' hyx hzi
    have hlen' : ∀ w : List (ℕ × Option L),
        w.length ≤ (w.flatMap (expandSlot s first blocks)).length := fun w => by
      induction w with
      | nil => simp
      | cons a w ih => simp [expandSlot]; omega
    cases i <;> simp [CellItem.isStable] at hist <;>
      simp [CellItem.isStable, CellItem.modifyWord]
    exact hist.trans (by simpa [List.length_flatMap] using hlen' _)
  · refine degree_glueClosed d (pairList l r) c (e, G₀) (fun s' hs' x hx hroom => ?_) ?_ ht
    · have hst := h.stable c List.mem_cons_self s' hs' x hx hroom
      obtain ⟨⟨i, hi, hix⟩, hall⟩ := hst
      refine ⟨⟨i, List.mem_filter.2 ⟨hi, (bne_some_inr _ _).2 fun hi' => ?_⟩, hix⟩,
        fun j hj => hall j (List.mem_filter.1 hj).1⟩
      have : i = CellItem.annulus (.inr c) (first :: rest) := by
        rcases List.mem_append.1 hi with hm | hm
        · exact absurd hi' (hpp i (List.mem_append_left _ hm))
        · rcases List.mem_cons.1 hm with hm | hm
          · exact hm
          · exact absurd hi' (hpp i (List.mem_append_right _ hm))
      subst this
      exact Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs' hx) (heven x hix)
    · have htake : G₀.dropWhile (fun x => x.annulusIndex != some (Sum.inr c)) =
          CellItem.annulus (.inr c) (first :: rest) :: post := by
        rw [hG₀, List.dropWhile_append_of_pos fun y hy =>
          (bne_some_inr _ _).2 (hpp y (List.mem_append_left _ hy)), List.dropWhile_cons_of_neg]
        simp [(bne_some_inr_false _ _).2 (rfl : (CellItem.annulus (.inr c) (first :: rest) :
          PairItem α β γ).annulusIndex = some (.inr c))]
      simp only [htake, List.tail_cons]
      exact fun y hy => hpp y (List.mem_append_right _ hy)

variable (hl : l.IsNodal) (hr : r.IsNodal)
include hl hr

/-- The pair with its open boundaries joined is a state. -/
theorem isGlueState_joinOpen :
    IsGlueState l r (List.finRange β.numClosed) (joinOpen (pairList l r)) := by
  have hg₀ := isWellFormed_pairList hl hr
  have hjoin : ∀ {B : Type} (φ : PairItem α β γ → Option B),
      (∀ o a, φ (.openIn (.inr o) a) = none) → (∀ o a, φ (.openOut (.inr o) a) = none) →
      (∀ a b, φ (.edge a b) = none) →
      (joinOpen (pairList l r)).filterMap φ = (pairList l r).filterMap φ := fun φ h₁ h₂ h₃ => by
    rw [joinOpen, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    rcases x with v | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
    case openIn.inr => simp [h₁]
    case openOut.inr =>
      cases hlk : ((pairList l r).filterMap CellItem.openInIndex).lookup (Sum.inr o) <;>
        simp [hlk, h₂, h₃]
    all_goals rfl
  refine ⟨isWellFormed_joinOpen_pairList hl hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hjoin _ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl, pairList,
      List.filterMap_append, List.filterMap_map, List.filterMap_map]
    refine List.Perm.trans (List.Perm.of_eq ?_)
      ((hr.annulus_perm.map Sum.inl).append (hl.annulus_perm.map Sum.inr))
    simp only [List.map_filterMap]
    congr 1 <;> refine List.filterMap_congr fun x _ => ?_ <;> cases x <;> rfl
  · rw [hjoin _ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl, pairList,
      List.filterMap_append, List.map_append, List.filterMap_map, List.filterMap_map]
    refine List.Perm.trans (List.Perm.of_eq ?_)
      (((hr.closedIn_perm.map Sum.inr).append (hl.closedIn_perm.map Sum.inl)).trans
        List.perm_append_comm)
    simp only [List.map_filterMap]
    congr 1 <;> refine List.filterMap_congr fun x _ => ?_ <;> cases x <;> rfl
  · rw [joinOpen, List.filterMap_filterMap, pairList, List.filterMap_append, List.map_append,
      List.filterMap_map, List.filterMap_map, List.map_filterMap, List.map_filterMap]
    refine List.Perm.trans (List.Perm.of_eq ?_) (hl.openIn_perm.map Sum.inl)
    rw [List.filterMap_eq_nil_iff.2 fun x _ => by cases x <;> rfl, List.nil_append,
      List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | openOut o a =>
      simp only [Function.comp_apply, CellItem.mapSlots, CellItem.mapIndex]
      split <;> rfl
    | _ => rfl
  · rw [joinOpen, List.filterMap_filterMap]
    have key := lookup_openInIndex_pairList l r
    generalize (pairList l r).filterMap CellItem.openInIndex = T at key ⊢
    rw [pairList, List.filterMap_append, List.map_append, List.filterMap_map, List.filterMap_map,
      List.filterMap_eq_nil_iff (l := l) |>.2 fun x _ => ?_, List.map_nil, List.append_nil]
    · refine List.Perm.trans (List.Perm.of_eq ?_) (hr.openOut_perm.map Sum.inl)
      simp only [List.map_filterMap]
      exact List.filterMap_congr fun x _ => by cases x <;> rfl
    · cases x with
      | openOut o a =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hr.isSome_inSlot o)
        simp [CellItem.mapSlots, CellItem.mapIndex, key o, hv, CellItem.openOutIndex]
      | _ => rfl
  · intro c w hw
    exact (mem_joinOpen hw).elim (·.1) fun ⟨_, _, _, e, _⟩ => by simp at e
  · intro c a ha
    exact (mem_joinOpen ha).elim (·.1) fun ⟨_, _, _, e, _⟩ => by simp at e
  · intro o a ha
    have hm : CellItem.openIn (.inl o) a ∈ pairList l r :=
      (mem_joinOpen ha).elim (·.1) fun ⟨_, _, _, e, _⟩ => by simp at e
    rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 hm <;>
      cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h₁, h₂⟩ := brane_pairList_even hl hr
      (hl.isWellFormed.end_mem_slots hx List.mem_cons_self)
    rw [braneBefore_joinOpen, braneAfter_joinOpen, h₁, h₂]
    exact hl.openIn_labels _ _ hx
  · intro o a ha
    have hm : CellItem.openOut (.inl o) a ∈ pairList l r :=
      (mem_joinOpen ha).elim (·.1) fun ⟨_, _, _, e, _⟩ => by simp at e
    rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 hm <;>
      cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h₁, h₂⟩ := brane_pairList_odd hl hr
      (hr.isWellFormed.end_mem_slots hx List.mem_cons_self)
    rw [braneBefore_joinOpen, braneAfter_joinOpen, h₁, h₂]
    exact hr.openOut_labels _ _ hx
  · intro c _ s hs
    have hcl : CellItem.closedIn (.inr c) s ∈ pairList l r := by
      obtain ⟨a, rfl, ha⟩ := exists_of_lookup_closedInIndex l r hs
      obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.1 ha
      cases x <;> simp [CellItem.closedInIndex] at hxa
      obtain ⟨rfl, rfl⟩ := hxa
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, hx, rfl⟩)
    have hC := isCircleList_circleCorners hg₀ (hg₀.end_mem_slots hcl List.mem_cons_self)
    have hcorner := hC.forall_mem
      (P := fun x => x ∈ itemSlots (pairList l r) ∧ braneAfter (pairList l r) x = none)
      ⟨hg₀.end_mem_slots hcl List.mem_cons_self, (hg₀.closedIn_labels _ _ hcl).2⟩
      fun x hx => ⟨hg₀.boundaryStep_mem hx.1, (hg₀.step_of_none hx.1 hx.2).1⟩
    exact ⟨hC.head, hC.nodup, fun x hx => (boundaryStep_joinOpen hg₀
      (nodup_openInIndex_pairList hl hr) (innerOpen_perm_pairList hl hr) (hcorner x hx).1
      (hcorner x hx).2).trans (hC.step x hx)⟩
  · intro c _ s _ x _ hroom
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hroom
    obtain ⟨y, hy, hys, p, hp, rfl⟩ := hroom
    have hpy : p.1 ∈ y.word.map Prod.fst := List.mem_map_of_mem hp
    refine ⟨⟨y, mem_joinOpen_of_mem hy (fun o a e => by subst e; simp [CellItem.word] at hp)
      (fun o a e => by subst e; simp [CellItem.word] at hp), hpy⟩, fun z hz hpz => ?_⟩
    rcases mem_joinOpen hz with ⟨hz', -⟩ | ⟨o, a, b, rfl, -⟩
    · have hnd : ((pairList l r).flatMap fun x => x.word.map Prod.fst).Nodup := by
        have := hg₀.nodup_slots
        rwa [itemSlots, List.map_flatMap] at this
      rw [eq_of_mem_word hnd hz' hy hpz hpy]
      exact hys
    · simp [CellItem.word] at hpz

omit hl in
/-- Gluing the boundaries one after another keeps the state and the degree. -/
theorem IsGlueState.foldl {d k : ℤ} : ∀ (cs : List (Fin β.numClosed))
    (ts : List (ℤ × List (PairItem α β γ))), cs.Nodup →
    (∀ t ∈ ts, IsGlueState l r cs t.2 ∧ itemsDegree d t.2 = k) →
    ∀ t ∈ cs.foldl (fun ts c => ts.flatMap (glueClosed d (pairList l r) c)) ts,
      IsGlueState l r [] t.2 ∧ itemsDegree d t.2 = k
  | [], _, _, hts => hts
  | c :: cs, ts, hcs, hts => by
    refine IsGlueState.foldl cs _ (List.nodup_cons.1 hcs).2 fun t ht => ?_
    obtain ⟨u, hu, htu⟩ := List.mem_flatMap.1 ht
    obtain ⟨h₁, h₂⟩ := hts u hu
    obtain ⟨h₃, h₄⟩ := h₁.of_mem_glueClosed hr hcs htu
    exact ⟨h₃, h₄.trans h₂⟩

omit hl hr in
/-- A state with nothing left to glue lowers to a surface of the same degree. -/
theorem IsGlueState.isNodal {d : ℤ} {g : List (PairItem α β γ)} (h : IsGlueState l r [] g) :
    IsNodal (g.filterMap lowerItem : CellList α γ) ∧
      degree (g.filterMap lowerItem : CellList α γ) d = itemsDegree d g := by
  set up : CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen) →
      PairItem α β γ := fun x => (x.mapSlots id).mapIndex Sum.inl Sum.inl Sum.inl Sum.inl with hup
  have hlow : ∀ y ∈ g, (lowerItem y).map up = some y := by
    intro y hy
    rcases y with v | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
    case annulus.inr =>
      have := h.annulus_perm.mem_iff.1 (List.mem_filterMap.2 ⟨_, hy, rfl⟩)
      simp at this
    case closedIn.inr =>
      have := h.closedIn_perm.mem_iff.1
        (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hy, rfl⟩ : (Sum.inr c, a) ∈ _))
      simp at this
    case openIn.inr =>
      have := h.openIn_perm.mem_iff.1
        (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hy, rfl⟩ : (Sum.inr o, a) ∈ _))
      simp at this
    case openOut.inr =>
      have := h.openOut_perm.mem_iff.1
        (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hy, rfl⟩ : (Sum.inr o, a) ∈ _))
      simp at this
    all_goals simp [lowerItem, hup, CellItem.mapSlots, CellItem.mapIndex]
  obtain ⟨L₀, hL⟩ : ∃ L₀, g.filterMap lowerItem = L₀ := ⟨_, rfl⟩
  have hmap : g = L₀.map up := by
    rw [← hL, List.map_filterMap, List.filterMap_congr hlow, List.filterMap_some]
  rw [hL]
  subst hmap
  have hid : Function.Injective (id : ℕ → ℕ) := Function.injective_id
  have hslots : itemSlots (L₀.map up) = slots L₀ := by
    rw [hup, itemSlots_map, List.map_id]
    rfl
  have hlab : ∀ a, labelAfter L₀ a = braneAfter (L₀.map up) a ∧
      labelBefore L₀ a = braneBefore (L₀.map up) a ∧
      faceStep L₀ a = boundaryStep (L₀.map up) a := fun a => by
    refine ⟨(braneAfter_map hid _ _ _ _ L₀ a).symm, (braneBefore_map hid _ _ _ _ L₀ a).symm, ?_⟩
    have h1 : nextSlot (L₀.map up) a = nextSlot L₀ a := nextSlot_map hid _ _ _ _ L₀ a
    rw [boundaryStep_apply, h1]
    exact (oppositeEnd_map hid _ _ _ _ L₀ _).symm
  have hface : faceStep L₀ = boundaryStep (L₀.map up) := Equiv.ext fun a => (hlab a).2.2
  have hw := h.wellFormed
  have hmem : ∀ {x}, x ∈ L₀ → up x ∈ L₀.map up := fun hx => List.mem_map_of_mem hx
  have hperm : ∀ {A B : Type} {φ : _ → Option A} {ψ : PairItem α β γ → Option (A ⊕ B)}
      {M : List A}, ((L₀.map up).filterMap ψ).Perm (M.map Sum.inl) →
      (∀ x, ψ (up x) = (φ x).map Sum.inl) → (L₀.filterMap φ).Perm M := fun {A B φ ψ M} hp he => by
    simp only [List.filterMap_map, Function.comp_def, he, ← List.map_filterMap] at hp
    exact (List.map_perm_map_iff Sum.inl_injective).1 hp
  refine ⟨⟨hslots ▸ hw.nodup_slots, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := hw.ends_perm
    rw [hslots, List.flatMap_map] at this
    refine (List.Perm.of_eq (List.flatMap_congr fun x _ => ?_)).trans this
    simp [hup, ends_mapSlots_mapIndex]
  · exact hperm (by simpa only [List.map_nil, List.append_nil] using h.annulus_perm)
      fun x => by cases x <;> rfl
  · rw [List.map_filterMap]
    exact hperm (ψ := fun x => x.closedInIndex.map Prod.fst)
      (by simpa only [List.map_nil, List.append_nil, List.map_filterMap] using
        h.closedIn_perm)
      fun x => by cases x <;> rfl
  · rw [List.map_filterMap]
    exact hperm (ψ := fun x => x.openInIndex.map Prod.fst)
      (by simpa only [List.map_nil, List.append_nil, List.map_filterMap] using
        h.openIn_perm)
      fun x => by cases x <;> rfl
  · rw [List.map_filterMap]
    exact hperm (ψ := fun x => x.openOutIndex.map Prod.fst)
      (by simpa only [List.map_nil, List.append_nil, List.map_filterMap] using
        h.openOut_perm)
      fun x => by cases x <;> rfl
  · intro w hx
    simpa [hup, CellItem.mapSlots, CellItem.mapIndex] using hw.disc_ne_nil _ (hmem hx)
  · intro c w hx
    simpa [hup, CellItem.mapSlots, CellItem.mapIndex] using hw.annulus_ne_nil _ _ (hmem hx)
  · intro a b hx
    simpa [(hlab _).1, (hlab _).2.1] using hw.edge_labels a b (hmem hx)
  · intro o a hx
    simpa [(hlab _).1, (hlab _).2.1] using h.openIn_labels o a (hmem hx)
  · intro o a hx
    simpa [(hlab _).1, (hlab _).2.1] using h.openOut_labels o a (hmem hx)
  · intro c a hx
    simpa [(hlab _).1, (hlab _).2.1] using hw.closedIn_labels (Sum.inl c) a (hmem hx)
  · intro a ha hn
    rw [(hlab a).1] at hn
    obtain ⟨c, b, hb, hab⟩ := hw.closed_face a (hslots ▸ ha) hn
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hb
    cases x <;> simp [hup, CellItem.mapSlots, CellItem.mapIndex] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨_, mem_closedInSlots.2 ⟨_, hx⟩, hface ▸ hab⟩
  · intro a ha b hb hab
    obtain ⟨c, hc⟩ := mem_closedInSlots.1 ha
    obtain ⟨c', hc'⟩ := mem_closedInSlots.1 hb
    exact hw.closed_face_unique (Sum.inl c) a (hmem hc) (Sum.inl c') b (hmem hc') (hface ▸ hab)
  · simp [degree, itemsDegree, hup, List.map_map, Function.comp_def]

/-- **The terms of a composite of surfaces are surfaces of the sum of the degrees.** -/
theorem isNodal_degree_glueTerms (d : ℤ) {t : ℤ × CellList α γ} (ht : t ∈ glueTerms d l r) :
    t.2.IsNodal ∧ t.2.degree d = l.degree d + r.degree d := by
  rw [glueTerms] at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  obtain ⟨h₁, h₂⟩ := IsGlueState.foldl hr (List.finRange β.numClosed) _ (List.nodup_finRange _)
    (k := l.degree d + r.degree d) (fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      exact ⟨isGlueState_joinOpen hl hr, by rw [degree_joinOpen, degree_pairList]⟩) u hu
  obtain ⟨h₃, h₄⟩ := h₁.isNodal (d := d)
  exact ⟨h₃, h₄.trans h₂⟩

/-- **The terms of a composite of surfaces are surfaces.** -/
theorem isNodal_glueTerms (d : ℤ) {t : ℤ × CellList α γ} (ht : t ∈ glueTerms d l r) :
    t.2.IsNodal :=
  (isNodal_degree_glueTerms hl hr d ht).1

/-- **The terms of a composite of surfaces have the sum of the degrees.** -/
theorem degree_glueTerms (d : ℤ) {t : ℤ × CellList α γ} (ht : t ∈ glueTerms d l r) :
    t.2.degree d = l.degree d + r.degree d :=
  (isNodal_degree_glueTerms hl hr d ht).2

end CellList

end ChainFactorization
