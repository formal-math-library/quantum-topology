/-
Grafting the open part of a cell gives the cell back.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.NormalOrder

/-!
# Grafting after cutting

The open part of a cell grafted onto standard annuli carries, at every slot of an annulus, a
strip between that slot and the annulus.  Absorbing all these strips gives the cell with its
annuli sorted to the front, so grafting the cut gives back the cell with the sign `cutSign`.

* `ChainFactorization.chainClass_absorb_pairs`: absorbing a block of strips at edges.
* `ChainFactorization.CellList.chainClass_eq_graft_cut`: grafting after cutting.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- A disc with two slots followed by an edge at its first slot, with slots `(A, B, y)`. -/
def absorbPair (z : (ℕ × ℕ × ℕ) × Option L × Option L) : CellList α β :=
  [.disc [(z.1.1, z.2.1), (z.1.2.1, z.2.2)], .edge z.1.2.2 z.1.1]

/-- **Absorbing a block of discs with two slots at their edges**, all at once. -/
theorem chainClass_absorb_pairs :
    ∀ (S : List ((ℕ × ℕ × ℕ) × Option L × Option L)) (R : CellList α β) (ρ : ℕ → ℕ),
      (S.map fun z => z.1.2.1).Nodup →
      (∀ z ∈ S, ∀ z' ∈ S, z.1.1 ≠ z'.1.2.1 ∧ z.1.2.2 ≠ z'.1.2.1) →
      (∀ z ∈ S, ρ z.1.2.1 = z.1.2.2) → (∀ x, (∀ z ∈ S, x ≠ z.1.2.1) → ρ x = x) →
      CellList.IsNodal (S.flatMap absorbPair ++ R) →
      chainClass K d (S.flatMap absorbPair ++ R) = chainClass K d (R.map (CellItem.mapEnds ρ)) ∧
        CellList.IsNodal (R.map (CellItem.mapEnds ρ)) := by
  intro S
  induction S with
  | nil =>
    intro R ρ _ _ _ hρ hs
    have e : R.map (CellItem.mapEnds ρ) = R := by
      refine (List.map_congr_left fun x _ => ?_).trans (List.map_id R)
      cases x <;> simp [CellItem.mapEnds, hρ _ (fun z hz => absurd hz (by simp))]
    rw [e]
    exact ⟨rfl, hs⟩
  | cons z S ih =>
    obtain ⟨⟨A, B, y⟩, la, lb⟩ := z
    intro R ρ hnd hsep hρ hid hs
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hyB : y ≠ B := (hsep _ List.mem_cons_self _ List.mem_cons_self).2
    have hρB : ρ B = y := hρ _ List.mem_cons_self
    have hρy : ρ y = y := hid y fun z hz => (hsep _ List.mem_cons_self z hz).2
    set f : ℕ → ℕ := fun x => if x = B then y else x with hf
    have hS : (S.flatMap (absorbPair (α := α) (β := β))).map (CellItem.mapEnds f) =
        S.flatMap absorbPair := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun z hz => ?_
      have h := hsep z (List.mem_cons_of_mem _ hz) ((A, B, y), la, lb) List.mem_cons_self
      simp [absorbPair, CellItem.mapEnds, hf, h.1, h.2]
    have hsplit : ((A, B, y), la, lb) :: S = [((A, B, y), la, lb)] ++ S := rfl
    have hlist : (((A, B, y), la, lb) :: S).flatMap absorbPair ++ R =
        ([] : CellList α β) ++ .disc [(A, la), (B, lb)] :: .edge y A ::
          (S.flatMap absorbPair ++ R) := by
      simp [absorbPair]
    rw [hlist] at hs ⊢
    have rel := CellRelation.absorbBivalent (d := d) [] (S.flatMap absorbPair ++ R) A B y la lb hyB
    obtain ⟨e, hs'⟩ := chainClass_step (K := K) (d := d) (c := 1) hs rel
    simp only [← hf, List.nil_append, List.map_append, hS] at e hs'
    obtain ⟨e', hs''⟩ := ih (R.map (CellItem.mapEnds f)) (fun x => if x = B then x else ρ x) hnd.2
      (fun z hz z' hz' => hsep z (List.mem_cons_of_mem _ hz) z' (List.mem_cons_of_mem _ hz'))
      (fun z hz => by
        rw [if_neg fun h : z.1.2.1 = B => hnd.1 (h ▸ List.mem_map_of_mem hz)]
        exact hρ z (List.mem_cons_of_mem _ hz))
      (fun x hx => by
        split_ifs with h
        · rfl
        · exact hid x fun z hz => by
            rcases List.mem_cons.1 hz with rfl | hz
            · exact h
            · exact hx z hz)
      hs'
    have hcomp : (R.map (CellItem.mapEnds f)).map
        (CellItem.mapEnds fun x => if x = B then x else ρ x) = R.map (CellItem.mapEnds ρ) := by
      rw [List.map_map]
      have key : ∀ x, (if f x = B then f x else ρ (f x)) = ρ x := fun x => by
        by_cases h : x = B <;> simp [hf, h, hyB, hρy, hρB]
      exact List.map_congr_left fun x _ => by cases x <;> simp [CellItem.mapEnds, key]
    rw [hcomp] at e' hs''
    refine ⟨?_, hs''⟩
    rw [← e', List.nil_append, e, Units.val_one, Int.cast_one]
    exact chains_one_smul _

namespace CellList

open CellItem

variable {w : Fin β.numClosed → List L}

/-- The strips of the cut at an item: the corners with their slots. -/
def cutCorners (w : Fin β.numClosed → List L) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      List ((Σ c, Fin (w c).length) × ℕ)
  | .annulus c v => (List.finRange (w c).length).map fun k =>
      (⟨c, k⟩, (v.map Prod.fst).getD k.val 0)
  | _ => []

/-- The slots and branes of the strip at a corner of a grafted cut. -/
def pairData (w : Fin β.numClosed → List L) (z : (Σ c, Fin (w c).length) × ℕ) :
    (ℕ × ℕ × ℕ) × Option L × Option L :=
  ((2 * (2 * z.2 + 1), 2 * (2 * z.2), cornerSlot w z.1),
    some ((w z.1.1).get (prevCorner z.1.2)), some ((w z.1.1).get z.1.2))

/-- An item of a cell other than an annulus, in a grafted cut. -/
def keptItem :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) → CellList α β
  | .annulus _ _ => []
  | x => [x.mapSlots fun a => 2 * (2 * a)]

/-- The items of a grafted cut at an item. -/
theorem map_graftItem_cutItem {l : CellList α β} (hw : HasWords w l)
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hx : x ∈ l) :
    (cutItem w x).map (graftItem w) =
      ((cutCorners w x).map (pairData w)).flatMap absorbPair ++ keptItem x := by
  cases x with
  | annulus c v =>
    have hv : v.length = (w c).length := by simpa using congrArg List.length (hw c v hx)
    rw [cutItem_annulus w hv, List.map_flatMap]
    simp only [cutCorners, keptItem, List.append_nil, List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    have hk : k.val < v.length := k.isLt.trans_eq hv.symm
    simp [cornerStrip, graftItem, pairData, absorbPair, cornerSlot, hk]
  | disc v => simp [cutItem, cutCorners, keptItem, graftItem, mapSlots, Function.comp_def, Prod.map]
  | openOut o a => simp [cutItem, cutCorners, keptItem, graftItem, mapSlots]
  | _ => simp [cutItem, cutCorners, keptItem, graftItem, mapSlots]

/-- The strips can be moved in front of the other items. -/
theorem chainClass_pairs_front (f g : CellItem L (Fin β.numClosed) (Fin α.numClosed)
    (Fin α.numOpen) (Fin β.numOpen) → CellList α β) (hf : ∀ x, (f x).degree d = 0) :
    ∀ (l pre : CellList α β), chainClass K d (pre ++ l.flatMap fun x => f x ++ g x) =
      chainClass K d (pre ++ (l.flatMap f ++ l.flatMap g)) := by
  intro l
  induction l with
  | nil => intro pre; rfl
  | cons x l ih =>
    intro pre
    have h := ih (pre ++ (f x ++ g x))
    have hd : CellList.degree (l.flatMap f) d = 0 := by
      clear ih h
      induction l with
      | nil => rfl
      | cons y l ih =>
        have hy := hf y
        simp only [CellList.degree, List.flatMap_cons, List.map_append, List.sum_append] at hy ih ⊢
        rw [hy, ih, add_zero]
    simp only [List.flatMap_cons, List.append_assoc] at h ⊢
    rw [h, ← List.append_assoc pre, ← chainClass_move_block (pre ++ f x) (l.flatMap f) (g x)
      (l.flatMap g) hd]
    simp only [List.append_assoc]

/-- The degree of a block of strips at edges is zero. -/
theorem degree_absorbPairs (S : List ((ℕ × ℕ × ℕ) × Option L × Option L)) :
    CellList.degree (S.flatMap (absorbPair (α := α) (β := β))) d = 0 := by
  induction S with
  | nil => rfl
  | cons z S ih =>
    simp [CellList.degree, absorbPair, CellItem.degree, CellItem.cellDim, CellItem.detCount] at ih ⊢
    linarith

/-- An annulus of a surface occurs at one place. -/
theorem IsNodal.exists_split_annulus {l : CellList α β} (hl : l.IsNodal)
    (c : Fin β.numClosed) :
    ∃ l₁ l₂ v, l = l₁ ++ .annulus c v :: l₂ ∧ (∀ u, CellItem.annulus c u ∉ l₁) ∧
      ∀ u, CellItem.annulus c u ∉ l₂ := by
  obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 (hl.annulus_perm.mem_iff.2 (List.mem_finRange c))
  cases x <;> simp [CellItem.annulusIndex] at hxc
  subst hxc
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  have hn := hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _)
  simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex,
    List.nodup_append, List.nodup_cons] at hn
  refine ⟨l₁, l₂, _, rfl, fun u hu => ?_, fun u hu => ?_⟩
  · exact hn.2.2 _ (List.mem_filterMap.2 ⟨_, hu, rfl⟩) _ List.mem_cons_self rfl
  · exact hn.2.1.1 (List.mem_filterMap.2 ⟨_, hu, rfl⟩)

/-- The corners of the strips are those of the circles. -/
theorem map_fst_cutCorners (l : CellList α β) :
    (l.flatMap (cutCorners w)).map Prod.fst = (l.filterMap CellItem.annulusIndex).flatMap fun c =>
      (List.finRange (w c).length).map (Sigma.mk c) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x <;>
      simp [cutCorners, CellItem.annulusIndex, List.filterMap_cons, Function.comp_def, ih]

/-- Mapping the items kept by a filter. -/
theorem map_filter_eq_flatMap_ite {A B : Type*} (p : A → Bool) (f : A → B) (l : List A) :
    (l.filter p).map f = l.flatMap fun x => if p x then [f x] else [] := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih]

variable (K) (d)

/-- The chain of the sorted cell is that of the grafted cut. -/
theorem chainClass_graft_cut (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ []) {l : CellList α β}
    (hl : l.IsNodal) (hw : HasWords w l) :
    chainClass K d (graft w (cut w l)) = chainClass K d (normalOrder l) := by
  set S₀ := l.flatMap (cutCorners w) with hS₀
  set S := S₀.map (pairData w) with hS
  set R : CellList α β := graftAnnuli w ++ l.flatMap keptItem with hR
  -- move the strips to the front
  have hgc : graft w (cut w l) = graftAnnuli w ++ l.flatMap fun x =>
      ((cutCorners w x).map (pairData w)).flatMap absorbPair ++ keptItem x := by
    rw [graft, cut, List.map_flatMap]
    exact congrArg _ (List.flatMap_congr fun x hx => map_graftItem_cutItem hw hx)
  have hblocks : (l.flatMap fun x => ((cutCorners w x).map (pairData w)).flatMap
      (absorbPair (α := α) (β := β))) = S.flatMap absorbPair := by
    simp [hS, hS₀, List.flatMap_map, List.flatMap_assoc]
  have e₁ : chainClass K d (graft w (cut w l)) = chainClass K d (S.flatMap absorbPair ++ R) := by
    rw [hgc, chainClass_pairs_front _ _ (fun x => degree_absorbPairs _) l, hblocks,
      ← List.nil_append (graftAnnuli w ++ _)]
    rw [← chainClass_move_block (K := K) (d := d) [] (S.flatMap absorbPair) (graftAnnuli w)
      (l.flatMap keptItem) (degree_absorbPairs _)]
    rfl
  have hs₁ : CellList.IsNodal (S.flatMap absorbPair ++ R) := by
    refine ((hl.cut hw hα).graft hα hne).of_perm ?_
    rw [hgc, hR, ← hblocks]
    refine (List.Perm.append_left _ (List.flatMap_append_perm l _ _).symm).trans ?_
    exact List.perm_append_comm_assoc _ _ _
  -- every slot of an annulus determines its corner and conversely
  have hSmem : ∀ z a, (z, a) ∈ S₀ → ∃ v, CellItem.annulus z.1 v ∈ l ∧
      ∃ h : z.2.val < v.length, (v[z.2.val]'h).1 = a ∧
        (v[z.2.val]'h).2 = some ((w z.1).get z.2) := by
    intro z a hz
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
    cases x with
    | annulus c v =>
      obtain ⟨k, -, hk⟩ := List.mem_map.1 hzx
      cases hk
      have hv : v.length = (w c).length := by simpa using congrArg List.length (hw c v hx)
      have hk' : k.val < v.length := k.isLt.trans_eq hv.symm
      refine ⟨v, hx, hk', by simp [hk'], ?_⟩
      have := congrArg (fun u => u[k.val]?) (hw c v hx)
      simpa [List.getElem?_eq_getElem hk'] using this
    | _ => simp [cutCorners] at hzx
  have hndS : (S₀.map Prod.fst).Nodup := by
    have e : (S₀.map Prod.fst) = (l.filterMap CellItem.annulusIndex).flatMap fun c =>
        (List.finRange (w c).length).map (Sigma.mk c) := by
      rw [hS₀, map_fst_cutCorners]
    rw [e, (hl.annulus_perm.flatMap_right _).nodup_iff]
    exact nodup_corners w
  have huniq : ∀ z z' a, (z, a) ∈ S₀ → (z', a) ∈ S₀ → z = z' := by
    rintro ⟨c, k⟩ ⟨c', k'⟩ a hz hz'
    obtain ⟨v, hv, hk, e, -⟩ := hSmem _ _ hz
    obtain ⟨v', hv', hk', e', -⟩ := hSmem _ _ hz'
    obtain ⟨l₁, l₂, u, hsplit, h₁, h₂⟩ := hl.exists_split_annulus c
    have hn := hl.nodup_slots
    rw [slots_eq_flatten, List.nodup_flatten] at hn
    have hav : a ∈ v.map Prod.fst := e ▸ List.mem_map_of_mem (List.getElem_mem hk)
    have hav' : a ∈ v'.map Prod.fst := e' ▸ List.mem_map_of_mem (List.getElem_mem hk')
    have hcc : c = c' ∧ v = v' := by
      by_contra hne'
      obtain ⟨M₁, M₂, hM⟩ := List.append_of_mem hv
      have hv'' : CellItem.annulus c' v' ∈ M₁ ++ M₂ := by
        rw [hM, List.mem_append, List.mem_cons] at hv'
        rcases hv' with h | h | h
        · exact List.mem_append_left _ h
        · exact absurd ⟨(CellItem.annulus.inj h).1.symm, (CellItem.annulus.inj h).2.symm⟩ hne'
        · exact List.mem_append_right _ h
      have hnd := hl.nodup_slots
      rw [hM, slots, (List.perm_middle.flatMap_right CellItem.word).map Prod.fst |>.nodup_iff,
        List.flatMap_cons, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 a hav a (mem_slots.2 ⟨_, hv'', hav'⟩) rfl
    obtain ⟨rfl, rfl⟩ := hcc
    have hnv : (v.map Prod.fst).Nodup := hn.1 _ (List.mem_map.2 ⟨_, hv, rfl⟩)
    obtain rfl : k = k' := Fin.ext ((hnv.getElem_inj_iff (hi := by simpa using hk)
      (hj := by simpa using hk')).1 (by simp [e, e']))
    rfl
  -- the renaming of the slots
  let table := S₀.map fun z => (2 * (2 * z.2), cornerSlot w z.1)
  let ρ : ℕ → ℕ := fun n => (table.lookup n).getD n
  have htable : (table.map Prod.fst).Nodup := by
    have : (S₀.map Prod.snd).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only [List.getElem_map] at hij
      have hi : i.val < S₀.length := by simpa using i.isLt
      have hj : j.val < S₀.length := by simpa using j.isLt
      have hz := huniq (S₀[i.val]).1 (S₀[j.val]).1 (S₀[i.val]).2 (List.getElem_mem hi)
        (by rw [hij]; exact List.getElem_mem hj)
      exact Fin.ext ((hndS.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).1
        (by simpa using hz))
    simpa [table, List.map_map, Function.comp_def] using
      this.map (f := fun a => 2 * (2 * a)) fun a b h => by simp only at h; omega
  have hρ₁ : ∀ z a, (z, a) ∈ S₀ → ρ (2 * (2 * a)) = cornerSlot w z := fun z a h => by
    simp only [ρ]
    rw [lookup_of_mem_nodup htable (List.mem_map.2 ⟨(z, a), h, rfl⟩)]
    rfl
  have hρ₂ : ∀ n, (∀ p ∈ S₀, n ≠ 2 * (2 * p.2)) → ρ n = n := fun n h => by
    have : table.lookup n = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simpa using h q hq
    simp [ρ, this]
  obtain ⟨e₂, -⟩ := chainClass_absorb_pairs (K := K) (d := d) S R ρ (by
      simpa [hS, table, pairData, List.map_map, Function.comp_def] using htable)
    (fun z hz z' hz' => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
      obtain ⟨p', -, rfl⟩ := List.mem_map.1 hz'
      simp only [pairData, cornerSlot, graftSlot]
      omega)
    (fun z hz => by
      obtain ⟨⟨z₀, a⟩, hz₀, rfl⟩ := List.mem_map.1 hz
      exact hρ₁ z₀ a hz₀)
    (fun n h => hρ₂ n fun p hp => h _ (List.mem_map_of_mem hp)) hs₁
  -- the values of the renaming on the slots of the cell
  have hg_ann : ∀ c v, CellItem.annulus c v ∈ l → ∀ k : Fin (w c).length, ∀ h : k.val < v.length,
      ρ (2 * (2 * (v[k.val]'h).1)) = cornerSlot w ⟨c, k⟩ := by
    intro c v hv k h
    refine hρ₁ _ _ (List.mem_flatMap.2 ⟨_, hv, List.mem_map.2 ⟨k, List.mem_finRange k, ?_⟩⟩)
    simp [h]
  have hg_other : ∀ x ∈ l, x.annulusIndex = none → ∀ a ∈ x.word.map Prod.fst,
      ρ (2 * (2 * a)) = 2 * (2 * a) := by
    intro x hx hxn a ha
    refine hρ₂ _ fun p hp e => ?_
    obtain ⟨v, hv, hk, e', -⟩ := hSmem p.1 p.2 hp
    obtain ⟨M₁, M₂, hM⟩ := List.append_of_mem hv
    have hxM : x ∈ M₁ ++ M₂ := by
      rw [hM, List.mem_append, List.mem_cons] at hx
      rcases hx with h | rfl | h
      · exact List.mem_append_left _ h
      · simp [CellItem.annulusIndex] at hxn
      · exact List.mem_append_right _ h
    have hnd := hl.nodup_slots
    rw [hM, slots, (List.perm_middle.flatMap_right CellItem.word).map Prod.fst |>.nodup_iff,
      List.flatMap_cons, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 a (by
      have : a = p.2 := by omega
      rw [this, ← e']
      exact List.mem_map_of_mem (List.getElem_mem hk)) a (mem_slots.2 ⟨x, hxM, ha⟩) rfl
  let g : ℕ → ℕ := fun a => ρ (2 * (2 * a))
  have hginj : ∀ a ∈ l.slots, ∀ b ∈ l.slots, g a = g b → a = b := by
    have hcases : ∀ a ∈ l.slots, (g a = 2 * (2 * a)) ∨
        ∃ z, (z, a) ∈ S₀ ∧ g a = cornerSlot w z := by
      intro a _
      by_cases h : ∃ p ∈ S₀, p.2 = a
      · obtain ⟨⟨z, b⟩, hp, rfl⟩ := h
        exact Or.inr ⟨z, hp, hρ₁ z b hp⟩
      · exact Or.inl (hρ₂ _ fun p hp e => h ⟨p, hp, by omega⟩)
    intro a ha b hb hab
    rcases hcases a ha with h | ⟨z, hz, h⟩ <;> rcases hcases b hb with h' | ⟨z', hz', h'⟩ <;>
      rw [h, h'] at hab
    · omega
    · simp only [cornerSlot, graftSlot] at hab; omega
    · simp only [cornerSlot, graftSlot] at hab; omega
    · cases cornerSlot_injective w hab
      obtain ⟨v, hv, hk, e, -⟩ := hSmem _ _ hz
      obtain ⟨v', hv', hk', e', -⟩ := hSmem _ _ hz'
      obtain ⟨l₁, l₂, u, hsplit, h₁, h₂⟩ := hl.exists_split_annulus z.1
      have key : ∀ u', CellItem.annulus z.1 u' ∈ l → u' = u := fun u' hu => by
        rw [hsplit, List.mem_append, List.mem_cons] at hu
        rcases hu with h | h | h
        · exact absurd h (h₁ u')
        · exact (CellItem.annulus.inj h).2
        · exact absurd h (h₂ u')
      obtain rfl := key v hv
      obtain rfl := key v' hv'
      exact e.symm.trans e'
  -- the result is the sorted cell with renamed slots
  have hres : R.map (mapEnds ρ) = (normalOrder l).map (mapSlots g) := by
    rw [hR, List.map_append, map_mapEnds_graftAnnuli, normalOrder, List.range_succ,
      List.flatMap_append, List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap, graftAnnuli,
        List.map_eq_flatMap]
      refine List.flatMap_congr fun c _ => ?_
      obtain ⟨l₁, l₂, v, hsplit, h₁, h₂⟩ := hl.exists_split_annulus c
      have hfil : ∀ (n : CellList α β), (∀ u, CellItem.annulus c u ∉ n) →
          (n.filter fun y => decide (cutRank y = c.val)) = [] := fun n hn => by
        refine List.filter_eq_nil_iff.2 fun y hy => ?_
        cases y with
        | annulus c' u =>
          exact fun e => hn u (Fin.ext (of_decide_eq_true e) ▸ hy)
        | _ =>
          intro e
          have := of_decide_eq_true e
          simp only [cutRank] at this
          have := c.isLt
          omega
      have hv : CellItem.annulus c v ∈ l := by simp [hsplit]
      have hlen : v.length = (w c).length := by simpa using congrArg List.length (hw c v hv)
      rw [hsplit, List.filter_append, List.filter_cons, if_pos (by simp [cutRank]), hfil l₁ h₁,
        hfil l₂ h₂]
      simp only [List.nil_append, List.map_cons, List.map_nil, mapSlots, List.cons.injEq, and_true,
        CellItem.annulus.injEq, true_and]
      refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
      have hi'' : i < (w c).length := by simpa using hi
      have hsnd := congrArg (fun u => u[i]?) (hw c v hv)
      simp [List.getElem?_eq_getElem (hi''.trans_eq hlen.symm),
        List.getElem?_eq_getElem hi''] at hsnd
      simp only [List.getElem_map, List.getElem_finRange]
      refine Prod.ext ?_ ?_
      · exact (hg_ann c v hv ⟨i, hi''⟩ (hi''.trans_eq hlen.symm)).symm
      · simp [hsnd]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_flatMap]
      rw [map_filter_eq_flatMap_ite]
      refine List.flatMap_congr fun x hx => ?_
      have hends : x.annulusIndex = none → (x.mapSlots fun a => 2 * (2 * a)).mapEnds ρ =
          x.mapSlots g := by
        intro hxn
        have hword := hg_other x hx hxn
        cases x with
        | disc v =>
          simp only [mapSlots, mapEnds, CellItem.disc.injEq]
          exact List.map_congr_left fun z hz => Prod.ext (hword z.1 (List.mem_map_of_mem hz)).symm
            rfl
        | annulus c v => simp [CellItem.annulusIndex] at hxn
        | _ => simp [mapSlots, mapEnds, g]
      cases x with
      | annulus c v =>
        have : ¬(c.val = β.numClosed) := c.isLt.ne
        simp [keptItem, cutRank, this]
      | _ =>
        simp only [keptItem, cutRank, decide_true, if_true, List.map_cons, List.map_nil]
        rw [hends rfl]
  rw [e₁, e₂, hres]
  exact chainClass_map_mapSlots_of_injOn (hl.of_perm (perm_normalOrder l)) fun a ha b hb =>
    hginj a ((perm_normalOrder l).flatMap_right _ |>.map _ |>.mem_iff.2 ha) b
      ((perm_normalOrder l).flatMap_right _ |>.map _ |>.mem_iff.2 hb)

/-- **Grafting after cutting**: a cell is, up to its sign, the graft of its open part. -/
theorem chainClass_eq_graft_cut (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ []) {l : CellList α β}
    (hl : l.IsNodal) (hw : HasWords w l) :
    chainClass K d l = (((cutSign d l).negOnePow : ℤ) : K) •
      graftChain K d w hα hne (chainClass K d (cut w l)) := by
  rw [graftChain_chainClass K hα hne (hl.cut hw hα), chainClass_graft_cut K d hα hne hl hw]
  simpa using chainClass_normalOrder (d := d) K l []

end CellList

end ChainFactorization
