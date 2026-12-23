/-
Taking one generating disc out of a cell without incoming boundaries.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMerge

/-!
# Peeling a cell

A cell without incoming boundaries is, up to sign, a simpler one followed by a generating disc
beside strips: by the pairing if it has an edge or a disc without slots, by the disc itself if one
has all its slots at boundaries.

## Main statements

* `ChainFactorization.CellList.isNodal_replace`: replacing some items of a surface.
* `ChainFactorization.IsGenerationClosed.of_edge`, `of_freeDisc`, `of_disc_last`: the three cases.
-/

universe w u

namespace ChainFactorization

open CellList CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ}

/-- An item with its outgoing intervals among those of a longer sequence. -/
def liftItem {α : OpenClosedBoundary L} (c t : List (L × L)) :
    CellItem L (Fin (openBoundary c).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (openBoundary c).numOpen) →
      CellItem L (Fin (openBoundary (c ++ t)).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (openBoundary (c ++ t)).numOpen) :=
  transport id (Fin.cast rfl) id id (liftSlot c t)

/-- A measure of what is left to peel: an edge, a disc without slots, a disc with its slots. -/
def peelWeight {W CI OI OO : Type} : CellItem L W CI OI OO → ℕ
  | .freeDisc _ => 3
  | .edge _ _ => 1
  | .disc w => if 3 ≤ w.length then w.length else 1
  | _ => 0

/-- What is left to peel in a list. -/
def peelMeasure {W CI OI OO : Type} (l : List (CellItem L W CI OI OO)) : ℕ :=
  (l.map peelWeight).sum

/-- Moving the boundaries keeps the weight. -/
theorem peelWeight_transport {W CI OI OO W' CI' OI' OO' : Type} (f : ℕ → ℕ) (fW : W → W')
    (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO') (x : CellItem L W CI OI OO) :
    peelWeight (x.transport f fW fCI fOI fOO) = peelWeight x := by
  cases x <;> simp [CellItem.transport, peelWeight]

/-- Permuting the boundaries keeps what is left to peel. -/
theorem peelMeasure_reindex {α β α' β' : OpenClosedBoundary L} (e : BoundaryIso α α')
    (f : BoundaryIso β β') (l : CellList α β) : peelMeasure (l.reindex e f) = peelMeasure l := by
  simp [peelMeasure, CellList.reindex, Function.comp_def, peelWeight_transport]

/-- The number of incoming intervals of a disc. -/
abbrev Disc.numIn (g : Disc L) : ℕ := (openBoundary g.source).numOpen

/-- The number of outgoing intervals of a disc. -/
abbrev Disc.numOut (g : Disc L) : ℕ := (openBoundary g.target).numOpen

/-- A number above all slots of a list. -/
theorem exists_above (s : List ℕ) : ∃ N, ∀ a ∈ s, a < N :=
  ⟨s.sum + 1, fun _ h => Nat.lt_succ_of_le (List.le_sum_of_mem h)⟩

namespace CellList

variable {α : OpenClosedBoundary L}

/-- Lifting the outgoing intervals keeps the slots. -/
theorem slots_map_liftItem (c t : List (L × L)) (R : CellList α (openBoundary c)) :
    slots (R.map (liftItem c t) : CellList α (openBoundary (c ++ t))) = R.slots := by
  simp [slots, liftItem, List.flatMap_map, word_transport]

/-- Lifting the outgoing intervals keeps the ends. -/
theorem ends_map_liftItem (c t : List (L × L)) (R : CellList α (openBoundary c)) :
    (R.map (liftItem c t) : CellList α (openBoundary (c ++ t))).flatMap CellItem.ends =
      R.flatMap CellItem.ends := by
  simp [liftItem, List.flatMap_map, ends_transport]

/-- Slots of a concatenation. -/
theorem slots_append' {β : OpenClosedBoundary L} (A B : CellList α β) :
    (A ++ B : CellList α β).slots = A.slots ++ B.slots := by
  simp [slots, List.flatMap_append, List.map_append]

/-- The outgoing boundaries of a lifted list. -/
theorem openOutIndices_map_liftItem (c t : List (L × L)) (R : CellList α (openBoundary c)) :
    ((R.map (liftItem c t) : CellList α (openBoundary (c ++ t))).filterMap openOutIndex).map
        Prod.fst = ((R.filterMap openOutIndex).map Prod.fst).map (liftSlot c t) := by
  rw [List.filterMap_map, List.map_filterMap, List.map_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun z _ => ?_
  cases z <;> simp [liftItem, CellItem.transport, openOutIndex]

/-- Lifting past the empty sequence is permuting the boundaries. -/
theorem map_liftItem_nil (b : List (L × L)) (l : CellList α (openBoundary b)) :
    (l.map (liftItem b []) : CellList α (openBoundary (b ++ []))) =
      l.reindex (BoundaryIso.refl α)
        (IntervalPerm.ofEq (List.append_nil b)).boundaryIso.symm := by
  refine List.map_congr_left fun x _ => CellItem.transport_congr (fun _ => rfl)
    (fun c => c.elim0) (fun _ => rfl) (fun _ => rfl) (fun o => Fin.ext ?_) x
  rfl

/-- A slot of a kept component keeps its branes. -/
theorem labels_replace {c s t : List (L × L)} {O : CellList α (openBoundary (c ++ t))}
    {N : CellList α (openBoundary (c ++ s))} {R : CellList α (openBoundary c)}
    {l : CellList α (openBoundary (c ++ t))} (hl : l.IsNodal)
    (hp : l.Perm (O ++ R.map (liftItem c t)))
    (hn : (slots (N ++ R.map (liftItem c s) : CellList α (openBoundary (c ++ s)))).Nodup)
    {a : ℕ} (ha : a ∈ R.slots) :
    labelAfter (N ++ R.map (liftItem c s) : CellList α (openBoundary (c ++ s))) a =
        l.labelAfter a ∧
      labelBefore (N ++ R.map (liftItem c s) : CellList α (openBoundary (c ++ s))) a =
        l.labelBefore a := by
  obtain ⟨x, hx, hax⟩ := mem_slots.1 ha
  refine labels_eq_of_mem hl.nodup_slots hn (x := liftItem c t x) (x' := liftItem c s x)
    (hp.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hx)))
    (List.mem_append_right _ (List.mem_map_of_mem hx)) ?_ ?_
  · simp [liftItem, word_transport]
  · simpa [liftItem, word_transport] using hax

/-- **Replacing items**: if the items `O` of a surface, whose slots all have their boundary in
`O`, are replaced by components and outgoing boundaries `N` that fit, the result is a surface. -/
theorem isNodal_replace (hα : α.numClosed = 0) (hα' : α.numOpen = 0) {c s t : List (L × L)}
    {O : CellList α (openBoundary (c ++ t))} {N : CellList α (openBoundary (c ++ s))}
    {R : CellList α (openBoundary c)} {l : CellList α (openBoundary (c ++ t))} (hl : l.IsNodal)
    (hp : l.Perm (O ++ R.map (liftItem c t)))
    (hO : ∀ a ∈ O.slots, a ∈ O.flatMap CellItem.ends)
    (hn : (N.slots ++ R.slots).Nodup)
    (hends : (N.flatMap CellItem.ends ++ O.slots).Perm (O.flatMap CellItem.ends ++ N.slots))
    (hout : (((N ++ R.map (liftItem c s) : CellList α (openBoundary (c ++ s))).filterMap
      openOutIndex).map Prod.fst).Perm (List.finRange (openBoundary (c ++ s)).numOpen))
    (hsome : ∀ z ∈ N.flatMap CellItem.word, z.2 ≠ none)
    (hdisc : ∀ w, CellItem.disc w ∈ N → w ≠ []) (hedge : ∀ a b, CellItem.edge a b ∉ N)
    (hnew : ∀ o a, CellItem.openOut o a ∈ N →
      labelBefore (N ++ R.map (liftItem c s) : CellList α (openBoundary (c ++ s))) a =
          some ((openBoundary (c ++ s)).tgt o) ∧
        labelAfter (N ++ R.map (liftItem c s) : CellList α (openBoundary (c ++ s))) a =
          some ((openBoundary (c ++ s)).src o)) :
    IsNodal (N ++ R.map (liftItem c s) : CellList α (openBoundary (c ++ s))) := by
  set m : CellList α (openBoundary (c ++ s)) := N ++ R.map (liftItem c s)
  have hms : m.slots = N.slots ++ R.slots := by
    simp only [m, slots, List.flatMap_append, List.map_append]
    exact congrArg _ (slots_map_liftItem c s R)
  have hmn : m.slots.Nodup := hms ▸ hn
  have hls : l.slots.Perm (O.slots ++ R.slots) := by
    refine ((hp.flatMap_right CellItem.word).map Prod.fst).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_append, List.map_append]
    exact congrArg _ (slots_map_liftItem c t R)
  have hle : (l.flatMap CellItem.ends).Perm
      (O.flatMap CellItem.ends ++ R.flatMap CellItem.ends) := by
    refine (hp.flatMap_right CellItem.ends).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_append, ends_map_liftItem]
  have hnodup : (O.flatMap CellItem.ends ++ R.flatMap CellItem.ends).Nodup :=
    hle.nodup_iff.1 (hl.ends_perm.nodup_iff.2 hl.nodup_slots)
  have hkeep : ∀ x ∈ R, ∀ a ∈ x.ends, a ∈ R.slots := fun x hx a ha => by
    have hae : a ∈ R.flatMap CellItem.ends := List.mem_flatMap.2 ⟨x, hx, ha⟩
    have : a ∈ O.slots ++ R.slots :=
      hls.mem_iff.1 (hl.ends_perm.mem_iff.1 (hle.mem_iff.2 (List.mem_append_right _ hae)))
    refine (List.mem_append.1 this).resolve_left fun h => ?_
    exact (List.nodup_append.1 hnodup).2.2 a (hO a h) a hae rfl
  have hlab := fun {a : ℕ} (ha : a ∈ R.slots) => labels_replace (s := s) (N := N) hl hp hmn ha
  refine isNodal_of_local hα rfl hmn ?_ ?_ hout (fun w hw => ?_) (fun z hz => ?_)
    (fun a b h => ?_) (fun o => (Fin.cast hα' o).elim0) fun o a h => ?_
  · rw [hms, List.flatMap_append, ends_map_liftItem]
    refine (List.perm_append_left_iff O.slots).1 ?_
    have hlr : (O.flatMap CellItem.ends ++ R.flatMap CellItem.ends).Perm (O.slots ++ R.slots) :=
      hle.symm.trans (hl.ends_perm.trans hls)
    calc O.slots ++ (N.flatMap CellItem.ends ++ R.flatMap CellItem.ends)
        = (O.slots ++ N.flatMap CellItem.ends) ++ R.flatMap CellItem.ends := by
          rw [List.append_assoc]
      _ |>.Perm ((N.slots ++ O.flatMap CellItem.ends) ++ R.flatMap CellItem.ends) :=
          ((List.perm_append_comm.trans hends).trans List.perm_append_comm).append_right _
      _ |>.Perm (N.slots ++ (O.slots ++ R.slots)) := by
          rw [List.append_assoc]
          exact hlr.append_left _
      _ |>.Perm (O.slots ++ (N.slots ++ R.slots)) := List.perm_append_comm_assoc _ _ _
  · rw [List.eq_nil_iff_forall_not_mem.2 (fun o => (Fin.cast hα' o).elim0 :
        ∀ o, o ∉ List.finRange α.numOpen),
      List.eq_nil_iff_forall_not_mem.2 (fun o => (Fin.cast hα' o).elim0 :
        ∀ o, o ∉ (m.filterMap openInIndex).map Prod.fst)]
  · rcases List.mem_append.1 hw with hw | hw
    · exact hdisc w hw
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
      cases x <;> simp [liftItem, CellItem.transport] at hxe
      subst hxe
      exact hl.disc_ne_nil _ (hp.mem_iff.2 (List.mem_append_right _
        (List.mem_map.2 ⟨_, hx, by simp [liftItem, CellItem.transport]⟩)))
  · simp only [m, List.flatMap_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact hsome z hz
    · refine hl.corner_ne_none hα z ?_
      obtain ⟨x', hx', hzx⟩ := List.mem_flatMap.1 hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      refine List.mem_flatMap.2
        ⟨_, hp.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hx)), ?_⟩
      simpa [liftItem, word_transport] using hzx
  · rcases List.mem_append.1 h with h | h
    · exact absurd h (hedge a b)
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      cases x <;> simp [liftItem, CellItem.transport] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      have hold := hl.edge_labels _ _ (hp.mem_iff.2 (List.mem_append_right _
        (List.mem_map.2 ⟨_, hx, by simp [liftItem, CellItem.transport]; exact ⟨rfl, rfl⟩⟩)))
      obtain ⟨ha₁, ha₂⟩ := hlab (hkeep _ hx _ (List.mem_cons_self))
      obtain ⟨hb₁, hb₂⟩ := hlab (hkeep _ hx _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [ha₁, ha₂, hb₁, hb₂]
      exact hold
  · rcases List.mem_append.1 h with h | h
    · exact hnew o a h
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      cases x <;> simp [liftItem, CellItem.transport] at hxe
      rename_i p b
      obtain ⟨rfl, rfl⟩ := hxe
      obtain ⟨h₁, h₂⟩ := hl.openOut_labels (liftSlot c t p) b (hp.mem_iff.2
        (List.mem_append_right _ (List.mem_map.2 ⟨_, hx, by simp [liftItem, CellItem.transport]⟩)))
      obtain ⟨ha₁, ha₂⟩ := hlab (hkeep _ hx _ List.mem_cons_self)
      rw [ha₁, ha₂, h₁, h₂, (liftSlot_ends c t p).1, (liftSlot_ends c t p).2,
        (liftSlot_ends c s p).1, (liftSlot_ends c s p).2]
      exact ⟨rfl, rfl⟩

/-- In a surface an outgoing boundary has one slot. -/
theorem IsNodal.openOut_inj {β : OpenClosedBoundary L} {l : CellList α β} (hl : l.IsNodal)
    {o : Fin β.numOpen} {a b : ℕ} (ha : CellItem.openOut o a ∈ l)
    (hb : CellItem.openOut o b ∈ l) : a = b := by
  have hn := hl.openOut_perm.nodup_iff.2 (List.nodup_finRange _)
  have h := List.inj_on_of_nodup_map hn (x := (o, a)) (y := (o, b))
    (List.mem_filterMap.2 ⟨_, ha, rfl⟩) (List.mem_filterMap.2 ⟨_, hb, rfl⟩) rfl
  exact congrArg Prod.snd h

end CellList

/-- The intervals of two sequences are those of the first and those of the second. -/
theorem slots_perm (c s : List (L × L)) :
    ((List.finRange (openBoundary s).numOpen).map (blockEndSlot c s) ++
      (List.finRange (openBoundary c).numOpen).map (liftSlot c s)).Perm
        (List.finRange (openBoundary (c ++ s)).numOpen) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun o =>
    iff_of_true ?_ (List.mem_finRange o)
  · refine List.nodup_append.2 ⟨(List.nodup_finRange _).map ?_, (List.nodup_finRange _).map ?_,
      ?_⟩
    · exact (appendIso c s).intervals.injective.comp (Fin.natAdd_injective _ _)
    · exact (appendIso c s).intervals.injective.comp (Fin.castAdd_injective _ _)
    · intro a ha a' ha' e
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha'
      have := congrArg (slotElim c s (X := Bool) (fun _ => true) fun _ => false) e
      simp at this
  · rcases slot_cases o with ⟨p, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- Lifting keeps what is left to peel. -/
theorem peelMeasure_map_liftItem {α : OpenClosedBoundary L} (c t : List (L × L))
    (R : CellList α (openBoundary c)) : peelMeasure (R.map (liftItem c t)) = peelMeasure R := by
  rw [peelMeasure, peelMeasure, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => peelWeight_transport _ _ _ _ _ x)

/-- The items of a lifted list in a composite are the doubled items, lifted. -/
theorem map_mergeItem_liftItem {α : OpenClosedBoundary L} (c s t : List (L × L))
    (R : CellList α (openBoundary c)) :
    (R.map (liftItem c s)).map (mergeItem c s t) =
      (R.map (liftItem c t)).map (CellItem.mapSlots (2 * ·)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | annulus a w => exact a.elim0
  | _ => simp [liftItem, CellItem.transport, mergeItem, CellItem.mapSlots]

/-- Several discs with two slots and edges at them are absorbed. -/
theorem UpToSign.absorb_many {α β : OpenClosedBoundary L} {ι : Type*} (a b y : ι → ℕ)
    (la lb : ι → Option L) (o : ι → Fin β.numOpen) :
    ∀ (T : List ι) {l R : CellList α β}, l.IsNodal →
      l.Perm ((T.flatMap fun i => [.disc [(b i, lb i), (a i, la i)], .edge (y i) (a i),
        .openOut (o i) (b i)]) ++ R) →
      UpToSign K d l (T.map (fun i => .openOut (o i) (y i)) ++ R)
  | [], l, R, hl, p => .of_perm hl (by simpa using p)
  | i :: T, l, R, hl, p => by
    have h₁ := UpToSign.absorb (K := K) (d := d) (a := a i) (b := b i) (y := y i) (la := la i)
      (lb := lb i) hl (p.trans (by simp))
      (D := .disc [(b i, lb i), (a i, la i)]) (E := .edge (y i) (a i))
      (x := .openOut (o i) (b i))
      (R := (T.flatMap fun i => [.disc [(b i, lb i), (a i, la i)], .edge (y i) (a i),
        .openOut (o i) (b i)]) ++ R) (.inr rfl) (.inl rfl) (by simp [CellItem.ends])
    have hx : (CellItem.openOut (o i) (b i) : CellItem L (Fin β.numClosed) (Fin α.numClosed)
        (Fin α.numOpen) (Fin β.numOpen)).mapEnds (fun z => if z = b i then y i else z) =
        .openOut (o i) (y i) := by simp [CellItem.mapEnds]
    rw [hx] at h₁
    have h₂ := absorb_many a b y la lb o T h₁.1
      (R := .openOut (o i) (y i) :: R) List.perm_middle.symm
    exact (h₁.trans h₂).trans (.of_perm h₂.1 (by simp [List.perm_middle]))

namespace IsGenerationClosed

variable {Q : ∀ a b : List (L × L), CellList (openBoundary a) (openBoundary b) → Prop}
  (hQ : IsGenerationClosed K d Q)
include hQ

/-- A cell whose boundaries are lifted past an empty sequence has the property. -/
theorem of_map_liftItem_nil {a b : List (L × L)}
    {l : CellList (openBoundary a) (openBoundary b)} (hl : l.IsNodal) {f : ℕ → ℕ}
    (hf : ∀ z ∈ l.slots, ∀ z' ∈ l.slots, f z = f z' → z = z')
    {m : CellList (openBoundary a) (openBoundary (b ++ []))}
    (hm : m.Perm ((l.map (liftItem b [])).map (CellItem.mapSlots f))) (h : Q a (b ++ []) m) :
    Q a b l := by
  set e := (IntervalPerm.ofEq (List.append_nil b)).boundaryIso
  have he : (l.map (liftItem b []) : CellList (openBoundary a) (openBoundary (b ++ []))) =
      l.reindex (BoundaryIso.refl _) e.symm := map_liftItem_nil b l
  have hl' : IsNodal (l.map (liftItem b []) : CellList (openBoundary a)
      (openBoundary (b ++ []))) := he ▸ hl.reindex _ _
  have h₁ := UpToSign.of_rename (K := K) (d := d) hl' (f := f)
    (by rwa [slots_map_liftItem b []])
  have h₂ := hQ.upToSign (h₁.trans (.of_perm h₁.1 hm.symm)) h
  have h₃ := hQ.reindex (BoundaryIso.refl _) e hl' h₂
  rw [he, reindex_reindex, BoundaryIso.refl_trans, BoundaryIso.symm_trans_self, reindex_refl] at h₃
  exact h₃

/-- **An edge** is cut by the pairing. -/
theorem of_edge {b : List (L × L)} {l R : CellList (openBoundary []) (openBoundary b)}
    (hl : l.IsNodal) {x y : ℕ} (hp : l.Perm (.edge x y :: R))
    (hind : ∀ (b' : List (L × L)) (m : CellList (openBoundary []) (openBoundary b')),
      m.IsNodal → peelMeasure m < peelMeasure l → Q [] b' m) : Q [] b l := by
  have hxy : x ∈ l.slots ∧ y ∈ l.slots :=
    ⟨hl.end_mem_slots (hp.mem_iff.2 List.mem_cons_self) List.mem_cons_self,
      hl.end_mem_slots (hp.mem_iff.2 List.mem_cons_self)
        (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  obtain ⟨hxy₁, hxy₂⟩ := hl.edge_labels x y (hp.mem_iff.2 List.mem_cons_self)
  obtain ⟨p, hpx⟩ := Option.ne_none_iff_exists'.1 (hl.labelAfter_ne_none rfl hxy.1)
  obtain ⟨q, hqy⟩ := Option.ne_none_iff_exists'.1 (hl.labelAfter_ne_none rfl hxy.2)
  set g : Disc L := .pairing p q
  let N : CellList (openBoundary []) (openBoundary (b ++ g.source)) :=
    [.openOut (blockEndSlot b g.source ⟨0, Nat.zero_lt_two⟩) x,
      .openOut (blockEndSlot b g.source ⟨1, Nat.one_lt_two⟩) y]
  have hRl : R.slots.Perm l.slots := by
    have := ((hp.flatMap_right CellItem.word).map Prod.fst).symm
    simpa [slots, CellItem.word] using this
  have hl' : IsNodal (l.map (liftItem b []) : CellList (openBoundary [])
      (openBoundary (b ++ []))) := map_liftItem_nil b l ▸ hl.reindex _ _
  have hp' := hp.map (liftItem b [])
  have hs : (slots (N ++ R.map (liftItem b g.source) : CellList (openBoundary [])
      (openBoundary (b ++ g.source)))).Nodup := by
    rw [slots_append', slots_map_liftItem]
    simpa [slots, N, CellItem.word] using hRl.nodup_iff.2 hl.nodup_slots
  have hNR : (N ++ R.map (liftItem b g.source)).IsNodal := by
    refine isNodal_replace (t := []) (O := [liftItem b [] (.edge x y)]) rfl rfl hl' hp' ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_
    · simp [slots, CellItem.word, liftItem, CellItem.transport]
    · simpa [N, slots, CellItem.word] using hRl.nodup_iff.2 hl.nodup_slots
    · simp [N, slots, CellItem.word, CellItem.ends, liftItem, CellItem.transport]
    · have hR := ((hp.filterMap openOutIndex).map Prod.fst).symm.trans hl.openOut_perm
      simp only [List.filterMap_cons, openOutIndex] at hR
      rw [List.filterMap_append, List.map_append, openOutIndices_map_liftItem]
      exact ((hR.map _).append_left _).trans
        ((List.Perm.of_eq (by rfl)).trans (slots_perm b g.source))
    · simp [N, CellItem.word]
    · simp [N]
    · simp [N]
    · intro o a ha
      have key := fun {a : ℕ} (ha : a ∈ R.slots) =>
        labels_replace (t := []) (O := [liftItem b [] (.edge x y)]) (N := N) hl' hp' hs ha
      simp only [N, List.mem_cons, List.not_mem_nil, or_false, CellItem.openOut.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [(key (hRl.mem_iff.2 hxy.1)).1, (key (hRl.mem_iff.2 hxy.1)).2, map_liftItem_nil,
          labelAfter_reindex, labelBefore_reindex, ← hxy₂, hqy, hpx,
          (blockEndSlot_ends _ _ _).1, (blockEndSlot_ends _ _ _).2]
        exact ⟨rfl, rfl⟩
      · rw [(key (hRl.mem_iff.2 hxy.2)).1, (key (hRl.mem_iff.2 hxy.2)).2, map_liftItem_nil,
          labelAfter_reindex, labelBefore_reindex, ← hxy₁, hqy, hpx,
          (blockEndSlot_ends _ _ _).1, (blockEndSlot_ends _ _ _).2]
        exact ⟨rfl, rfl⟩
  have hQm := hQ.mergeDisc hNR (hind _ _ hNR ?_)
  swap
  · have e : peelMeasure l = 1 + peelMeasure R := by
      simpa [peelMeasure, peelWeight] using (hp.map peelWeight).sum_eq
    rw [e, show peelMeasure (N ++ R.map (liftItem b g.source)) =
      peelMeasure (R.map (liftItem b g.source)) by simp [peelMeasure, N, peelWeight],
      peelMeasure_map_liftItem]
    omega
  refine hQ.of_map_liftItem_nil hl (f := (2 * ·)) (fun a _ a' _ h => by simpa using h)
    (m := .edge (2 * x) (2 * y) :: (R.map (liftItem b [])).map (CellItem.mapSlots (2 * ·)))
    ((List.Perm.of_eq (by simp [liftItem, CellItem.transport, CellItem.mapSlots])).trans
      (hp'.map (CellItem.mapSlots (2 * ·))).symm) ?_
  have hsurf := (upToSign_mergeDisc (K := K) (d := d) hNR).1
  have hmerge := UpToSign.absorb (K := K) (d := d) (a := 3) (b := 7) (y := 2 * x)
    (la := some q) (lb := some p) hsurf (D := .disc [(3, some q), (7, some p)])
    (E := .edge 3 (2 * x)) (x := .edge 7 (2 * y))
    (R := (R.map (liftItem b [])).map (CellItem.mapSlots (2 * ·))) (List.Perm.of_eq (by
      rw [ChainFactorization.mergeDisc, List.map_append, map_mergeItem_liftItem]
      simp only [N, List.map_cons, List.map_nil, mergeItem, slotElim_blockEndSlot]
      rfl))
    (.inl rfl) (.inr rfl) (by simp [CellItem.ends])
  simp only [CellItem.mapEnds, if_pos, show 2 * y ≠ 7 from by omega, if_false] at hmerge
  exact hQ.upToSign (hmerge.symm hsurf) hQm

/-- **A disc without slots** is the pairing of two units. -/
theorem of_freeDisc {b : List (L × L)} {l R : CellList (openBoundary []) (openBoundary b)}
    (hl : l.IsNodal) {m : L} (hp : l.Perm (.freeDisc m :: R))
    (hind : ∀ (b' : List (L × L)) (m : CellList (openBoundary []) (openBoundary b')),
      m.IsNodal → peelMeasure m < peelMeasure l → Q [] b' m) : Q [] b l := by
  obtain ⟨n, hn⟩ := exists_above R.slots
  set g : Disc L := .pairing m m
  let N : CellList (openBoundary []) (openBoundary (b ++ g.source)) :=
    [.disc [(n, some m)], .openOut (blockEndSlot b g.source ⟨0, Nat.zero_lt_two⟩) n,
      .disc [(n + 1, some m)], .openOut (blockEndSlot b g.source ⟨1, Nat.one_lt_two⟩) (n + 1)]
  have hl' : IsNodal (l.map (liftItem b []) : CellList (openBoundary [])
      (openBoundary (b ++ []))) := map_liftItem_nil b l ▸ hl.reindex _ _
  have hp' := hp.map (liftItem b [])
  have hRl : R.slots.Perm l.slots := by
    have := ((hp.flatMap_right CellItem.word).map Prod.fst).symm
    simpa [slots, CellItem.word] using this
  have hRn : R.slots.Nodup := hRl.nodup_iff.2 hl.nodup_slots
  have hnn : (N.slots ++ R.slots).Nodup := by
    have h₁ : n ∉ R.slots := fun h => (hn n h).false
    have h₂ : n + 1 ∉ R.slots := fun h => by have := hn _ h; omega
    rw [show N.slots = [n, n + 1] from rfl]
    exact List.nodup_cons.2 ⟨by simp [h₁], List.nodup_cons.2 ⟨h₂, hRn⟩⟩
  have hs : (slots (N ++ R.map (liftItem b g.source) : CellList (openBoundary [])
      (openBoundary (b ++ g.source)))).Nodup := by
    rwa [slots_append', slots_map_liftItem]
  have hNR : (N ++ R.map (liftItem b g.source)).IsNodal := by
    refine isNodal_replace (t := []) (O := [liftItem b [] (.freeDisc m)]) rfl rfl hl' hp' ?_ hnn
      ?_ ?_ ?_ ?_ ?_ ?_
    · simp [slots, CellItem.word, liftItem, CellItem.transport]
    · simp [N, slots, CellItem.word, CellItem.ends, liftItem, CellItem.transport]
    · have hR := ((hp.filterMap openOutIndex).map Prod.fst).symm.trans hl.openOut_perm
      simp only [List.filterMap_cons, openOutIndex] at hR
      rw [List.filterMap_append, List.map_append, openOutIndices_map_liftItem]
      exact ((hR.map _).append_left _).trans
        ((List.Perm.of_eq (by rfl)).trans (slots_perm b g.source))
    · simp [N, CellItem.word]
    · simp [N]
    · simp [N]
    · intro o a ha
      have hmem : ∀ z, z = n ∨ z = n + 1 → CellItem.disc [(z, some m)] ∈ N := by
        rintro z (rfl | rfl) <;> simp [N]
      simp only [N, List.mem_cons, List.not_mem_nil, or_false, CellItem.openOut.injEq,
        reduceCtorEq, false_or] at ha
      have hlab : ∀ z, z = n ∨ z = n + 1 →
          labelAfter (N ++ R.map (liftItem b g.source) : CellList (openBoundary [])
            (openBoundary (b ++ g.source))) z = some m ∧
          labelBefore (N ++ R.map (liftItem b g.source) : CellList (openBoundary [])
            (openBoundary (b ++ g.source))) z = some m := fun z hz => by
        simpa [CellItem.word] using labels_getElem hs (x := .disc [(z, some m)])
          (List.mem_append_left _ (hmem z hz)) (i := 0) (by simp [CellItem.word])
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [(hlab a (.inl rfl)).1, (hlab a (.inl rfl)).2, (blockEndSlot_ends _ _ _).1,
          (blockEndSlot_ends _ _ _).2]
        exact ⟨rfl, rfl⟩
      · rw [(hlab _ (.inr rfl)).1, (hlab _ (.inr rfl)).2, (blockEndSlot_ends _ _ _).1,
          (blockEndSlot_ends _ _ _).2]
        exact ⟨rfl, rfl⟩
  have hQm := hQ.mergeDisc hNR (hind _ _ hNR ?_)
  swap
  · have e : peelMeasure l = 3 + peelMeasure R := by
      simpa [peelMeasure, peelWeight] using (hp.map peelWeight).sum_eq
    rw [e, show peelMeasure (N ++ R.map (liftItem b g.source)) =
      2 + peelMeasure (R.map (liftItem b g.source)) by
        simp [peelMeasure, N, peelWeight]; omega,
      peelMeasure_map_liftItem]
    omega
  set R₂ := (R.map (liftItem b [])).map (CellItem.mapSlots (2 * ·)) with hR₂
  refine hQ.of_map_liftItem_nil hl (f := (2 * ·)) (fun a _ a' _ h => by simpa using h)
    (m := .freeDisc m :: R₂)
    ((List.Perm.of_eq (by simp [R₂, liftItem, CellItem.transport, CellItem.mapSlots])).trans
      (hp'.map (CellItem.mapSlots (2 * ·))).symm) ?_
  have hsurf := (upToSign_mergeDisc (K := K) (d := d) hNR).1
  have h₁ := UpToSign.absorb (K := K) (d := d) (a := 3) (b := 7) (y := 2 * n)
    (la := some m) (lb := some m) hsurf (D := .disc [(3, some m), (7, some m)])
    (E := .edge 3 (2 * n)) (x := .edge 7 (2 * (n + 1)))
    (R := .disc [(2 * n, some m)] :: .disc [(2 * (n + 1), some m)] :: R₂) (by
      rw [ChainFactorization.mergeDisc, List.map_append, map_mergeItem_liftItem (t := g.target)]
      simp only [N, List.map_cons, List.map_nil, mergeItem, slotElim_blockEndSlot]
      refine List.Perm.cons _ ?_
      refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
      refine ((List.Perm.swap _ _ _).cons _).trans ((List.Perm.swap _ _ _).trans ?_)
      rfl)
    (.inl rfl) (.inr rfl) (by simp [CellItem.ends])
  simp only [CellItem.mapEnds, if_pos, show 2 * (n + 1) ≠ 7 from by omega, if_false] at h₁
  have h₂ := h₁.trans (UpToSign.of_perm h₁.1 (l' := .disc [(2 * (n + 1), some m)] ::
    .edge (2 * n) (2 * (n + 1)) :: .disc [(2 * n, some m)] :: R₂) (by
      exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _ |>.trans
        (List.Perm.cons _ (List.Perm.refl _)))))
  have hrel := CellRelation.absorbUnitPair (d := d) (α := openBoundary [])
    (β := openBoundary (b ++ [])) [] R₂ (2 * n) (2 * (n + 1)) m (some m) rfl
  have h₃ := h₂.trans (UpToSign.of_relation (c := 1) h₂.1 (by simpa using hrel))
  exact hQ.upToSign (h₃.symm hsurf) hQm

/-- **A disc at boundaries** is peeled as the generator with its branes. -/
theorem of_disc_last {c : List (L × L)} {g : Disc L} (v : ℕ → ℕ)
    (ι : Fin g.numIn → Fin (openBoundary c).numOpen)
    {l : CellList (openBoundary []) (openBoundary (c ++ g.target))}
    {R : CellList (openBoundary []) (openBoundary c)} (hl : l.IsNodal)
    (hp : l.Perm ((.disc (g.branes.zipIdx.map fun p => (v p.2, some p.1)) ::
        (List.finRange g.numOut).map (fun j =>
          .openOut (blockEndSlot c g.target j) (v (g.numIn + j.val)))) ++
        (((List.finRange g.numIn).map fun i => .openOut (ι i) (v i.val) :
          CellList (openBoundary []) (openBoundary c)) ++ R).map (liftItem c g.target)))
    (hk : g.numIn < (if 3 ≤ g.branes.length then g.branes.length else 1))
    (hind : ∀ (b' : List (L × L)) (m : CellList (openBoundary []) (openBoundary b')),
      m.IsNodal → peelMeasure m < peelMeasure l → Q [] b' m) :
    Q [] (c ++ g.target) l := by
  have hlen : g.branes.length = g.numIn + g.numOut := g.length_branes
  obtain ⟨n₀, hn₀⟩ := exists_above l.slots
  let O : CellList (openBoundary []) (openBoundary (c ++ g.target)) :=
    .disc (g.branes.zipIdx.map fun p => (v p.2, some p.1)) ::
      ((List.finRange g.numOut).map fun j =>
        .openOut (blockEndSlot c g.target j) (v (g.numIn + j.val))) ++
      (List.finRange g.numIn).map fun i => .openOut (liftSlot c g.target (ι i)) (v i.val)
  let N : CellList (openBoundary []) (openBoundary (c ++ g.source)) :=
    (List.finRange g.numIn).flatMap fun i =>
      [.disc [(v i.val, some ((openBoundary c).src (ι i))),
          (n₀ + i.val, some ((openBoundary c).tgt (ι i)))],
        .openOut (liftSlot c g.source (ι i)) (v i.val),
        .openOut (blockEndSlot c g.source i) (n₀ + i.val)]
  have hp' : l.Perm (O ++ R.map (liftItem c g.target)) := by
    refine hp.trans (List.Perm.of_eq ?_)
    simp [O, liftItem, CellItem.transport, List.map_map, Function.comp_def]
  have hV : (g.branes.zipIdx.map fun p => ((v p.2 : ℕ), some p.1)).map Prod.fst =
      (List.range (g.numIn + g.numOut)).map v := by
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp
  have hOs : O.slots = (List.range (g.numIn + g.numOut)).map v := by
    rw [← hV]
    simp [O, slots, CellItem.word, List.flatMap_map]
  have hOe : (O.flatMap CellItem.ends).Perm ((List.range (g.numIn + g.numOut)).map v) := by
    have e : O.flatMap CellItem.ends =
        (List.range g.numOut).map (fun j => v (g.numIn + j)) ++ (List.range g.numIn).map v := by
      simp only [O, List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
        CellItem.ends, List.nil_append, ← List.map_eq_flatMap]
      refine congrArg₂ (· ++ ·) ?_ ?_ <;>
        exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
    rw [e, List.range_add, List.map_append, List.map_map]
    exact List.perm_append_comm
  have hls : l.slots.Perm (O.slots ++ R.slots) := by
    refine ((hp'.flatMap_right CellItem.word).map Prod.fst).trans (List.Perm.of_eq ?_)
    rw [← slots_map_liftItem c g.target R, ← slots_append']
    rfl
  have hnl : (O.slots ++ R.slots).Nodup := hls.nodup_iff.1 hl.nodup_slots
  have hvinj : ∀ i < g.numIn + g.numOut, ∀ j < g.numIn + g.numOut, v i = v j → i = j := by
    have h := List.Nodup.of_append_left hnl
    rw [hOs] at h
    exact fun i hi j hj e =>
        List.inj_on_of_nodup_map h (List.mem_range.2 hi) (List.mem_range.2 hj) e
  have hv : ∀ i < g.numIn + g.numOut, v i ∈ l.slots := fun i hi =>
    hls.mem_iff.2 (List.mem_append_left _ (hOs ▸ List.mem_map_of_mem (List.mem_range.2 hi)))
  have hNs : N.slots = (List.finRange g.numIn).flatMap fun i => [v i.val, n₀ + i.val] := by
    simp [N, slots, CellItem.word, List.flatMap_assoc, List.map_flatMap]
  have hNe : N.flatMap CellItem.ends = N.slots := by
    simp [N, slots, CellItem.word, CellItem.ends, List.flatMap_assoc, List.map_flatMap]
  have hnn : (N.slots ++ R.slots).Nodup := by
    refine List.nodup_append.2 ⟨?_, List.Nodup.of_append_right hnl, fun a ha a' ha' e => ?_⟩
    · rw [hNs]
      refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
      · have := hn₀ _ (hv i.val (by omega))
        simp
        omega
      · refine (List.nodup_finRange g.numIn).pairwise_of_forall_ne fun i _ j _ hij a ha hb => ?_
        have hi := hn₀ _ (hv i.val (by omega))
        have hj := hn₀ _ (hv j.val (by omega))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with e | e
        · exact hij (Fin.ext (hvinj _ (by omega) _ (by omega) e))
        · omega
        · omega
        · exact hij (Fin.ext (by omega))
    · subst e
      rw [hNs, List.mem_flatMap] at ha
      obtain ⟨i, -, ha⟩ := ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (List.nodup_append.1 hnl).2.2 _
          (hOs ▸ List.mem_map_of_mem (List.mem_range.2 (by omega))) _ ha' rfl
      · have := hn₀ _ (hls.mem_iff.2 (List.mem_append_right _ ha'))
        omega
  have hs : (slots (N ++ R.map (liftItem c g.source) : CellList (openBoundary [])
      (openBoundary (c ++ g.source)))).Nodup := by
    rwa [slots_append', slots_map_liftItem]
  have hRout : ((List.finRange g.numIn).map ι ++ (R.filterMap openOutIndex).map Prod.fst).Perm
      (List.finRange (openBoundary c).numOpen) := by
    have h := ((hp.filterMap openOutIndex).map Prod.fst).symm.trans hl.openOut_perm
    rw [List.filterMap_append, List.map_append, openOutIndices_map_liftItem] at h
    have e₁ : ∀ {γ : OpenClosedBoundary L} {n : ℕ} (o : Fin n → Fin γ.numOpen) (a : Fin n → ℕ),
        (((List.finRange n).map fun j => CellItem.openOut (o j) (a j) :
          CellList (openBoundary []) γ).filterMap openOutIndex).map Prod.fst =
            (List.finRange n).map o := fun o a => by
      simp [List.filterMap_map, openOutIndex, Function.comp_def,
        List.filterMap_eq_map']
    simp only [List.filterMap_cons, openOutIndex] at h
    erw [e₁, List.filterMap_append, List.map_append, e₁] at h
    have h' := (List.perm_append_left_iff _).1 (h.trans (slots_perm c g.target).symm)
    exact (List.map_perm_map_iff
      ((appendIso c g.target).intervals.injective.comp (Fin.castAdd_injective _ _))).1 h'
  have hdisc : l.Perm (.disc (g.branes.zipIdx.map fun p => (v p.2, some p.1)) ::
      (O.tail ++ R.map (liftItem c g.target))) := hp'
  have hsrc : ∀ i : Fin g.numIn, (openBoundary g.source).src i = (openBoundary c).tgt (ι i) ∧
      (openBoundary g.source).tgt i = (openBoundary c).src (ι i) := fun i => by
    have hi : i.val < g.branes.length := by omega
    obtain ⟨h₁, h₂⟩ := labels_getElem hl.nodup_slots
      (x := .disc (g.branes.zipIdx.map fun p => (v p.2, some p.1)))
      (hdisc.mem_iff.2 List.mem_cons_self) (i := i.val) (by simp [CellItem.word, hi])
    simp only [CellItem.word, List.getElem_map, List.getElem_zipIdx, List.length_map,
      List.length_zipIdx, zero_add] at h₁ h₂
    obtain ⟨h₃, h₄⟩ := hl.openOut_labels (liftSlot c g.target (ι i)) (v i.val) (hp'.mem_iff.2
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))))
    rw [h₁, (liftSlot_ends _ _ _).1, Option.some.injEq] at h₄
    rw [h₂, (liftSlot_ends _ _ _).2, Option.some.injEq] at h₃
    have e := g.source_getElem i.val i.isLt
    exact ⟨(congrArg Prod.fst e).trans h₃, (congrArg Prod.snd e).trans h₄⟩
  have hNR : (N ++ R.map (liftItem c g.source)).IsNodal := by
    refine isNodal_replace rfl rfl hl hp' ?_ hnn ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun a ha => hOe.mem_iff.2 (hOs ▸ ha)
    · rw [hNe, hOs]
      exact List.perm_append_comm.trans (hOe.symm.append_right _)
    · rw [List.filterMap_append, List.map_append, openOutIndices_map_liftItem]
      have e : ((N.filterMap openOutIndex).map Prod.fst).Perm
          ((List.finRange g.numIn).map (blockEndSlot c g.source) ++
            ((List.finRange g.numIn).map ι).map (liftSlot c g.source)) := by
        simp only [N, List.filterMap_flatMap, List.map_flatMap, List.filterMap_cons, openOutIndex,
          List.filterMap_nil, List.map_cons, List.map_nil, List.map_map]
        refine (List.Perm.flatMap_left _ fun i _ => List.Perm.swap _ _ _).trans ?_
        have h := (List.flatMap_append_perm (List.finRange g.numIn)
            (fun i => [blockEndSlot c g.source i])
          (fun i => [liftSlot c g.source (ι i)])).symm
        rw [← List.map_eq_flatMap, ← List.map_eq_flatMap] at h
        exact h
      refine (e.append_right _).trans ?_
      rw [List.append_assoc, ← List.map_append]
      exact ((hRout.map _).append_left _).trans (slots_perm c g.source)
    · simp [N, CellItem.word, List.flatMap_assoc]
      intro z o i hz
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp [N]
    · simp [N]
    · intro o a ha
      simp only [N, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, reduceCtorEq,
        false_or, List.not_mem_nil, or_false, CellItem.openOut.injEq] at ha
      obtain ⟨i, ha⟩ := ha
      have hm : (CellItem.disc [(v i.val, some ((openBoundary c).src (ι i))),
          (n₀ + i.val, some ((openBoundary c).tgt (ι i)))] : CellItem L _ _ _ _) ∈
          (N ++ R.map (liftItem c g.source) : CellList (openBoundary [])
            (openBoundary (c ++ g.source))) :=
        List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩)
      obtain ⟨h₁, h₂⟩ := labels_getElem hs hm (i := 0) (by simp [CellItem.word])
      obtain ⟨h₃, h₄⟩ := labels_getElem hs hm (i := 1) (by simp [CellItem.word])
      simp [CellItem.word] at h₁ h₂ h₃ h₄
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h₁, h₂, (liftSlot_ends _ _ _).1, (liftSlot_ends _ _ _).2]
        exact ⟨rfl, rfl⟩
      · rw [h₃, h₄, (blockEndSlot_ends _ _ _).1, (blockEndSlot_ends _ _ _).2, (hsrc i).1,
          (hsrc i).2]
        exact ⟨rfl, rfl⟩
  have hQm := hQ.mergeDisc hNR (hind _ _ hNR ?_)
  swap
  · have e : peelMeasure l = (if 3 ≤ g.branes.length then g.branes.length else 1) +
        peelMeasure R := by
      rw [show peelMeasure l = peelMeasure (O ++ R.map (liftItem c g.target)) from
          (hp'.map peelWeight).sum_eq, ← peelMeasure_map_liftItem c g.target R]
      simp [peelMeasure, O, peelWeight, Function.comp_def]
    have eN : peelMeasure (N ++ R.map (liftItem c g.source)) = g.numIn + peelMeasure R := by
      rw [← peelMeasure_map_liftItem c g.source R]
      simp [peelMeasure, N, peelWeight, List.flatMap_def, List.sum_flatten,
        Function.comp_def]
    omega
  -- the names of the slots in the merged cell
  let V := (List.range (g.numIn + g.numOut)).map v
  let f : ℕ → ℕ := fun z => if z ∈ V then 4 * V.idxOf z + 3 else 2 * z
  have hVn : V.Nodup := (congrArg List.Nodup hOs).mp (List.Nodup.of_append_left hnl)
  have hf : ∀ i < g.numIn + g.numOut, f (v i) = 4 * i + 3 := fun i hi => by
    have h := hVn.idxOf_getElem i (by simpa [V] using hi)
    simp only [V, List.getElem_map, List.getElem_range] at h
    simp only [f, if_pos (show v i ∈ V from List.mem_map_of_mem (List.mem_range.2 hi))]
    rw [show V.idxOf (v i) = i from h]
  have hfinj : ∀ z z', f z = f z' → z = z' := fun z z' e => by
    simp only [f] at e
    split_ifs at e with h h'
    · exact List.idxOf_inj h |>.1 (by omega)
    all_goals omega
  have hsurf := (upToSign_mergeDisc (K := K) (d := d) hNR).1
  have hmerged : (ChainFactorization.mergeDisc c g (N ++ R.map (liftItem c g.source))).Perm
      (((List.finRange g.numIn).flatMap fun i =>
        [.disc [(2 * v i.val, some ((openBoundary c).src (ι i))),
            (2 * (n₀ + i.val), some ((openBoundary c).tgt (ι i)))],
          .edge (4 * i.val + 3) (2 * (n₀ + i.val)),
          .openOut (liftSlot c g.target (ι i)) (2 * v i.val)]) ++
        (discHead (openBoundary []) c g ++
          (R.map (liftItem c g.target)).map (CellItem.mapSlots (2 * ·)))) := by
    rw [ChainFactorization.mergeDisc, List.map_append, map_mergeItem_liftItem (t := g.target)]
    refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_right _ ?_)
    simp only [N, List.map_flatMap, List.map_cons, List.map_nil, mergeItem]
    refine List.Perm.flatMap_left _ fun i _ => List.Perm.cons _ ?_
    rw [slotElim_liftSlot, slotElim_blockEndSlot]
    exact List.Perm.swap _ _ _
  have h₁ := UpToSign.absorb_many (K := K) (d := d) (fun i : Fin g.numIn => 2 * (n₀ + i.val))
    (fun i => 2 * v i.val) (fun i => 4 * i.val + 3)
    (fun i => some ((openBoundary c).tgt (ι i))) (fun i => some ((openBoundary c).src (ι i)))
    (fun i => liftSlot c g.target (ι i)) (List.finRange g.numIn) hsurf hmerged
  have hR₂ : (R.map (liftItem c g.target)).map (CellItem.mapSlots (2 * ·)) =
      (R.map (liftItem c g.target)).map (CellItem.mapSlots f) := by
    refine List.map_congr_left fun x hx => CellItem.mapSlots_congr x (fun a ha => ?_) fun a ha => ?_
    · refine (if_neg fun h => ?_).symm
      have hx' : a ∈ slots (R.map (liftItem c g.target) : CellList (openBoundary [])
          (openBoundary (c ++ g.target))) := mem_slots.2 ⟨x, hx, ha⟩
      rw [slots_map_liftItem] at hx'
      exact (List.nodup_append.1 hnl).2.2 a (hOs ▸ h) a hx' rfl
    · refine (if_neg fun h => ?_).symm
      have hn := ((hp'.flatMap_right CellItem.ends).nodup_iff.1
        (hl.ends_perm.nodup_iff.2 hl.nodup_slots))
      rw [List.flatMap_append] at hn
      exact (List.nodup_append.1 hn).2.2 a (hOe.mem_iff.2 h) a
        (List.mem_flatMap.2 ⟨x, hx, ha⟩) rfl
  have hperm : List.Perm (((List.finRange g.numIn).map fun i =>
      CellItem.openOut (liftSlot c g.target (ι i)) (4 * i.val + 3)) ++
        (discHead (openBoundary []) c g ++
          (R.map (liftItem c g.target)).map (CellItem.mapSlots (2 * ·))))
      (l.map (CellItem.mapSlots f)) := by
    refine ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.of_eq ?_)).trans
      (hp'.map (CellItem.mapSlots f)).symm
    rw [List.map_append, ← List.append_assoc, hR₂]
    refine congrArg (· ++ _) ?_
    simp only [discHead, O, List.map_append, List.map_cons, List.map_map, CellItem.mapSlots,
      List.cons_append]
    refine congrArg₂ List.cons (congrArg _ (List.map_congr_left fun p hp => ?_))
      (congrArg₂ (· ++ ·) (List.map_congr_left fun j _ => ?_) (List.map_congr_left fun i _ => ?_))
    · obtain ⟨-, h₂, -⟩ := List.mem_zipIdx hp
      simp only [Function.comp_apply, Prod.map_apply, id_eq, hf p.2 (by omega)]
    · simp only [Function.comp_apply, CellItem.mapSlots,
        hf (g.numIn + j.val) (Nat.add_lt_add_left j.isLt _)]
      rfl
    · simp only [Function.comp_apply, CellItem.mapSlots, hf i.val (by omega)]
  exact hQ.upToSign ((UpToSign.of_rename hl fun a _ b _ e => hfinj a b e).trans
    ((h₁.trans (.of_perm h₁.1 hperm)).symm hsurf)) hQm

end IsGenerationClosed

end ChainFactorization
