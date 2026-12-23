/-
Corresponding fillings of two circles give the same words.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleRecut
import Canon.Lemmas.ChainFactorization.Cellular.RecutBijection

/-!
# Words of two glued circles

A slot on a corner is relabelled by the last slot placed before it.  So a filling of two circles
and the re-cut one put the same slots, with the same branes, in place of each slot of the list.

* `ChainFactorization.CirclePair.cornerRelabel_mark`: the brane of a corner in the two orders.
* `ChainFactorization.CirclePair.expand_eq`: the words are the same.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- The block at a slot of blocks with their branes. -/
theorem blockAt_pairBlocks (G : List (CellItem L W CI OI OO)) (P : List (ℕ × List ℕ)) (x : ℕ) :
    blockAt (pairBlocks G P) x = (blockOf P x).map (slotPair G) := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    obtain ⟨a, B⟩ := b
    simp only [blockAt, blockOf, pairBlocks, List.map_cons, List.lookup_cons] at ih ⊢
    cases x == a
    · exact ih
    · simp

/-- Slots off the corners are not relabelled. -/
theorem cornerRelabel_of_notMem {s : ℕ} {first : ℕ × Option L}
    {blocks : List (ℕ × List (ℕ × Option L))} {z : ℕ × Option L}
    (hz : z.1 ∉ blocks.map Prod.fst) : cornerRelabel s first blocks z = z := by
  have := IsCircleInsertion.expandSlot_of_notMem (s := s) (first := first) hz
  rw [expandSlot, List.cons_eq_cons] at this
  exact this.1

/-- The relabelling of a corner. -/
theorem cornerRelabel_split {s : ℕ} {first : ℕ × Option L}
    {blocks A C : List (ℕ × List (ℕ × Option L))} {z : ℕ × Option L} {B : List (ℕ × Option L)}
    (hb : blocks = A ++ (z.1, B) :: C) (hn : z.1 ∉ A.map Prod.fst) :
    cornerRelabel s first blocks z = (renameMark s first z.1, (lastPlaced first A).2) := by
  have hl : (cornerLabels first.2 blocks).lookup z.1 = some (lastPlaced first A).2 := by
    rw [hb, lookup_cornerLabels A C z.1 B first.2 hn, lastPlaced_snd]
  simp [cornerRelabel, hl, renameMark]

/-- The last slot placed depends on the slots placed alone. -/
theorem lastPlaced_congr {first : ℕ × Option L} {A A' : List (ℕ × List (ℕ × Option L))}
    (h : A.flatMap Prod.snd = A'.flatMap Prod.snd) : lastPlaced first A = lastPlaced first A' := by
  rw [lastPlaced, lastPlaced, h]

/-- The last slot placed is the last of those placed. -/
theorem getLast?_placed (first : ℕ × Option L) (A : List (ℕ × List (ℕ × Option L))) :
    (first :: A.flatMap Prod.snd).getLast? = some (lastPlaced first A) := by
  obtain ⟨u, hu⟩ := exists_append_lastPlaced first A
  rw [hu, List.getLast?_concat]

variable [DecidableEq W] [DecidableEq CI]

namespace CirclePair

variable {c e : W × CI} {G : List (CellItem L W CI OI OO)} (h : CirclePair c e G)
include h

section Words

variable {cf ef : ℕ × Option L} {cr er : List (ℕ × Option L)}
  (hc : wordAt G c.1 = cf :: cr) (he : wordAt G e.1 = ef :: er)
include hc he

theorem entries_eq : (recutData c e G).entries = cr.map Prod.fst ∧
    (recutData c e G).first = ef.1 ∧ (recutData c e G).rest = er.map Prod.fst ∧
      (recutData c e G).mark :: (recutData c e G).marks = cornersOf G (slotAt G e.2) := by
  obtain ⟨D, hD⟩ := h.right.circle.head
  simp [recutData, hc, he, hD]

/-- The slot pairs of both annuli. -/
theorem slotPair_words : (cr.map Prod.fst).map (slotPair G) = cr ∧
    (er.map Prod.fst).map (slotPair G) = er ∧ slotPair G ef.1 = ef := by
  have hn := h.left.wellFormed.nodup_slots
  refine ⟨map_slotPair_word hn h.left.annulus_mem fun z hz => by simp [CellItem.word, hc, hz],
    map_slotPair_word hn h.right.annulus_mem fun z hz => by simp [CellItem.word, he, hz], ?_⟩
  simp [slotPair, braneAfter_of_mem hn h.right.annulus_mem (z := ef) (by simp [CellItem.word, he])]

omit hc he in
/-- The slot and brane given to a slot when `c` is glued first with the blocks `P`. -/
theorem cornerRelabel_entry {P : List (ℕ × List (ℕ × Option L))}
    (hP : ∀ x ∈ P.map Prod.fst, x ∈ (recutData c e G).corners ∨ x ∈ (recutData c e G).marks)
    {t : ℕ} (ht : t ∈ (recutData c e G).entries) :
    cornerRelabel (slotAt G c.2) cf P (slotPair G t) = slotPair G t := by
  refine cornerRelabel_of_notMem fun hm => ?_
  rcases hP _ hm with hm | hm
  · exact (h.isValid.corners_off _ hm).2 ht
  · exact (Recut.entries_off h.isValid ht).2 (List.mem_cons_of_mem _ hm)

section Filled

variable {Q P : List (ℕ × List ℕ)}
  (hQ : Q ∈ fillings (hasRoom G) (cornersOf G (slotAt G e.2)) (er.map Prod.fst))
  (hPk : P.map Prod.fst = (recutData c e G).recutCorners Q)
  (hPf : P.flatMap Prod.snd = (recutData c e G).entries)
include hQ hPk hPf

omit hc hPf in
/-- Re-cut and original fillings relabel a corner alike. -/
theorem cornerRelabel_back {x : ℕ} (hx : x ∈ (recutData c e G).corners) :
    cornerRelabel (slotAt G c.2) cf (pairBlocks G ((recutData c e G).back (Q, P)).1)
        (slotPair G x) =
      cornerRelabel (slotAt G c.2) cf (pairBlocks G P) (slotPair G x) := by
  obtain ⟨hk, hf, -⟩ := h.spreading_data he hQ
  set R := recutData c e G
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
  have hxA : x ∉ A := fun hm =>
    (List.nodup_append.1 (hAB ▸ h.isValid.nodup_corners)).2.2 x hm x List.mem_cons_self rfl
  have hn := Recut.nodup_recutCorners h.isValid hk hf
  have hxA' : x ∉ A.flatMap (R.segment Q) := fun hm => by
    rw [Recut.recutCorners, hAB, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hn
    exact hn.2.2 x hm x (List.mem_append_left _ List.mem_cons_self) rfl
  have hPP : P = (R.recutCorners Q).map fun u => (u, blockOf P u) := by
    conv_lhs => rw [← map_blockOf (P := P) (hPk ▸ Recut.nodup_recutCorners h.isValid hk hf), hPk]
  rw [cornerRelabel_split (z := slotPair G x)
    (A := pairBlocks G (A.map fun y => (y, (R.segment Q y).flatMap (blockOf P))))
    (B := ((R.segment Q x).flatMap (blockOf P)).map (slotPair G))
    (C := pairBlocks G (B.map fun y => (y, (R.segment Q y).flatMap (blockOf P))))
    (by simp [Recut.back, hAB, pairBlocks, slotPair])
    (by simpa [pairBlocks, Function.comp_def, slotPair] using hxA),
    cornerRelabel_split (z := slotPair G x)
    (A := pairBlocks G ((A.flatMap (R.segment Q)).map fun u => (u, blockOf P u)))
    (B := (blockOf P x).map (slotPair G))
    (C := pairBlocks G ((blockOf (runs R.inWord (R.olds Q)) x ++ B.flatMap (R.segment Q)).map
      fun u => (u, blockOf P u)))
    (by
      conv_lhs => rw [hPP, Recut.recutCorners, hAB]
      simp [pairBlocks, Recut.segment, slotPair])
    (by simpa [pairBlocks, Function.comp_def, slotPair] using hxA')]
  refine congrArg (fun q : ℕ × Option L => (renameMark (slotAt G c.2) cf x, q.2))
    (lastPlaced_congr ?_)
  simp [flatMap_pairBlocks, List.flatMap_map, List.flatMap_assoc]

omit hc hPf in
/-- Re-cut and original fillings relabel the slots of the word alike. -/
theorem cornerRelabel_word {x : ℕ}
    (hx : x ∈ (recutData c e G).first :: (recutData c e G).rest) :
    cornerRelabel (slotAt G c.2) cf (pairBlocks G ((recutData c e G).back (Q, P)).1)
        (slotPair G x) =
      cornerRelabel (slotAt G c.2) cf (pairBlocks G P) (slotPair G x) := by
  obtain ⟨hk, hf, -⟩ := h.spreading_data he hQ
  by_cases hxC : x ∈ (recutData c e G).corners
  · exact h.cornerRelabel_back he hQ hPk hxC
  · have h₁ : x ∉ (pairBlocks G ((recutData c e G).back (Q, P)).1).map Prod.fst := by
      simpa [Recut.back, Function.comp_def] using hxC
    have h₂ : x ∉ (pairBlocks G P).map Prod.fst := by
      rw [map_fst_pairBlocks, hPk]
      exact Recut.notMem_recutCorners h.isValid hk hf hx hxC List.mem_cons_self
    rw [cornerRelabel_of_notMem h₁, cornerRelabel_of_notMem h₂]

omit hc hPk hPf in
/-- The names among the re-cut corners. -/
theorem mem_keys {x : ℕ} (hx : x ∈ (recutData c e G).recutCorners Q) :
    x ∈ (recutData c e G).corners ∨ x ∈ (recutData c e G).marks := by
  obtain ⟨hk, hf, -⟩ := h.spreading_data he hQ
  obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
  rcases Recut.mem_segment h.isValid hk hf hxy with rfl | ⟨-, hm⟩
  · exact Or.inl hy
  · exact Or.inr hm

/-- The brane of a corner of `e` in the two orders. -/
theorem cornerRelabel_mark {y : ℕ} {B : List ℕ} {Q₁ Q₂ : List (ℕ × List ℕ)}
    (hs : Q = Q₁ ++ (y, B) :: Q₂) (hne : Q₁ ≠ []) :
    (cornerRelabel (slotAt G c.2) cf (pairBlocks G P)
        (y, (lastPlaced ef (pairBlocks G Q₁)).2)).2 =
      (lastPlaced
        (cornerRelabel (slotAt G c.2) cf (pairBlocks G ((recutData c e G).back (Q, P)).1) ef)
        ((Q₁.map fun b => (b.1, blockOf P ((recutData c e G).head b.1) ++
          b.2.flatMap fun u => u :: blockOf P u)).map fun b => (b.1, b.2.map fun a =>
            cornerRelabel (slotAt G c.2) cf (pairBlocks G ((recutData c e G).back (Q, P)).1)
              (slotPair G a)))).2 := by
  obtain ⟨hk, hf, hQp⟩ := h.spreading_data he hQ
  obtain ⟨-, hfirst, -, -⟩ := h.entries_eq hc he
  obtain ⟨-, -, hef⟩ := h.slotPair_words hc he
  obtain ⟨v, M₁, M₂, W₁, W₂, hW, hseg, hO⟩ := Recut.exists_split_mark h.isValid hk hf hs hne
  set R := recutData c e G with hR
  have hv : v ∈ R.first :: R.rest := by rw [hW]; simp
  set g := fun a => cornerRelabel (slotAt G c.2) cf (pairBlocks G (R.back (Q, P)).1) (slotPair G a)
  have hent : ∀ u, ∀ w ∈ blockOf P u, w ∈ R.entries := fun u w hw => hPf ▸ mem_of_mem_blockOf hw
  have hlast : (lastPlaced ef (pairBlocks G Q₁)) = slotPair G v := by
    have hi := h.right.insertion he h.right_off hQp
    have hm := hi.lastPlaced_mem (pairBlocks G Q₁) (pairBlocks G ((y, B) :: Q₂))
      (by rw [hs]; simp [pairBlocks])
    have hn := braneAfter_of_mem h.left.wellFormed.nodup_slots h.right.annulus_mem
      (z := lastPlaced ef (pairBlocks G Q₁)) (by rw [CellItem.word, he]; exact hm)
    rw [h.anchor_name he hQ hs hne hseg hO hv] at hn
    exact Prod.ext (h.anchor_name he hQ hs hne hseg hO hv) hn.symm
  rw [hlast]
  have hrhs : (lastPlaced (g R.first)
      ((Q₁.map fun b => (b.1, blockOf P (R.head b.1) ++ b.2.flatMap fun u => u :: blockOf P u)).map
        fun b => (b.1, b.2.map g))) =
      g (((v :: M₁).flatMap (blockOf P)).getLast?.getD v) := by
    have e1 := Recut.getLast?_follow h.isValid hk hf hent hs hne hseg hO hv
    have e2 := congrArg (Option.map g) e1
    rw [← List.getLast?_map, List.map_cons, List.getLast?_cons (a := v), Option.map_some] at e2
    have e3 := getLast?_placed (g R.first)
      ((Q₁.map fun b => (b.1, blockOf P (R.head b.1) ++ b.2.flatMap fun u => u :: blockOf P u)).map
        fun b => (b.1, b.2.map g))
    simp only [List.flatMap_map, List.map_flatMap] at e2 e3
    exact Option.some.inj (e3.symm.trans e2)
  have hgf : g R.first = cornerRelabel (slotAt G c.2) cf (pairBlocks G (R.back (Q, P)).1) ef := by
    simp only [g, hfirst, hef]
  rw [← hgf]
  rw [hrhs]
  by_cases hvC : v ∈ R.corners
  · obtain ⟨A, C, hAC⟩ := List.append_of_mem hvC
    have hn := Recut.nodup_recutCorners h.isValid hk hf
    have hrec : R.recutCorners Q = (A.flatMap (R.segment Q) ++ v :: M₁) ++
        y :: (M₂ ++ C.flatMap (R.segment Q)) := by
      simp [Recut.recutCorners, hAC, hseg]
    have hPP : P = (R.recutCorners Q).map fun u => (u, blockOf P u) := by
      conv_lhs => rw [← map_blockOf (P := P) (hPk ▸ hn), hPk]
    rw [cornerRelabel_split (z := (y, (slotPair G v).2))
      (A := pairBlocks G ((A.flatMap (R.segment Q) ++ v :: M₁).map fun u => (u, blockOf P u)))
      (B := (blockOf P y).map (slotPair G))
      (C := pairBlocks G ((M₂ ++ C.flatMap (R.segment Q)).map fun u => (u, blockOf P u)))
      (by conv_lhs => rw [hPP, hrec]
          simp [pairBlocks])
      (by
        rw [map_fst_pairBlocks, List.map_map, Function.comp_def, List.map_id']
        exact fun hm => (List.nodup_append.1 (hrec ▸ hn)).2.2 y hm y List.mem_cons_self rfl)]
    dsimp only
    cases hl : ((v :: M₁).flatMap (blockOf P)).getLast? with
    | none =>
      have hnil := List.getLast?_eq_none_iff.1 hl
      simp only [g, Option.getD_none]
      rw [h.cornerRelabel_back he hQ hPk hvC, cornerRelabel_split (z := slotPair G v)
        (A := pairBlocks G ((A.flatMap (R.segment Q)).map fun u => (u, blockOf P u)))
        (B := (blockOf P v).map (slotPair G))
        (C := pairBlocks G ((M₁ ++ y :: (M₂ ++ C.flatMap (R.segment Q))).map
          fun u => (u, blockOf P u)))
        (by conv_lhs => rw [hPP, hrec]
            simp [pairBlocks, slotPair])
        (by
          rw [map_fst_pairBlocks, List.map_map, Function.comp_def, List.map_id']
          intro hm
          rw [hrec, List.append_assoc, List.nodup_append] at hn
          exact hn.2.2 v hm v (by simp) rfl)]
      dsimp only
      refine congrArg Prod.snd (lastPlaced_congr ?_)
      simp only [flatMap_pairBlocks, List.flatMap_map, List.flatMap_append]
      rw [hnil, List.append_nil]
    | some t =>
      simp only [g, Option.getD_some]
      have htm : t ∈ (v :: M₁).flatMap (blockOf P) := List.mem_of_getLast? hl
      obtain ⟨u, -, ht⟩ := List.mem_flatMap.1 htm
      rw [h.cornerRelabel_entry (fun x hx => Or.inl (by
        simpa [Recut.back, Function.comp_def] using hx)) (hent u t ht)]
      have e := getLast?_placed cf
        (pairBlocks G ((A.flatMap (R.segment Q) ++ v :: M₁).map fun u => (u, blockOf P u)))
      rw [flatMap_pairBlocks, List.flatMap_map, List.flatMap_append, List.map_append,
        ← List.cons_append] at e
      rw [List.getLast?_append, List.getLast?_map, hl] at e
      exact congrArg Prod.snd (Option.some.inj e).symm
  · have hoff : ∀ u ∈ R.segment Q v, u ∉ R.recutCorners Q := fun u hu =>
      Recut.notMem_recutCorners h.isValid hk hf hv hvC hu
    have hnil : (v :: M₁).flatMap (blockOf P) = [] := List.flatMap_eq_nil_iff.2 fun u hu =>
      blockOf_eq_nil (hPk ▸ hoff u (by rw [hseg]; exact List.mem_append_left _ hu))
    have hy : y ∉ (pairBlocks G P).map Prod.fst := by
      rw [map_fst_pairBlocks, hPk]
      exact hoff y (by rw [hseg]; simp)
    rw [hnil, cornerRelabel_of_notMem (z := (y, (slotPair G v).2)) hy]
    simp only [g, List.getLast?_nil, Option.getD_none]
    rw [cornerRelabel_of_notMem (by simpa [Recut.back, Function.comp_def, slotPair] using hvC)]

/-- **Corresponding fillings give the same word.** -/
theorem expand_eq {x : CellItem L W CI OI OO} (hx : x ∈ G) (hxc : x.annulusIndex ≠ some c.1)
    (hxe : x.annulusIndex ≠ some e.1) {z : ℕ × Option L} (hz : z ∈ x.word) :
    (expandSlot (slotAt G c.2) cf (pairBlocks G ((recutData c e G).back (Q, P)).1) z).flatMap
        (expandSlot (slotAt G e.2)
          (cornerRelabel (slotAt G c.2) cf (pairBlocks G ((recutData c e G).back (Q, P)).1) ef)
          (((recutData c e G).back (Q, P)).2.map fun b => (b.1, b.2.map fun a =>
            cornerRelabel (slotAt G c.2) cf (pairBlocks G ((recutData c e G).back (Q, P)).1)
              (slotPair G a)))) =
      (expandSlot (slotAt G e.2) ef (pairBlocks G Q) z).flatMap
        (expandSlot (slotAt G c.2) cf (pairBlocks G P)) := by
  obtain ⟨hk, hf, -⟩ := h.spreading_data he hQ
  obtain ⟨hent', hfirst, -, hD⟩ := h.entries_eq hc he
  obtain ⟨-, -, hef⟩ := h.slotPair_words hc he
  set R := recutData c e G with hR
  have hv := h.isValid
  have hcw : z.1 ∉ (wordAt G c.1).map Prod.fst := h.left.notMem_word hx hxc hz
  have hew : z.1 ∉ (wordAt G e.1).map Prod.fst := h.right.notMem_word hx hxe hz
  have hzw : z.1 ∉ R.first :: R.rest := fun hm => hew (by
    simpa [hR, recutData, he] using hm)
  have hzz : slotPair G z.1 = z := by
    simp [slotPair, braneAfter_of_mem h.left.wellFormed.nodup_slots hx hz]
  set P₁ := (R.back (Q, P)).1 with hP₁
  set g := fun a => cornerRelabel (slotAt G c.2) cf (pairBlocks G P₁) (slotPair G a) with hg
  have hkey1 : P₁.map Prod.fst = R.corners := by simp [hP₁, Recut.back, Function.comp_def]
  have hent : ∀ u, ∀ w ∈ blockOf P u, w ∈ R.entries := fun u w hw => hPf ▸ mem_of_mem_blockOf hw
  have hkey2 : ((R.back (Q, P)).2.map fun b => (b.1, b.2.map g)).map Prod.fst =
      R.mark :: R.marks := by simp [Recut.back, Function.comp_def, ← hk]
  have hexp : ∀ u, u ∈ R.first :: R.rest → g u :: (blockOf P u).map g =
      expandSlot (slotAt G c.2) cf (pairBlocks G P) (slotPair G u) := fun u hu => by
    rw [expandSlot, ← h.cornerRelabel_word he hQ hPk hu]
    refine congrArg₂ List.cons rfl ?_
    rw [show blockAt (pairBlocks G P) (slotPair G u).1 = _ from blockAt_pairBlocks G P u]
    exact List.map_congr_left fun t ht => h.cornerRelabel_entry
      (fun y hy => Or.inl (by simpa [hkey1] using hy)) (hent u t ht)
  by_cases hzC : z.1 ∈ R.corners
  · have hzD : z.1 ∉ R.mark :: R.marks := (hv.corners_off _ hzC).1
    have hzQ : z.1 ∉ (pairBlocks G Q).map Prod.fst := by rw [map_fst_pairBlocks, hk]; exact hzD
    rw [IsCircleInsertion.expandSlot_of_notMem (s := slotAt G e.2) (first := ef) hzQ,
      List.flatMap_singleton]
    have hblock : blockAt (pairBlocks G P₁) z.1 = blockAt (pairBlocks G P) z.1 := by
      rw [blockAt_pairBlocks, blockAt_pairBlocks,
        show blockOf P₁ z.1 = (R.segment Q z.1).flatMap (blockOf P) from
          blockOf_eq (P := P₁) (b := (z.1, (R.segment Q z.1).flatMap (blockOf P)))
            (hkey1 ▸ hv.nodup_corners) (List.mem_map.2 ⟨_, hzC, rfl⟩),
        Recut.segment_of_notMem hv hk hf hzw]
      simp
    have hfix : ∀ a ∈ expandSlot (slotAt G c.2) cf (pairBlocks G P₁) z,
        a.1 ∉ ((R.back (Q, P)).2.map fun b => (b.1, b.2.map g)).map Prod.fst := fun a ha => by
      rw [hkey2]
      rcases List.mem_cons.1 ha with rfl | ha
      · have hname : (cornerRelabel (slotAt G c.2) cf (pairBlocks G P₁) z).1 =
            renameMark (slotAt G c.2) cf z.1 := by
          obtain ⟨A, B, Q', hb⟩ := IsCircleInsertion.exists_split_corner
            (blocks := pairBlocks G P₁) (x := z.1) (by simpa [hkey1] using hzC)
          have hnA : z.1 ∉ A.map Prod.fst := fun hm => by
            have hn := hkey1 ▸ hv.nodup_corners
            rw [← map_fst_pairBlocks G P₁, hb, List.map_append, List.map_cons] at hn
            exact (List.nodup_append.1 hn).2.2 _ hm _ List.mem_cons_self rfl
          rw [cornerRelabel_split hb hnA]
        rw [hname, renameMark]
        split
        · rw [hD]
          exact fun hm => h.right_off_left _ hm (by simp [hc])
        · exact hzD
      · rw [blockAt_pairBlocks] at ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        refine (Recut.entries_off hv ?_).2
        obtain ⟨b, hb, htb⟩ := List.mem_flatMap.1 (mem_of_mem_blockOf ht)
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
        obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 htb
        exact hent u _ hu
    have e1 : ∀ l : List (ℕ × Option L),
        (∀ a ∈ l, a.1 ∉ ((R.back (Q, P)).2.map fun b => (b.1, b.2.map g)).map Prod.fst) →
          l.flatMap (expandSlot (slotAt G e.2) (cornerRelabel (slotAt G c.2) cf
            (pairBlocks G P₁) ef) ((R.back (Q, P)).2.map fun b => (b.1, b.2.map g))) = l := by
      intro l hl
      conv_rhs => rw [← List.flatMap_singleton' l]
      simp only [List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun a ha =>
        IsCircleInsertion.expandSlot_of_notMem (hl a ha))
    rw [e1 _ hfix, expandSlot, expandSlot, hblock]
    conv_lhs => rw [← hzz]
    conv_rhs => rw [← hzz]
    rw [h.cornerRelabel_back he hQ hPk hzC]
  · have hzP : z.1 ∉ (pairBlocks G P₁).map Prod.fst := by
      rw [map_fst_pairBlocks, hkey1]; exact hzC
    rw [IsCircleInsertion.expandSlot_of_notMem (s := slotAt G c.2) (first := cf) hzP,
      List.flatMap_singleton]
    by_cases hzD : z.1 ∈ R.mark :: R.marks
    · obtain ⟨⟨y, B⟩, hb, hy⟩ := List.mem_map.1 (hk ▸ hzD : z.1 ∈ Q.map Prod.fst)
      obtain ⟨Q₁, Q₂, hs⟩ := List.append_of_mem hb
      obtain ⟨y', l⟩ := z
      obtain rfl : y = y' := hy
      have hnQ : (Q.map Prod.fst).Nodup := hk ▸ Recut.nodup_marks hv
      have hyQ : y ∉ Q₁.map Prod.fst := fun hm => by
        rw [hs, List.map_append, List.map_cons] at hnQ
        exact (List.nodup_append.1 hnQ).2.2 y hm y List.mem_cons_self rfl
      have hl1 : cornerRelabel (slotAt G e.2) ef (pairBlocks G Q) (y, l) =
          (renameMark (slotAt G e.2) ef y, (lastPlaced ef (pairBlocks G Q₁)).2) :=
        cornerRelabel_split (z := (y, l)) (A := pairBlocks G Q₁) (B := B.map (slotPair G))
          (C := pairBlocks G Q₂) (by rw [hs]; simp [pairBlocks]) (by simpa using hyQ)
      set S := fun T : List (ℕ × List ℕ) => (T.map fun b => (b.1, blockOf P (R.head b.1) ++
        b.2.flatMap fun u => u :: blockOf P u)).map fun b => (b.1, b.2.map g) with hS
      have hsS : (R.back (Q, P)).2.map (fun b => (b.1, b.2.map g)) =
          S Q₁ ++ (y, (blockOf P (R.head y) ++ B.flatMap fun u => u :: blockOf P u).map g) ::
            S Q₂ := by
        simp [hS, Recut.back, hs]
      have hl2 := cornerRelabel_split (z := (y, l)) (s := slotAt G e.2)
        (first := cornerRelabel (slotAt G c.2) cf (pairBlocks G P₁) ef) hsS
        (by simpa [hS, Function.comp_def] using hyQ)
      have hblk : blockAt ((R.back (Q, P)).2.map fun b => (b.1, b.2.map g)) y =
          (blockOf P (R.head y) ++ B.flatMap fun u => u :: blockOf P u).map g := by
        have := blockOf_eq (P := (R.back (Q, P)).2.map fun b => (b.1, b.2.map g))
          (b := (y, (blockOf P (R.head y) ++ B.flatMap fun u => u :: blockOf P u).map g))
          (hkey2 ▸ Recut.nodup_marks hv) (by rw [hsS]; simp)
        exact this
      have hblkQ : blockAt (pairBlocks G Q) y = B.map (slotPair G) := by
        rw [blockAt_pairBlocks, blockOf_eq hnQ (b := (y, B)) hb]
      rw [expandSlot, hl2, hblk, expandSlot, hl1, hblkQ, List.flatMap_cons, List.flatMap_map,
        List.map_append, List.map_flatMap]
      have hrest : (B.flatMap fun u => (u :: blockOf P u).map g) =
          B.flatMap fun u => expandSlot (slotAt G c.2) cf (pairBlocks G P) (slotPair G u) := by
        simp only [List.flatMap_def]
        refine congrArg List.flatten (List.map_congr_left fun u hu => ?_)
        exact hexp u (List.mem_cons_of_mem _ (Recut.mem_rest_of_block hf hb hu))
      have hRh : R.head y = renameMark (slotAt G e.2) ef y := by
        rw [Recut.head, renameMark, hfirst]
        rfl
      have hhead : expandSlot (slotAt G c.2) cf (pairBlocks G P)
          (renameMark (slotAt G e.2) ef y, (lastPlaced ef (pairBlocks G Q₁)).2) =
          (renameMark (slotAt G e.2) (cornerRelabel (slotAt G c.2) cf (pairBlocks G P₁) ef) y,
            (lastPlaced (cornerRelabel (slotAt G c.2) cf (pairBlocks G P₁) ef) (S Q₁)).2) ::
            (blockOf P (R.head y)).map g := by
        rcases List.eq_nil_or_concat Q₁ with rfl | ⟨Q₁', q, hq⟩
        · obtain rfl : y = slotAt G e.2 := by
            rw [hs, List.nil_append, List.map_cons, List.cons.injEq] at hk
            exact hk.1
          rw [hRh]
          simp only [renameMark, if_pos, hS, List.map_nil]
          have e0 : ∀ f0 : ℕ × Option L, (f0.1, (lastPlaced f0 []).2) = f0 := fun f0 => by
            simp [lastPlaced]
          rw [show pairBlocks G [] = [] from rfl, e0, e0, ← hef, ← hfirst, hfirst]
          rw [show cornerRelabel (slotAt G c.2) cf (pairBlocks G P₁) (slotPair G ef.1) =
            g ef.1 from rfl]
          exact (hexp ef.1 (by simp [hfirst])).symm
        · have hne : Q₁ ≠ [] := by simp [hq]
          have hym : y ∈ R.marks := Recut.mem_marks_of_split hk hs hne
          have hye : y ≠ slotAt G e.2 := fun hye =>
            Recut.mark_notMem hv ((show y = R.mark from hye) ▸ hym)
          have hyc : y ≠ slotAt G c.2 := fun hyc =>
            (hv.corners_off (slotAt G c.2) h.left.circle.self_mem).1
              (hyc ▸ List.mem_cons_of_mem _ hym)
          rw [hRh, renameMark, if_neg hye, renameMark, if_neg hye, expandSlot]
          refine congrArg₂ List.cons (Prod.ext ?_ ?_) ?_
          · by_cases hyP : y ∈ (pairBlocks G P).map Prod.fst
            · obtain ⟨A, B', Q', hb'⟩ := IsCircleInsertion.exists_split_corner hyP
              have hnA : y ∉ A.map Prod.fst := fun hm => by
                have hn := Recut.nodup_recutCorners hv hk hf
                rw [← hPk, ← map_fst_pairBlocks G P, hb', List.map_append, List.map_cons] at hn
                exact (List.nodup_append.1 hn).2.2 _ hm _ List.mem_cons_self rfl
              rw [cornerRelabel_split (z := (y, _)) hb' hnA, renameMark, if_neg hyc]
            · rw [cornerRelabel_of_notMem hyP]
          · exact h.cornerRelabel_mark hc he hQ hPk hPf hs hne
          · rw [blockAt_pairBlocks]
            exact List.map_congr_left fun t ht => (h.cornerRelabel_entry
              (fun a ha => Or.inl (by simpa [hkey1] using ha)) (hent y t ht)).symm
      rw [hhead, List.cons_append, hrest]
    · have hz2 : z.1 ∉ (pairBlocks G P).map Prod.fst := by
        rw [map_fst_pairBlocks, hPk]
        intro hm
        rcases h.mem_keys he hQ hm with hm | hm
        · exact hzC hm
        · exact hzD (List.mem_cons_of_mem _ hm)
      rw [IsCircleInsertion.expandSlot_of_notMem (hkey2 ▸ hzD),
        IsCircleInsertion.expandSlot_of_notMem (by simpa [hk] using hzD), List.flatMap_singleton,
        IsCircleInsertion.expandSlot_of_notMem hz2]

end Filled

end Words

end CirclePair

end ChainFactorization
