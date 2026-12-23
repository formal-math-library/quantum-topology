import Canon.Bridge.Proofs.ShadowStateSum.RowData
import Canon.Bridge.Proofs.ShadowStateSum.Picture.BlockRow
import Canon.Other.Proofs.Lemmas.Combinatorics.InvolutionPair
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Rows

/-!
# The full row of the data of a shadow

A row of blocks uses all five fingers of every block. So each block gets a twin, and an unused
finger is paired with that of the twin. The strands that are not used get directions that alternate
along them and their arcs are run in these, the used arcs staying as they are.

## Main definitions

* `Canon.ShadowRow.RowData.FullPair`, `Canon.ShadowRow.RowData.fullSide`: the pairs and the sides;
* `Canon.ShadowRow.RowData.fullBlocks`, `Canon.ShadowRow.RowData.fullCaps`: the two orders;
* `Canon.ShadowRow.RowData.fullDir`, `Canon.ShadowRow.RowData.fullPattern`: directions and blocks;
* `Canon.ShadowRow.RowData.keptSlots`: the used strands.

## Main results

* `Canon.ShadowRow.RowData.isBlockRow_full`
* `Canon.ShadowRow.RowData.staple_fullPattern`: the used arcs stay.
-/

open Function Set

noncomputable section

namespace Canon.ShadowRow.RowData

open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

attribute [local instance high] instBEqOfDecidableEq

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ)

/-- The pairs of the full row: two copies of the pairs and one for each unused finger. -/
abbrev FullPair : Type := (σ × Bool) ⊕ {p : ν × Fin 5 // p.2 ∉ R.fingers p.1}

/-- The side at a finger of the full row; the second copy is that at `true`. -/
def fullSide (ξ : ν × Bool) (k : Fin 5) : R.FullPair × Bool :=
  if h : k ∈ R.fingers ξ.1 then (.inl ((R.side ξ.1 k).1, ξ.2), (R.side ξ.1 k).2)
  else (.inr ⟨(ξ.1, k), h⟩, !ξ.2)

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem fullSide_of_mem {ξ : ν} (b : Bool) {k : Fin 5} (h : k ∈ R.fingers ξ) :
    R.fullSide (ξ, b) k = (.inl ((R.side ξ k).1, b), (R.side ξ k).2) := dif_pos h

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem bijective_fullSide :
    Bijective fun p : (ν × Bool) × Fin 5 => R.fullSide p.1 p.2 := by
  refine ⟨fun p q e => ?_, fun x => ?_⟩
  · obtain ⟨⟨ξ, b⟩, k⟩ := p
    obtain ⟨⟨η, c⟩, l⟩ := q
    simp only [fullSide] at e
    split_ifs at e with h h'
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨he, rfl⟩ := Prod.mk.inj (Sum.inl.inj e₁)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((R.existsUnique_side (R.side ξ k)).unique
        (y₁ := (ξ, k)) (y₂ := (η, l)) ⟨h, rfl⟩ ⟨h', (Prod.ext he e₂).symm⟩)
      rfl
    · simp at e
    · simp at e
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj e₁))
      cases b <;> cases c <;> simp_all
  · obtain ⟨⟨c, b⟩ | ⟨⟨ξ, k⟩, h⟩, e⟩ := x
    · obtain ⟨⟨ξ, k⟩, ⟨hk, hs⟩, -⟩ := R.existsUnique_side (c, e)
      exact ⟨((ξ, b), k), by simp [R.fullSide_of_mem b hk, show R.side ξ k = (c, e) from hs]⟩
    · exact ⟨((ξ, !e), k), by simp [fullSide, dif_neg h]⟩

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem fullSide_fst_ne (ξ : ν × Bool) {k l : Fin 5} (hkl : k ≠ l) :
    (R.fullSide ξ k).1 ≠ (R.fullSide ξ l).1 := by
  intro e
  simp only [fullSide] at e
  split_ifs at e with h h'
  · exact R.side_fst_ne _ k h l h' hkl (Prod.mk.inj (Sum.inl.inj e)).1
  · exact hkl (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj e))).2

/-- The blocks of the full row, from the left. -/
def fullPlaces : List (ν × Bool) :=
  (Finset.univ.toList.map fun ξ => (ξ, false)) ++ Finset.univ.toList.map fun ξ => (ξ, true)

omit [DecidableEq ν] in
theorem mem_fullPlaces (ξ : ν × Bool) : ξ ∈ (fullPlaces : List (ν × Bool)) := by
  obtain ⟨ξ, _ | _⟩ := ξ <;> simp [fullPlaces]

omit [DecidableEq ν] in
theorem nodup_fullPlaces : (fullPlaces : List (ν × Bool)).Nodup :=
  List.nodup_append'.2 ⟨(Finset.nodup_toList _).map fun a b h => (Prod.mk.inj h).1,
    (Finset.nodup_toList _).map fun a b h => (Prod.mk.inj h).1,
    fun x hx hy => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, -, hb⟩ := List.mem_map.1 hy
      simp at hb⟩

/-- The sides in the order of the blocks. -/
def fullBlocks : List (R.FullPair × Bool) :=
  fullPlaces.flatMap fun ξ => (List.finRange 5).map (R.fullSide ξ)

/-- The pairs of the full row, those of the first copy first. -/
def fullPairs : List R.FullPair :=
  (Finset.univ.toList.map fun c : σ => Sum.inl (c, false)) ++
    ((Finset.univ.toList.map fun c : σ => Sum.inl (c, true)) ++ Finset.univ.toList.map Sum.inr)

/-- The sides in the order of the arches. -/
def fullCaps : List (R.FullPair × Bool) := R.fullPairs.flatMap fun c => [(c, true), (c, false)]

omit [DecidableEq ν] [DecidableEq σ] in
theorem nodup_fullPairs : R.fullPairs.Nodup := by
  refine List.nodup_append'.2 ⟨(Finset.nodup_toList _).map fun a b h => by simpa using h,
    List.nodup_append'.2 ⟨(Finset.nodup_toList _).map fun a b h => by simpa using h,
      (Finset.nodup_toList _).map Sum.inr_injective, fun x hx hy => ?_⟩, fun x hx hy => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    simp at hy
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    simp at hy

omit [DecidableEq ν] [DecidableEq σ] in
theorem mem_fullPairs (c : R.FullPair) : c ∈ R.fullPairs := by
  obtain ⟨c, _ | _⟩ | p := c <;> simp [fullPairs]

theorem isPairedRow_full : CraneYetter.IsPairedRow R.fullBlocks R.fullCaps := by
  have hB : R.fullBlocks.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun ξ _ => (List.nodup_finRange 5).map fun k l e =>
      (Prod.mk.inj (R.bijective_fullSide.1 (a₁ := (ξ, k)) (a₂ := (ξ, l)) e)).2, ?_⟩
    refine nodup_fullPlaces.imp fun {a b} hab => fun x hx hy => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l, -, hl⟩ := List.mem_map.1 hy
    exact hab (Prod.mk.inj (R.bijective_fullSide.1 (a₁ := (b, l)) (a₂ := (a, k)) hl)).1.symm
  have hC : R.fullCaps.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun c _ => by simp, ?_⟩
    refine R.nodup_fullPairs.imp fun {a b} hab => fun x hx hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> exact hab (congrArg Prod.fst hy)
  have mB : ∀ x, x ∈ R.fullBlocks := fun x => by
    obtain ⟨⟨ξ, k⟩, rfl⟩ := R.bijective_fullSide.2 x
    exact List.mem_flatMap.2 ⟨ξ, mem_fullPlaces ξ, List.mem_map.2 ⟨k, by simp, rfl⟩⟩
  have mC : ∀ x, x ∈ R.fullCaps := fun ⟨c, b⟩ =>
    List.mem_flatMap.2 ⟨c, R.mem_fullPairs c, by cases b <;> simp⟩
  have hidx : ∀ c b, R.fullCaps.idxOf (c, b) =
      2 * R.fullPairs.idxOf c + [(c, true), (c, false)].idxOf (c, b) := fun c b =>
    ChainMail.idxOf_flatMap (n := 2) _ (fun _ => rfl) hC (R.mem_fullPairs c)
      (by cases b <;> simp)
  exact ⟨(List.perm_ext_iff_of_nodup hB hC).2 fun x => iff_of_true (mB x) (mC x), hC, mB,
    fun c => by rw [hidx]; simp, fun c => by rw [hidx, hidx]; simp⟩

/-- The strand at an end of an arc of the full row, before the dummy arcs are turned. -/
def fullEnd (p : ((ν × Bool) × Fin 10) × Bool) : (R.FullPair × Bool) × Fin 4 :=
  (R.fullSide p.1.1 ((R.pattern p.1.1.1).endAt p.1.2 p.2).1,
    ((R.pattern p.1.1.1).endAt p.1.2 p.2).2)

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem bijective_fullEnd : Bijective R.fullEnd := by
  refine ⟨fun p q e => ?_, fun x => ?_⟩
  · obtain ⟨⟨⟨ξ, b⟩, j⟩, d⟩ := p
    obtain ⟨⟨⟨η, c⟩, i⟩, d'⟩ := q
    simp only [fullEnd, Prod.mk.injEq] at e
    obtain ⟨h, hk⟩ := Prod.mk.inj (R.bijective_fullSide.1
      (a₁ := ((ξ, b), ((R.pattern ξ).endAt j d).1))
      (a₂ := ((η, c), ((R.pattern η).endAt i d').1)) e.1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((R.pattern ξ).bijective_endAt.1
      (a₁ := (j, d)) (a₂ := (i, d')) (Prod.ext hk e.2))
    rfl
  · obtain ⟨⟨ξ, k⟩, hk⟩ := R.bijective_fullSide.2 x.1
    obtain ⟨⟨j, d⟩, hj⟩ := (R.pattern ξ.1).bijective_endAt.2 (k, x.2)
    exact ⟨((ξ, j), d), by simp only [fullEnd]; simp only at hj hk; rw [hj, hk]⟩

omit [DecidableEq ν] [DecidableEq σ] in
/-- The directions can alternate along all arcs and arches of the full row. -/
theorem exists_alternatingDir :
    ∃ s : R.FullPair → Fin 4 → Bool, ∀ ξ j,
      pairDir s (R.fullEnd ((ξ, j), !false)).1 (R.fullEnd ((ξ, j), !false)).2 =
        !pairDir s (R.fullEnd ((ξ, j), false)).1 (R.fullEnd ((ξ, j), false)).2 := by
  classical
  let e := Equiv.ofBijective _ R.bijective_fullEnd
  let a : (R.FullPair × Bool) × Fin 4 → (R.FullPair × Bool) × Fin 4 := fun x =>
    e ((e.symm x).1, !(e.symm x).2)
  let c : (R.FullPair × Bool) × Fin 4 → (R.FullPair × Bool) × Fin 4 := fun x =>
    ((x.1.1, !x.1.2), x.2.rev)
  obtain ⟨H, hHa, hHc⟩ := InvolutionPair.exists_transversal (a := a) (b := c)
    (fun x => by simp [a]) (fun x => by simp [c]) (fun x h => by
      have := congrArg e.symm h
      simp only [a, e.symm_apply_apply] at this
      cases hd : (e.symm x).2 <;> simp [Prod.ext_iff, hd] at this)
    (fun x h => by
      have := congrArg (fun y => y.1.2) h
      cases hx : x.1.2 <;> simp [c, hx] at this)
  refine ⟨fun p m => decide (((p, true), m) ∈ H), fun ξ j => ?_⟩
  have key : ∀ x : (R.FullPair × Bool) × Fin 4,
      pairDir (fun p m => decide (((p, true), m) ∈ H)) x.1 x.2 = decide (x ∈ H) := by
    rintro ⟨⟨p, _ | _⟩, m⟩
    · have := hHc ((p, true), m.rev)
      simp only [c, Fin.rev_rev, Bool.not_true] at this
      by_cases hm : ((p, true), m.rev) ∈ H <;> simp [pairDir, hm, this]
    · simp [pairDir]
  have h := hHa (R.fullEnd ((ξ, j), false))
  have ha : a (R.fullEnd ((ξ, j), false)) = R.fullEnd ((ξ, j), !false) := by
    simp only [a]
    rw [show R.fullEnd ((ξ, j), false) = e ((ξ, j), false) from rfl, e.symm_apply_apply]
    rfl
  rw [ha] at h
  rw [key, key]
  by_cases hm : R.fullEnd ((ξ, j), false) ∈ H <;> simp [hm] <;> simpa [hm] using h

/-- Directions that alternate along all arcs and arches of the full row. -/
def alternatingDir : R.FullPair → Fin 4 → Bool := R.exists_alternatingDir.choose

/-- The used strands of the full row: those of the first copy. -/
def keptSlots : R.FullPair → Finset (Fin 4) :=
  Sum.elim (fun p => if p.2 then ∅ else R.slots p.1) fun _ => ∅

/-- The directions on the full row. -/
def fullDir (p : R.FullPair) (m : Fin 4) : Bool :=
  match p with
  | .inl (c, false) => if m ∈ R.slots c then R.dir c m else R.alternatingDir p m
  | _ => R.alternatingDir p m

/-- Whether an arc is used in the full row. -/
def IsKeptArc (ξ : ν × Bool) (j : Fin 10) : Prop := ξ.2 = false ∧ j ∈ R.usedArcs ξ.1

/-- The blocks of the full row: the dummy arcs run as the directions say. -/
def fullPattern (ξ : ν × Bool) : BlockPattern :=
  open Classical in
  (R.pattern ξ.1).turn fun j => !decide (R.IsKeptArc ξ j) &&
    !pairDir R.fullDir (R.fullEnd ((ξ, j), true)).1 (R.fullEnd ((ξ, j), true)).2

omit [DecidableEq ν] [DecidableEq σ] in
theorem endAt_fullPattern_of_kept {ξ : ν} {j : Fin 10} (h : j ∈ R.usedArcs ξ) (e : Bool) :
    (R.fullPattern (ξ, false)).endAt j e = (R.pattern ξ).endAt j e := by
  simp [fullPattern, BlockPattern.turn, IsKeptArc, h]

omit [DecidableEq ν] [DecidableEq σ] in
/-- The used arcs are the arcs of the patterns of the data. -/
theorem staple_fullPattern {ξ : ν} {j : Fin 10} (h : j ∈ R.usedArcs ξ) :
    (R.fullPattern (ξ, false)).staple j = (R.pattern ξ).staple j := by
  simp [BlockPattern.staple, BlockPattern.right, fullPattern, BlockPattern.turn, IsKeptArc, h]

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem pairSlot_fullSide {ξ : ν} (b : Bool) {k : Fin 5} (h : k ∈ R.fingers ξ) (m : Fin 4) :
    pairSlot (R.fullSide (ξ, b) k) m = (.inl ((R.side ξ k).1, b), (pairSlot (R.side ξ k) m).2) := by
  rw [R.fullSide_of_mem b h]
  rfl

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
/-- Of the strands at an end of an arc the kept ones are those of the kept arcs. -/
theorem mem_keptSlots_iff (ξ : ν × Bool) (j : Fin 10) (e : Bool) :
    (pairSlot (R.fullEnd ((ξ, j), e)).1 (R.fullEnd ((ξ, j), e)).2).2 ∈
        R.keptSlots (R.fullEnd ((ξ, j), e)).1.1 ↔ R.IsKeptArc ξ j := by
  obtain ⟨ξ, b⟩ := ξ
  simp only [fullEnd, IsKeptArc, R.mem_usedArcs_iff ξ j e, IsUsedAt]
  by_cases h : ((R.pattern ξ).endAt j e).1 ∈ R.fingers ξ
  · rw [R.pairSlot_fullSide b h, R.fullSide_of_mem b h]
    cases b <;> simp [keptSlots, h]
  · simp [fullSide, h, keptSlots]

omit [DecidableEq ν] [DecidableEq σ] in
theorem pairDir_fullEnd (ξ : ν × Bool) (j : Fin 10) (e : Bool) :
    (R.IsKeptArc ξ j → pairDir R.fullDir (R.fullEnd ((ξ, j), e)).1 (R.fullEnd ((ξ, j), e)).2 = e) ∧
      pairDir R.fullDir (R.fullEnd ((ξ, j), !e)).1 (R.fullEnd ((ξ, j), !e)).2 =
        !pairDir R.fullDir (R.fullEnd ((ξ, j), e)).1 (R.fullEnd ((ξ, j), e)).2 := by
  have hkept : ∀ d, R.IsKeptArc ξ j →
      pairDir R.fullDir (R.fullEnd ((ξ, j), d)).1 (R.fullEnd ((ξ, j), d)).2 = d := by
    rintro d hk
    obtain ⟨η, b⟩ := ξ
    obtain ⟨rfl, hj⟩ : b = false ∧ j ∈ R.usedArcs η := hk
    obtain ⟨hf, hm⟩ := (R.mem_usedArcs_iff η j d).1 hj
    have hd := R.pairDir_endAt η j d hf hm
    simp only [fullEnd, R.fullSide_of_mem false hf]
    generalize R.side η ((R.pattern η).endAt j d).1 = x at hm hd
    obtain ⟨c, _ | _⟩ := x <;> simp_all [pairDir, pairSlot, fullDir]
  have hdummy : ∀ d, ¬R.IsKeptArc ξ j →
      pairDir R.fullDir (R.fullEnd ((ξ, j), d)).1 (R.fullEnd ((ξ, j), d)).2 =
        pairDir R.alternatingDir (R.fullEnd ((ξ, j), d)).1 (R.fullEnd ((ξ, j), d)).2 := by
    intro d hk
    have hm := (R.mem_keptSlots_iff ξ j d).not.2 hk
    generalize R.fullEnd ((ξ, j), d) = x at hm
    obtain ⟨⟨⟨c, _ | _⟩ | p, _ | _⟩, m⟩ := x <;>
      simp_all [pairDir, pairSlot, fullDir, keptSlots]
  refine ⟨hkept e, ?_⟩
  by_cases hk : R.IsKeptArc ξ j
  · rw [hkept _ hk, hkept _ hk]
  · rw [hdummy _ hk, hdummy _ hk]
    cases e
    · exact R.exists_alternatingDir.choose_spec ξ j
    · have := R.exists_alternatingDir.choose_spec ξ j
      simp only [Bool.not_false, Bool.not_true, ← alternatingDir.eq_def] at this ⊢
      rw [this, Bool.not_not]

/-- **The full row is a row of blocks.** -/
theorem isBlockRow_full :
    IsBlockRow R.fullBlocks R.fullCaps R.fullDir (fun ξ => fullPlaces.idxOf ξ)
      (fun ξ => (R.fullPattern ξ).arcs) R.fullSide where
  paired := R.isPairedRow_full
  injective_place ξ η e := (List.idxOf_inj (mem_fullPlaces ξ)).1 e
  idxOf_side ξ k := by
    have h := R.isPairedRow_full
    rw [fullBlocks, ChainMail.idxOf_flatMap (n := 5) _ (fun _ => by simp)
      (h.perm.nodup_iff.2 h.nodup) (mem_fullPlaces ξ) (List.mem_map.2 ⟨k, by simp, rfl⟩)]
    congr 1
    have hinj : Injective (R.fullSide ξ) := fun a b e =>
      (Prod.mk.inj (R.bijective_fullSide.1 (a₁ := (ξ, a)) (a₂ := (ξ, b)) e)).2
    have hd : ((List.finRange 5).map (R.fullSide ξ)).Nodup := (List.nodup_finRange 5).map hinj
    have hk : (k : ℕ) < ((List.finRange 5).map (R.fullSide ξ)).length := by simp
    rw [show R.fullSide ξ k = ((List.finRange 5).map (R.fullSide ξ))[(k : ℕ)] by simp,
      hd.idxOf_getElem]
  exists_side x := by
    obtain ⟨⟨ξ, k⟩, hk⟩ := R.bijective_fullSide.2 x
    exact ⟨ξ, k, hk⟩
  side_fst_ne ξ _ _ h := R.fullSide_fst_ne ξ h
  pairDir_endAt ξ j e := by
    classical
    rw [BlockPattern.arcs_endAt]
    set b := !decide (R.IsKeptArc ξ j) &&
      !pairDir R.fullDir (R.fullEnd ((ξ, j), true)).1 (R.fullEnd ((ξ, j), true)).2 with hb
    show pairDir R.fullDir (R.fullEnd ((ξ, j), xor e b)).1 (R.fullEnd ((ξ, j), xor e b)).2 = e
    by_cases hk : R.IsKeptArc ξ j
    · rw [(R.pairDir_fullEnd ξ j _).1 hk, hb]
      simp [hk]
    · have h := (R.pairDir_fullEnd ξ j true).2
      simp only [Bool.not_true] at h
      rw [hb]
      cases ht : pairDir R.fullDir (R.fullEnd ((ξ, j), true)).1 (R.fullEnd ((ξ, j), true)).2 <;>
        cases e <;> simp [hk, ht] at h ⊢ <;> assumption

end Canon.ShadowRow.RowData

end
