/-
Items of a pair of cells inside a larger list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleInsertion
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor
import Canon.Lemmas.ChainFactorization.Cellular.OpenGlue

/-!
# Embedding items

An item of a pair of cells is placed in a larger list by renaming slots and boundaries; glued
incoming open boundaries are dropped and glued outgoing ones become edges.  Inserting slots and
relabelling corners commute with this.

* `ChainFactorization.CellItem.embed`: the embedding of one item.
* `ChainFactorization.foldr_insertAfter_embed`: insertions commute with it, with equal exponents.
* `ChainFactorization.expandSlot_rename`: expanded slots are renamed.
* `ChainFactorization.foldr_insertAfter_between`: items in front and behind.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type}

/-- An item placed in a larger list: slots go by `φ`, boundaries by the other maps, an outgoing
open boundary sent to `Sum.inr a` becoming an edge from the slot `a`. -/
def CellItem.embed (φ : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fIn : OI → Option OI')
    (fOut : OO → Option (OO' ⊕ ℕ)) :
    CellItem L W CI OI OO → Option (CellItem L W' CI' OI' OO')
  | .freeDisc l => some (.freeDisc l)
  | .disc w => some (.disc (w.map (Prod.map φ id)))
  | .annulus c w => some (.annulus (fW c) (w.map (Prod.map φ id)))
  | .edge a b => some (.edge (φ a) (φ b))
  | .closedIn c a => some (.closedIn (fCI c) (φ a))
  | .openIn o a => (fIn o).map fun o' => .openIn o' (φ a)
  | .openOut o b => (fOut o).map (Sum.elim (fun o' => .openOut o' (φ b)) fun a => .edge a (φ b))

variable {φ : ℕ → ℕ} {fW : W → W'} {fCI : CI → CI'} {fIn : OI → Option OI'}
  {fOut : OO → Option (OO' ⊕ ℕ)}

/-- An embedded item has the renamed word. -/
theorem word_embed (x : CellItem L W CI OI OO) :
    (x.embed φ fW fCI fIn fOut).elim [] CellItem.word = x.word.map (Prod.map φ id) := by
  cases x with
  | openIn o a => cases h : fIn o <;> simp [CellItem.embed, CellItem.word, h]
  | openOut o b => rcases h : fOut o with _ | (o' | a) <;> simp [CellItem.embed, CellItem.word, h]
  | _ => rfl

/-- An embedded item has the same degree, outgoing boundaries being kept. -/
theorem degree_embed (d : ℤ) {x : CellItem L W CI OI OO}
    (hx : ∀ o b, x = .openOut o b → (fOut o).isSome) :
    (x.embed φ fW fCI fIn fOut).elim 0 (CellItem.degree d) = x.degree d := by
  cases x with
  | openIn o a =>
    cases h : fIn o <;>
      simp [CellItem.embed, CellItem.degree, CellItem.cellDim, CellItem.detCount, h]
  | openOut o b =>
    have := hx o b rfl
    rcases h : fOut o with _ | (o' | a)
    · simp [h] at this
    all_goals simp [CellItem.embed, CellItem.degree, CellItem.cellDim, CellItem.detCount, h]
  | _ => simp [CellItem.embed, CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- Embedding commutes with changes of words. -/
theorem embed_modifyWord {f f₀ : List (ℕ × Option L) → List (ℕ × Option L)}
    (x : CellItem L W CI OI OO)
    (hf : f (x.word.map (Prod.map φ id)) = (f₀ x.word).map (Prod.map φ id)) :
    (x.modifyWord f₀).embed φ fW fCI fIn fOut =
      (x.embed φ fW fCI fIn fOut).map (CellItem.modifyWord f) := by
  cases x with
  | openIn o a => cases h : fIn o <;> simp [CellItem.embed, CellItem.modifyWord, h]
  | openOut o b =>
    rcases h : fOut o with _ | (o' | a) <;> simp [CellItem.embed, CellItem.modifyWord, h]
  | disc w =>
    simp only [CellItem.word] at hf
    simp [CellItem.embed, CellItem.modifyWord, hf]
  | annulus c w =>
    simp only [CellItem.word] at hf
    simp [CellItem.embed, CellItem.modifyWord, hf]
  | _ => rfl

/-- The annulus of an embedded item. -/
theorem annulusIndex_embed (x : CellItem L W CI OI OO) :
    (x.embed φ fW fCI fIn fOut).bind CellItem.annulusIndex = x.annulusIndex.map fW := by
  cases x with
  | openIn o a => cases h : fIn o <;> simp [CellItem.embed, CellItem.annulusIndex, h]
  | openOut o b =>
    rcases h : fOut o with _ | (o' | a) <;> simp [CellItem.embed, CellItem.annulusIndex, h]
  | _ => rfl

/-- The closed boundary of an embedded item. -/
theorem closedInIndex_embed (x : CellItem L W CI OI OO) :
    (x.embed φ fW fCI fIn fOut).bind CellItem.closedInIndex =
      x.closedInIndex.map (Prod.map fCI φ) := by
  cases x with
  | openIn o a => cases h : fIn o <;> simp [CellItem.embed, CellItem.closedInIndex, h]
  | openOut o b =>
    rcases h : fOut o with _ | (o' | a) <;> simp [CellItem.embed, CellItem.closedInIndex, h]
  | _ => rfl

/-- An embedded list has the renamed slots. -/
theorem itemSlots_embed (g : List (CellItem L W CI OI OO)) :
    itemSlots (g.filterMap (CellItem.embed φ fW fCI fIn fOut)) = (itemSlots g).map φ := by
  rw [itemSlots, itemSlots, CellList.flatMap_word_filterMap φ _ word_embed, List.map_map,
    List.map_map]
  rfl

/-- An item of a word is placed in the larger list. -/
theorem exists_embed_of_word {x : CellItem L W CI OI OO} (hx : x.word ≠ []) :
    ∃ y, x.embed φ fW fCI fIn fOut = some y ∧ y.word = x.word.map (Prod.map φ id) := by
  cases x <;> simp_all [CellItem.embed, CellItem.word]

/-- Blocks with renamed slots. -/
def renameBlocks (φ : ℕ → ℕ) (blocks : List (ℕ × List (ℕ × Option L))) :
    List (ℕ × List (ℕ × Option L)) :=
  blocks.map fun b => (φ b.1, b.2.map (Prod.map φ id))

variable (hφ : Function.Injective φ)
include hφ

/-- Insertion commutes with embedding. -/
theorem insertAfter_embed (d : ℤ) {x : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)}
    (hg : ∀ y ∈ g, ∀ o b, y = .openOut o b → (fOut o).isSome) :
    insertAfter d (φ x) (B.map (Prod.map φ id)) (g.filterMap (CellItem.embed φ fW fCI fIn fOut)) =
      ((insertAfter d x B g).1,
        (insertAfter d x B g).2.filterMap (CellItem.embed φ fW fCI fIn fOut)) := by
  induction g with
  | nil => rfl
  | cons y g ih =>
    have ih := ih fun z hz => hg z (List.mem_cons_of_mem _ hz)
    have hdeg := degree_embed (φ := φ) (fW := fW) (fCI := fCI) (fIn := fIn) (fOut := fOut) d
      (hg y List.mem_cons_self)
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨a, l, c, hw, ha⟩ := exists_split hy
      obtain ⟨y', hy', hw'⟩ := exists_embed_of_word (φ := φ) (fW := fW) (fCI := fCI) (fIn := fIn)
        (fOut := fOut) (x := y) (by rw [hw]; simp)
      have he : (y.modifyWord fun _ => a ++ (x, l) :: (B ++ c)).embed φ fW fCI fIn fOut =
          some (y'.modifyWord fun _ => a.map (Prod.map φ id) ++
            (φ x, l) :: (B.map (Prod.map φ id) ++ c.map (Prod.map φ id))) := by
        rw [embed_modifyWord (f := fun _ => a.map (Prod.map φ id) ++
            (φ x, l) :: (B.map (Prod.map φ id) ++ c.map (Prod.map φ id))) y (by simp), hy']
        rfl
      rw [List.filterMap_cons_some hy', insertAfter_cons_split d B g hw ha,
        insertAfter_cons_split d (B.map (Prod.map φ id)) _ (a := a.map (Prod.map φ id))
          (c := c.map (Prod.map φ id)) (l := l) (x := φ x) (by rw [hw', hw]; simp)
          (fun hm => ha (by
            simp only [List.map_map, List.mem_map, Function.comp_apply, Prod.map_fst] at hm
            obtain ⟨z, hz, e⟩ := hm
            exact List.mem_map.2 ⟨z, hz, hφ e⟩)),
        List.filterMap_cons_some he]
      simp
    · cases hy' : y.embed φ fW fCI fIn fOut with
      | none =>
        rw [hy'] at hdeg
        rw [List.filterMap_cons_none hy', insertAfter_cons_of_notMem d B g hy, ih,
          List.filterMap_cons_none hy', ← hdeg]
        simp
      | some y' =>
        have hw' := word_embed (φ := φ) (fW := fW) (fCI := fCI) (fIn := fIn) (fOut := fOut) y
        rw [hy'] at hdeg hw'
        simp only [Option.elim_some] at hdeg hw'
        have hy2 : φ x ∉ y'.word.map Prod.fst := fun hm => hy (by
          rw [hw', List.map_map] at hm
          obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
          exact List.mem_map.2 ⟨z, hz, hφ e⟩)
        rw [List.filterMap_cons_some hy', insertAfter_cons_of_notMem d B g hy,
          insertAfter_cons_of_notMem d _ _ hy2, ih, List.filterMap_cons_some hy', hdeg,
          List.length_map]

/-- Families of insertions commute with embedding. -/
theorem foldr_insertAfter_embed (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g : List (CellItem L W CI OI OO)}
    (hg : ∀ y ∈ g, ∀ o b, y = .openOut o b → (fOut o).isSome) :
    (renameBlocks φ blocks).foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2;
        (acc.1 + r.1, r.2)) (e, g.filterMap (CellItem.embed φ fW fCI fIn fOut)) =
      Prod.map id (List.filterMap (CellItem.embed φ fW fCI fIn fOut))
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (e, g)) := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    simp only [renameBlocks, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, Prod.map_snd, insertAfter_embed hφ d]
    · rfl
    · intro y hy o b' e'
      refine forall_foldr_insertAfter d blocks e
        (P := fun y => ∀ o b, y = .openOut o b → (fOut o).isSome) (fun y f h o b e => ?_) hg y hy
        o b' e'
      cases y <;> simp_all [CellItem.modifyWord]

omit hφ in
/-- The relabelling of corners with renamed slots. -/
theorem cornerLabels_rename (cur : Option L) (blocks : List (ℕ × List (ℕ × Option L))) :
    cornerLabels cur (renameBlocks φ blocks) = (cornerLabels cur blocks).map (Prod.map φ id) := by
  induction blocks generalizing cur with
  | nil => rfl
  | cons b blocks ih =>
    obtain ⟨x, B⟩ := b
    simp only [renameBlocks, List.map_cons, cornerLabels, List.getLast?_map, Option.map_map] at ih ⊢
    rw [ih]
    rfl

/-- An expanded slot after renaming. -/
theorem expandSlot_rename (s : ℕ) (first : ℕ × Option L)
    (blocks : List (ℕ × List (ℕ × Option L))) (z : ℕ × Option L) :
    expandSlot (φ s) (Prod.map φ id first) (renameBlocks φ blocks) (Prod.map φ id z) =
      (expandSlot s first blocks z).map (Prod.map φ id) := by
  have hb : ∀ a b : ℕ, (φ a == φ b) = (a == b) := fun a b => by simp [hφ.eq_iff]
  have hblock : blockAt (renameBlocks φ blocks) (φ z.1) =
      (blockAt blocks z.1).map (Prod.map φ id) := by
    rw [blockAt, renameBlocks, show (fun b : ℕ × List (ℕ × Option L) =>
      (φ b.1, b.2.map (Prod.map φ id))) = Prod.map φ (List.map (Prod.map φ id)) from rfl,
      CellList.lookup_map_of_beq hb]
    cases h : blocks.lookup z.1 <;> simp [blockAt, h]
  simp only [expandSlot, List.map_cons, Prod.map_fst, hblock]
  refine congrArg₂ List.cons ?_ rfl
  simp only [cornerRelabel, Prod.map_fst, Prod.map_snd, cornerLabels_rename,
    CellList.lookup_map_of_beq hb id, Option.map_id, id]
  cases (cornerLabels first.2 blocks).lookup z.1 with
  | none => rfl
  | some l => by_cases hz : z.1 = s <;> simp [hz, hφ.eq_iff]

/-- An expanded word after renaming. -/
theorem flatMap_expandSlot_rename (s : ℕ) (first : ℕ × Option L)
    (blocks : List (ℕ × List (ℕ × Option L))) (w : List (ℕ × Option L)) :
    (w.map (Prod.map φ id)).flatMap
        (expandSlot (φ s) (Prod.map φ id first) (renameBlocks φ blocks)) =
      (w.flatMap (expandSlot s first blocks)).map (Prod.map φ id) := by
  simp [List.flatMap_map, List.map_flatMap, expandSlot_rename hφ]

omit hφ in
/-- Items in front multiply into the exponent, items behind stay out. -/
theorem foldr_insertAfter_between (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L)))
    {A g C : List (CellItem L W CI OI OO)}
    (hA : ∀ b ∈ blocks, ∀ y ∈ A, b.1 ∉ y.word.map Prod.fst)
    (h : ∀ b ∈ blocks, b.2 = [] ∨ ∃ y ∈ g, b.1 ∈ y.word.map Prod.fst) :
    blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (0, A ++ g ++ C) =
      (((blocks.flatMap Prod.snd).length : ℤ) * itemsDegree d A +
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).1,
        A ++ (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).2 ++ C) := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    have ih := ih (fun c hc => hA c (List.mem_cons_of_mem _ hc))
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.foldr_cons, ih]
    rcases h b List.mem_cons_self with hb | hb
    · simp [hb, insertAfter_nil]
    · have hm := (foldr_insertAfter_append d blocks 0 (g := g) (g' := C)
        fun c hc => h c (List.mem_cons_of_mem _ hc)).2 b.1 hb
      rw [List.append_assoc, insertAfter_append_right d _ (hA b List.mem_cons_self),
        insertAfter_append_left d _ hm, List.flatMap_cons, List.length_append]
      refine Prod.ext ?_ (List.append_assoc _ _ _).symm
      push_cast
      ring

end ChainFactorization
