import Canon.Lemmas.ChainFactorization.Cellular.GlueRightMap
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex

/-!
# Cells along a map of branes

A map `f` of sets of branes changes the branes written on boundary objects and on cells.  It keeps
surfaces, degrees and relations, and commutes with degeneration and with gluing, as these copy
branes and never compare them.

## Main statements

* `ChainFactorization.respectsRelations_mapBranes`: the chain of a relabelled cell respects the
  relations.
* `ChainFactorization.CellList.boundaryTerms_mapBranes`,
  `ChainFactorization.CellList.glueTerms_mapBranes`: degeneration and gluing commute with it.
-/

universe w u

namespace ChainFactorization

variable {L L' : Type u} (f : L → L') {W CI OI OO W' CI' OI' OO' : Type}

/-- A boundary object with `f` applied to its branes. -/
abbrev mapBoundary (α : OpenClosedBoundary L) : OpenClosedBoundary L' :=
  ⟨α.numClosed, α.numOpen, f ∘ α.src, f ∘ α.tgt⟩

/-- A word with `f` applied to its branes. -/
abbrev mapWord (w : List (ℕ × Option L)) : List (ℕ × Option L') :=
  w.map (Prod.map id (Option.map f))

namespace CellItem

/-- An item with `f` applied to its branes. -/
def mapBranes : CellItem L W CI OI OO → CellItem L' W CI OI OO
  | freeDisc l => freeDisc (f l)
  | disc w => disc (mapWord f w)
  | annulus c w => annulus c (mapWord f w)
  | edge a b => edge a b
  | closedIn c a => closedIn c a
  | openIn o a => openIn o a
  | openOut o a => openOut o a

@[simp] theorem mapBranes_freeDisc (a : L) :
    (freeDisc a : CellItem L W CI OI OO).mapBranes f = freeDisc (f a) := rfl

@[simp] theorem mapBranes_disc (w : List (ℕ × Option L)) :
    (disc w : CellItem L W CI OI OO).mapBranes f = disc (mapWord f w) := rfl

@[simp] theorem mapBranes_annulus (c : W) (w : List (ℕ × Option L)) :
    (annulus c w : CellItem L W CI OI OO).mapBranes f = annulus c (mapWord f w) := rfl

@[simp] theorem mapBranes_edge (a b : ℕ) :
    (edge a b : CellItem L W CI OI OO).mapBranes f = edge a b := rfl

variable (x : CellItem L W CI OI OO)

@[simp] theorem word_mapBranes : (x.mapBranes f).word = mapWord f x.word := by
  cases x <;> simp [mapBranes, word]

@[simp] theorem ends_mapBranes : (x.mapBranes f).ends = x.ends := by cases x <;> rfl

@[simp] theorem flip_mapBranes : (x.mapBranes f).flip = x.flip := by cases x <;> rfl

@[simp] theorem annulusIndex_mapBranes : (x.mapBranes f).annulusIndex = x.annulusIndex := by
  cases x <;> rfl

@[simp] theorem closedInIndex_mapBranes : (x.mapBranes f).closedInIndex = x.closedInIndex := by
  cases x <;> rfl

@[simp] theorem openInIndex_mapBranes : (x.mapBranes f).openInIndex = x.openInIndex := by
  cases x <;> rfl

@[simp] theorem openOutIndex_mapBranes : (x.mapBranes f).openOutIndex = x.openOutIndex := by
  cases x <;> rfl

@[simp] theorem isStable_mapBranes : (x.mapBranes f).isStable = x.isStable := by
  cases x <;> simp [mapBranes, isStable]

@[simp] theorem degree_mapBranes (d : ℤ) : (x.mapBranes f).degree d = x.degree d := by
  cases x <;> simp [mapBranes, degree, cellDim, detCount]

theorem mapBranes_mapSlots (g : ℕ → ℕ) :
    (x.mapSlots g).mapBranes f = (x.mapBranes f).mapSlots g := by
  cases x <;> simp [mapBranes, mapSlots]

theorem mapBranes_mapEnds (g : ℕ → ℕ) :
    (x.mapEnds g).mapBranes f = (x.mapBranes f).mapEnds g := by
  cases x <;> simp [mapBranes, mapEnds]

theorem mapBranes_mapIndex (fW : W → W') (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO') :
    (x.mapIndex fW fCI fOI fOO).mapBranes f = (x.mapBranes f).mapIndex fW fCI fOI fOO := by
  cases x <;> rfl

theorem mapBranes_transport (g : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') :
    (x.transport g fW fCI fOI fOO).mapBranes f = (x.mapBranes f).transport g fW fCI fOI fOO := by
  cases x <;> simp [mapBranes, transport]

@[simp] theorem mapBranes_id : x.mapBranes id = x := by
  cases x <;> simp [mapBranes, mapWord]

theorem mapBranes_mapBranes {L'' : Type u} (g : L' → L'') :
    (x.mapBranes f).mapBranes g = x.mapBranes (g ∘ f) := by
  cases x <;> simp [mapBranes, Function.comp_def, Option.map_map]

@[simp] theorem nextSlot_map_mapBranes (g : List (CellItem L W CI OI OO)) :
    nextSlot (g.map (mapBranes f)) = nextSlot g := by
  simp [nextSlot, List.map_map, Function.comp_def]

@[simp] theorem oppositeEnd_map_mapBranes (g : List (CellItem L W CI OI OO)) :
    oppositeEnd (g.map (mapBranes f)) = oppositeEnd g := by
  simp [oppositeEnd, List.map_map, Function.comp_def]

theorem mapWord_lastBrane (w : List (ℕ × Option L)) :
    lastBrane (mapWord f w) = (lastBrane w).map f := by
  simp [lastBrane, List.getLast?_map]
  cases w.getLast? <;> simp

theorem cuts_map {E F : Type*} (g : E → F) (w : List E) :
    cuts (w.map g) = (cuts w).map (Prod.map (List.map g) (Prod.map (List.map g) (List.map g))) := by
  simp [cuts, List.map_flatMap, List.map_map, Function.comp_def, List.map_take, List.map_drop]

theorem splitWord_mapWord (P B R : List (ℕ × Option L)) :
    splitWord (mapWord f P) (mapWord f B) (mapWord f R) =
      Prod.map (mapWord f) (mapWord f) (splitWord P B R) := by
  simp [splitWord, mapWord_lastBrane]

theorem splitTerms_mapBranes (d : ℤ) :
    (x.mapBranes f).splitTerms d =
      (x.splitTerms d).map fun t => (t.1, t.2.map (mapBranes f)) := by
  cases x with
  | disc w =>
    simp only [mapBranes, splitTerms, cuts_map, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_
    simp only [Function.comp_apply, Prod.map_apply, splitWord_mapWord, List.length_map]
    split <;> rename_i h <;> simp_all
  | annulus c w =>
    simp only [mapBranes, splitTerms, cuts_map, List.filterMap_map, List.map_append,
      List.map_filterMap]
    refine congrArg₂ (· ++ ·) ?_ ?_ <;> refine List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_ <;>
      simp only [Function.comp_apply, Prod.map_apply, splitWord_mapWord, List.length_map,
        ← List.map_append] <;>
      split <;> rename_i h <;> simp_all [← mapWord_lastBrane, mapWord, List.map_append]
  | _ => rfl

theorem modifyWord_mapBranes {u : List (ℕ × Option L) → List (ℕ × Option L)}
    {u' : List (ℕ × Option L') → List (ℕ × Option L')}
    (h : u' (mapWord f x.word) = mapWord f (u x.word)) :
    (x.mapBranes f).modifyWord u' = (x.modifyWord u).mapBranes f := by
  cases x <;> simp [mapBranes, modifyWord] <;> simpa [word] using h

end CellItem

open CellItem (mapBranes)

theorem insertAfter_mapBranes (d : ℤ) (a : ℕ) (B : List (ℕ × Option L))
    (g : List (CellItem L W CI OI OO)) :
    insertAfter d a (mapWord f B) (g.map (mapBranes f)) =
      ((insertAfter d a B g).1, (insertAfter d a B g).2.map (mapBranes f)) := by
  induction g with
  | nil => rfl
  | cons y g ih =>
    simp only [List.map_cons, insertAfter, CellItem.word_mapBranes, List.findIdx?_map,
      Function.comp_def, Prod.map_fst, id_eq]
    cases y.word.findIdx? (fun z => decide (z.1 = a)) with
    | some i =>
      simp only [List.length_map, List.map_cons]
      exact Prod.ext rfl (congrArg (· :: _) (CellItem.modifyWord_mapBranes f y
        (by simp [List.map_take, List.map_drop])))
    | none => simp [ih]

theorem cornerLabels_mapBranes (cur : Option L) (blocks : List (ℕ × List (ℕ × Option L))) :
    cornerLabels (cur.map f) (blocks.map (Prod.map id (mapWord f))) =
      mapWord f (cornerLabels cur blocks) := by
  induction blocks generalizing cur with
  | nil => rfl
  | cons b blocks ih =>
    simp only [List.map_cons, cornerLabels, Prod.map_fst, Prod.map_snd, id_eq, mapWord]
    rw [show ((b.2.map (Prod.map id (Option.map f))).getLast?.map Prod.snd).getD (cur.map f) =
      ((b.2.getLast?.map Prod.snd).getD cur).map f by
        rw [List.getLast?_map]
        cases b.2.getLast? <;> simp, ih]
    rfl

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- A list of items with `f` applied to its branes. -/
def mapBranes (l : CellList α β) : CellList (mapBoundary f α) (mapBoundary f β) :=
  l.map (CellItem.mapBranes f)

variable (l : CellList α β)

theorem flatMap_word_mapBranes :
    (l.mapBranes f).flatMap CellItem.word = mapWord f (l.flatMap CellItem.word) := by
  simp [mapBranes, List.flatMap_map, List.map_flatMap]

theorem slots_mapBranes : (l.mapBranes f).slots = l.slots := by
  rw [slots, slots, flatMap_word_mapBranes, mapWord, List.map_map]
  rfl

theorem next_mapBranes : (l.mapBranes f).next = l.next :=
  CellItem.nextSlot_map_mapBranes f l

theorem faceStep_mapBranes : (l.mapBranes f).faceStep = l.faceStep := by
  simp only [faceStep, next_mapBranes, opposite]
  exact congrArg (· * _) (CellItem.oppositeEnd_map_mapBranes f l)

theorem labelAfter_mapBranes (a : ℕ) :
    (l.mapBranes f).labelAfter a = (l.labelAfter a).map f := by
  rw [labelAfter, labelAfter, flatMap_word_mapBranes, mapWord]
  have h := lookup_map_of_beq (f := id (α := ℕ)) (fun _ _ => rfl) (Option.map f)
    (l.flatMap CellItem.word) a
  rw [id_eq] at h
  rw [h]
  cases (l.flatMap CellItem.word).lookup a <;> simp

theorem labelBefore_mapBranes (a : ℕ) :
    (l.mapBranes f).labelBefore a = (l.labelBefore a).map f := by
  simp only [labelBefore, next_mapBranes, labelAfter_mapBranes]

theorem degree_mapBranes (d : ℤ) : (l.mapBranes f).degree d = l.degree d := by
  simp [degree, mapBranes, List.map_map, Function.comp_def]

theorem closedInSlots_mapBranes : (l.mapBranes f).closedInSlots = l.closedInSlots := by
  simp [closedInSlots, mapBranes, List.filterMap_map]

/-- A map of branes carries surfaces to surfaces. -/
theorem IsNodal.mapBranes {l : CellList α β} (hl : l.IsNodal) :
    (l.mapBranes f).IsNodal :=
  ⟨by rw [slots_mapBranes]; exact hl.nodup_slots, by
    rw [slots_mapBranes]
    simpa [CellList.mapBranes, List.flatMap_map] using hl.ends_perm, by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using hl.annulus_perm, by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using hl.closedIn_perm, by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using hl.openIn_perm, by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using hl.openOut_perm,
    fun w hw => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
    cases x <;> cases hxe
    simpa using hl.disc_ne_nil _ hx, fun c w hw => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
    cases x <;> cases hxe
    simpa using hl.annulus_ne_nil _ _ hx, fun a b hw => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
    cases x <;> cases hxe
    simp only [labelAfter_mapBranes, labelBefore_mapBranes, hl.edge_labels _ _ hx, and_self],
    fun o a hw => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
    cases x <;> cases hxe
    simp [labelAfter_mapBranes, labelBefore_mapBranes, hl.openIn_labels _ _ hx], fun o a hw => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
    cases x <;> cases hxe
    simp [labelAfter_mapBranes, labelBefore_mapBranes, hl.openOut_labels _ _ hx], fun c a hw => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
    cases x <;> cases hxe
    simp [labelAfter_mapBranes, labelBefore_mapBranes, hl.closedIn_labels _ _ hx], by
    simpa only [slots_mapBranes, labelAfter_mapBranes, closedInSlots_mapBranes, faceStep_mapBranes,
      Option.map_eq_none_iff] using hl.closed_face, by
    simpa only [closedInSlots_mapBranes, faceStep_mapBranes] using hl.closed_face_unique⟩

theorem mapBranes_reindex {α' β' : OpenClosedBoundary L} (e : BoundaryIso α α')
    (e' : BoundaryIso β β') :
    (l.reindex e e').mapBranes f =
      (l.mapBranes f).map (CellItem.transport id e'.closed e.closed e.intervals e'.intervals) := by
  simp [CellList.mapBranes, reindex, List.map_map, Function.comp_def, CellItem.mapBranes_transport]

theorem mapBranes_relabelling (eC : Fin α.numClosed ≃ Fin β.numClosed)
    (eO : Fin α.numOpen ≃ Fin β.numOpen) :
    (relabelling α β eC eO).mapBranes f =
      relabelling (mapBoundary f α) (mapBoundary f β) eC eO := by
  simp [CellList.mapBranes, relabelling, List.map_append, List.map_flatMap, CellItem.mapBranes]

/-- Degeneration commutes with a map of branes. -/
theorem boundaryTerms_mapBranes (d : ℤ) :
    (l.mapBranes f).boundaryTerms d =
      (l.boundaryTerms d).map fun t => (t.1, t.2.mapBranes f) := by
  have h : ∀ g : List (CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)), splitList d (g.map (CellItem.mapBranes f)) =
        (splitList d g).map fun t => (t.1, t.2.map (CellItem.mapBranes f)) := fun g => by
    induction g with
    | nil => rfl
    | cons x g ih =>
      simp [splitList, ih, CellItem.splitTerms_mapBranes, List.map_map, Function.comp_def]
  rw [boundaryTerms, boundaryTerms, mapBranes, List.map_map,
    show (CellItem.mapSlots (· + 2) ∘ CellItem.mapBranes f :
        CellItem L _ _ _ _ → CellItem L' _ _ _ _) =
      CellItem.mapBranes f ∘ CellItem.mapSlots (· + 2) from
        funext fun x => (CellItem.mapBranes_mapSlots f x _).symm, ← List.map_map]
  exact h _

variable (r : CellList β γ)

theorem pairList_mapBranes :
    pairList (l.mapBranes f) (r.mapBranes f) = (pairList l r).map (CellItem.mapBranes f) := by
  simp [pairList, mapBranes, List.map_map, Function.comp_def, CellItem.mapBranes_mapSlots,
    CellItem.mapBranes_mapIndex]

theorem joinOpen_mapBranes (g : List (PairItem α β γ)) :
    joinOpen (g.map (CellItem.mapBranes f) :
      List (PairItem (mapBoundary f α) (mapBoundary f β) (mapBoundary f γ))) =
        (joinOpen g).map (CellItem.mapBranes f) := by
  simp only [joinOpen, List.filterMap_map, List.map_filterMap, Function.comp_def,
    CellItem.openInIndex_mapBranes]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with _ | _ | _ | _ | _ | ⟨o | o, a⟩ | ⟨o | o, a⟩ <;>
    simp only [CellItem.mapBranes, Option.map_none, Option.map_some]
  cases (g.filterMap CellItem.openInIndex).lookup (Sum.inr o) <;> simp [CellItem.mapBranes]

theorem circleCorners_mapBranes (g : List (PairItem α β γ)) (s : ℕ) :
    circleCorners (g.map (CellItem.mapBranes f) :
      List (PairItem (mapBoundary f α) (mapBoundary f β) (mapBoundary f γ))) s =
        circleCorners g s := by
  simp [circleCorners, List.flatMap_map]

theorem foldr_insertAfter_mapBranes (d n : ℤ) (g : List (CellItem L W CI OI OO))
    (blocks : List (ℕ × List (ℕ × Option L))) :
    (blocks.map (Prod.map id (mapWord f))).foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (n, g.map (CellItem.mapBranes f)) =
      Prod.map id (List.map (CellItem.mapBranes f))
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (n, g)) := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih => simp [ih, insertAfter_mapBranes]

theorem glueClosed_mapBranes (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (t : ℤ × List (PairItem α β γ)) :
    glueClosed d (g₀.map (CellItem.mapBranes f) :
        List (PairItem (mapBoundary f α) (mapBoundary f β) (mapBoundary f γ))) c
        (t.1, t.2.map (CellItem.mapBranes f)) =
      (glueClosed d g₀ c t).map fun u => (u.1, u.2.map (CellItem.mapBranes f)) := by
  simp only [glueClosed, List.takeWhile_map, List.filterMap_map, Function.comp_def,
    CellItem.annulusIndex_mapBranes, CellItem.closedInIndex_mapBranes, List.length_map,
    ← List.map_drop]
  cases (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) with
  | none => simp
  | some s =>
    match h : t.2.drop (t.2.takeWhile fun x => x.annulusIndex != some (.inr c)).length with
    | [] => simp [h]
    | .freeDisc _ :: _ | .disc _ :: _ | .edge _ _ :: _ | .closedIn _ _ :: _ | .openIn _ _ :: _
    | .openOut _ _ :: _ | .annulus _ [] :: _ => simp [h, CellItem.mapBranes]
    | .annulus c' (first :: rest) :: post =>
      simp only [h, List.map_cons, CellItem.mapBranes_annulus, mapWord]
      rw [circleCorners_mapBranes f g₀ s]
      simp only [List.any_map, Function.comp_def, CellItem.isStable_mapBranes,
        CellItem.word_mapBranes, mapWord, Prod.map_fst, id_eq, distributions_map, List.map_map,
        List.length_map]
      refine List.map_congr_left fun pieces _ => ?_
      rw [List.zip_map_right, ← List.map_append]
      have hfold := foldr_insertAfter_mapBranes f d
        ((rest.length : ℤ) * (((t.2.takeWhile fun x => x.annulusIndex != some (.inr c)).map
          (CellItem.degree d)).sum + 1))
        ((t.2.takeWhile fun x => x.annulusIndex != some (.inr c)) ++ post)
        ((circleCorners g₀ s).zip pieces)
      simp only [CellItem.degree_mapBranes] at hfold ⊢
      simp only [hfold, Prod.map_fst, Prod.map_snd, id_eq]
      refine Prod.ext rfl ?_
      simp only [List.filter_map, List.map_map, Function.comp_def,
        CellItem.closedInIndex_mapBranes]
      refine List.map_congr_left fun y _ => CellItem.modifyWord_mapBranes f y ?_
      simp only [mapWord, List.map_map]
      refine List.map_congr_left fun z _ => ?_
      have hlab := cornerLabels_mapBranes f first.2 ((circleCorners g₀ s).zip pieces)
      simp only [mapWord] at hlab
      simp only [Function.comp_apply, Prod.map_fst, id_eq, hlab]
      have hlook := lookup_map_of_beq (f := id (α := ℕ)) (fun _ _ => rfl) (Option.map f)
        (cornerLabels first.2 ((circleCorners g₀ s).zip pieces)) z.1
      rw [id_eq] at hlook
      rw [hlook]
      cases (cornerLabels first.2 ((circleCorners g₀ s).zip pieces)).lookup z.1 <;> simp

/-- Gluing commutes with a map of branes. -/
theorem glueTerms_mapBranes (d : ℤ) :
    glueTerms d (l.mapBranes f) (r.mapBranes f) =
      (glueTerms d l r).map fun t => (t.1, t.2.mapBranes f) := by
  have hfold : ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))),
      cs.foldl (fun ts c => ts.flatMap (glueClosed d ((pairList l r).map (CellItem.mapBranes f) :
          List (PairItem (mapBoundary f α) (mapBoundary f β) (mapBoundary f γ))) c))
          (ts.map fun u => (u.1, u.2.map (CellItem.mapBranes f))) =
        (cs.foldl (fun ts c => ts.flatMap (glueClosed d (pairList l r) c)) ts).map
          fun u => (u.1, u.2.map (CellItem.mapBranes f)) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro ts
      simp only [List.foldl_cons, ← ih, List.flatMap_map, List.map_flatMap]
      exact congrArg (fun us => List.foldl _ us cs)
        (List.flatMap_congr fun t _ => glueClosed_mapBranes f d _ c t)
  rw [glueTerms, glueTerms, pairList_mapBranes, joinOpen_mapBranes f (pairList l r)]
  have := hfold (List.finRange β.numClosed) [(0, joinOpen (pairList l r))]
  simp only [List.map_cons, List.map_nil] at this
  rw [this, List.map_map, List.map_map]
  refine List.map_congr_left fun t _ => Prod.ext rfl ?_
  simp only [Function.comp_apply, mapBranes, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with _ | _ | ⟨c | c, w⟩ | _ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩ <;> rfl

end CellList

open CellItem in
/-- A relation persists along a map of branes. -/
theorem CellRelation.mapBranes {d : ℤ} {α β : OpenClosedBoundary L} {l l' : CellList α β} {c : ℤ}
    (h : CellRelation d l c l') : CellRelation d (l.mapBranes f) c (l'.mapBranes f) := by
  cases h with
  | rename l σ =>
    have := CellRelation.rename (d := d) (l.mapBranes f) σ
    simpa [CellList.mapBranes, List.map_map, Function.comp_def, mapBranes_mapSlots] using this
  | exchange pre post x y =>
    simp only [CellList.mapBranes, List.map_append, List.map_cons]
    rw [← degree_mapBranes f x d, ← degree_mapBranes f y d]
    exact CellRelation.exchange _ _ _ _
  | rotate pre post q t =>
    have := CellRelation.rotate (d := d) (α := mapBoundary f α) (β := mapBoundary f β)
      (pre.map (CellItem.mapBranes f)) (post.map (CellItem.mapBranes f))
      (Prod.map id (Option.map f) q) (t.map (Prod.map id (Option.map f)))
    simpa [CellList.mapBranes, CellItem.mapBranes, rotationSign] using this
  | reverse pre post a b =>
    simp only [CellList.mapBranes, List.map_append, List.map_cons]
    exact CellRelation.reverse _ _ _ _
  | absorbBivalent pre post a b y la lb hne =>
    have := CellRelation.absorbBivalent (d := d) (α := mapBoundary f α) (β := mapBoundary f β)
      (pre.map (CellItem.mapBranes f)) (post.map (CellItem.mapBranes f)) a b y (la.map f)
      (lb.map f) hne
    simpa [CellList.mapBranes, List.map_map, Function.comp_def,
      mapBranes_mapEnds] using this
  | absorbUnit pre post a b la lb q r hla hlast =>
    simp only [CellList.mapBranes, List.map_append, List.map_cons]
    exact CellRelation.absorbUnit _ _ _ _ _ _ _ _ (congrArg (Option.map f) hla)
      (congrArg (Option.map f) hlast)
  | absorbUnitPair pre post a b x lb hlb =>
    simp only [CellList.mapBranes, List.map_append, List.map_cons]
    exact CellRelation.absorbUnitPair _ _ _ _ _ _ (congrArg (Option.map f) hlb)
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    simp only [CellList.mapBranes, List.map_append, List.map_cons]
    exact CellRelation.unitAtDisc _ _ _ _ _ _ _ (by simpa using hw) (congrArg (Option.map f) hla)
      (by simpa [List.getLast?_map, Option.map_map, Function.comp_def] using
        congrArg (Option.map (Option.map f)) hlast)
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    simp only [CellList.mapBranes, List.map_append, List.map_cons, CellItem.mapBranes, mapWord]
    exact CellRelation.unitAtAnnulus _ _ _ _ _ _ _ _ _ (by simpa using hv)
      (congrArg (Option.map f) hla)
      (by simpa [List.getLast?_map, Option.map_map, Function.comp_def] using
        congrArg (Option.map (Option.map f)) hlast)

/-- The chain of a relabelled cell respects the relations. -/
theorem respectsRelations_mapBranes {K : Type w} [CommRing K] {d : ℤ}
    {α β : OpenClosedBoundary L} :
    RespectsRelations K d fun l : CellList α β => chainClass K d (l.mapBranes f) := by
  intro l c l' hl h
  refine ⟨fun _ hd => chainClass_eq_smul (hl.mapBranes f) ?_ (h.mapBranes f), fun h' => ?_⟩
  · rw [CellList.degree_mapBranes, CellList.degree_mapBranes, hd]
  · obtain rfl : c = 0 := by_contra fun hc => h' ⟨h.isNodal hl hc, h.degree_eq hc⟩
    by_cases hd : (l'.mapBranes f).degree d = (l.mapBranes f).degree d
    · simp only
      rw [chainClass_eq_smul (hl.mapBranes f) hd (h.mapBranes f), Int.cast_zero]
      exact zero_smul K (A := SurfaceChains K d _ _) _
    · exact chainClass_eq_zero_of_relation (hl.mapBranes f) (fun e => hd e.2) (h.mapBranes f)

end ChainFactorization
