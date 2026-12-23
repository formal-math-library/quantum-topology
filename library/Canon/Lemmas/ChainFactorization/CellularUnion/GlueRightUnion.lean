import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor
import Canon.Lemmas.ChainFactorization.Cellular.JoinOpen
import Canon.Lemmas.ChainFactorization.CellularUnion.GlueTransport
import Canon.Lemmas.ChainFactorization.CellularUnion.IsSurface

/-!
# Gluing on the side of the second cell, for a union

In a pair with a disjoint union as second cell, gluing a closed boundary of one part acts on that
part alone, the other part standing by.  So the terms on the side of the second cell are the pairs
of terms of the two parts.

## Main statements

* `ChainFactorization.CellList.glueRight_union`: the terms for a disjoint union.
* `ChainFactorization.CellList.degree_of_mem_glueRight`: the degree of such a term.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u}

namespace CellList

/-- The slots of the first part of a union, inside a pair. -/
def quadLeft (a : ℕ) : ℕ := 4 * (a / 2) + a % 2

/-- The slots of the second part of a union, inside a pair. -/
def quadRight (a : ℕ) : ℕ := 4 * (a / 2) + 2 + a % 2

theorem quadLeft_injective : Function.Injective quadLeft := fun a b h => by
  simp only [quadLeft] at h
  omega

theorem quadRight_injective : Function.Injective quadRight := fun a b h => by
  simp only [quadRight] at h
  omega

theorem quadLeft_ne_quadRight (a b : ℕ) : quadLeft a ≠ quadRight b := by
  simp only [quadLeft, quadRight]
  omega

variable {α β γ α' β' γ' : OpenClosedBoundary L}

/-- An item of a pair inside the pair of two unions, on the first part. -/
abbrev pairUnionLeft (α β γ α' β' γ' : OpenClosedBoundary L) :
    PairItem α β γ → PairItem (α.union α') (β.union β') (γ.union γ') :=
  CellItem.transport quadLeft (Sum.map (Fin.castAdd γ'.numClosed) (Fin.castAdd β'.numClosed))
    (Sum.map (Fin.castAdd α'.numClosed) (Fin.castAdd β'.numClosed))
    (Sum.map (Fin.castAdd α'.numOpen) (Fin.castAdd β'.numOpen))
    (Sum.map (Fin.castAdd γ'.numOpen) (Fin.castAdd β'.numOpen))

/-- An item of a pair inside the pair of two unions, on the second part. -/
abbrev pairUnionRight (α β γ α' β' γ' : OpenClosedBoundary L) :
    PairItem α' β' γ' → PairItem (α.union α') (β.union β') (γ.union γ') :=
  CellItem.transport quadRight (Sum.map (Fin.natAdd γ.numClosed) (Fin.natAdd β.numClosed))
    (Sum.map (Fin.natAdd α.numClosed) (Fin.natAdd β.numClosed))
    (Sum.map (Fin.natAdd α.numOpen) (Fin.natAdd β.numOpen))
    (Sum.map (Fin.natAdd γ.numOpen) (Fin.natAdd β.numOpen))

/-- Lookup of a renamed key, the renaming being injective. -/
theorem lookup_sum_map {A B C D V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] {f : A ⊕ B → C ⊕ D} (hf : Function.Injective f) (g : ℕ → V)
    (l : List ((A ⊕ B) × ℕ)) (a : A ⊕ B) :
    (l.map (Prod.map f g)).lookup (f a) = (l.lookup a).map g := by
  have := lawfulBEq_sum (A := A) (B := B)
  have := lawfulBEq_sum (A := C) (B := D)
  exact lookup_map_of_beq (fun a b => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact hf.eq_iff) g l a

/-- A renamed key outside the image is not found. -/
theorem lookup_sum_map_eq_none {A B C D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] {f : A ⊕ B → C ⊕ D} (g : ℕ → ℕ) {c : C ⊕ D} (h : ∀ a, f a ≠ c)
    (l : List ((A ⊕ B) × ℕ)) : (l.map (Prod.map f g)).lookup c = none := by
  have := lawfulBEq_sum (A := C) (B := D)
  rw [List.lookup_eq_none_iff]
  intro q hq
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
  simpa using fun e => h p.1 e.symm

/-- The second cell of a pair of unions is made of those of the two pairs. -/
theorem pairList_nil_union (r : CellList β γ) (r' : CellList β' γ') :
    pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r') =
      (pairList ([] : CellList α β) r).map (pairUnionLeft α β γ α' β' γ') ++
        (pairList ([] : CellList α' β') r').map (pairUnionRight α β γ α' β' γ') := by
  simp only [pairList, List.map_nil, List.append_nil, disjointUnion_eq, List.map_append,
    List.map_map]
  have hL : ∀ a, 2 * (2 * a) + 1 = quadLeft (2 * a + 1) := fun a => by
    simp only [quadLeft]; omega
  have hR : ∀ a, 2 * (2 * a + 1) + 1 = quadRight (2 * a + 1) := fun a => by
    simp only [quadRight]; omega
  congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;>
    cases x <;> simp [leftItem, rightItem, transport, mapSlots, mapIndex, Prod.map, hL, hR] <;> rfl

/-- Joining the open boundaries of the second cell of a pair of unions. -/
theorem joinOpen_pairList_nil_union (r : CellList β γ) (r' : CellList β' γ') :
    joinOpen (pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r')) =
      (joinOpen (pairList ([] : CellList α β) r)).map (pairUnionLeft α β γ α' β' γ') ++
        (joinOpen (pairList ([] : CellList α' β') r')).map (pairUnionRight α β γ α' β' γ') := by
  have key : ∀ {α β γ : OpenClosedBoundary L} (r : CellList β γ),
      joinOpen (pairList ([] : CellList α β) r) =
        (pairList ([] : CellList α β) r).filter fun x =>
          match x with
          | .openIn (.inr _) _ => false
          | _ => true := fun {α β γ} r => by
    unfold joinOpen
    generalize (pairList ([] : CellList α β) r).filterMap CellItem.openInIndex = ins
    simp only [pairList, List.map_nil, List.append_nil]
    induction r with
    | nil => rfl
    | cons x r ih => cases x <;> simp [mapSlots, mapIndex] <;> simpa [mapSlots, mapIndex] using ih
  rw [key, key, key, pairList_nil_union, List.filter_append, List.filter_map, List.filter_map]
  refine congrArg₂ (fun a b => List.map _ a ++ List.map _ b) ?_ ?_ <;>
    refine List.filter_congr fun x _ => ?_ <;>
    rcases x with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o, a⟩ <;> rfl

/-- The glued closed boundaries of the first part. -/
theorem lookup_closedIn_union_left (r : CellList β γ) (r' : CellList β' γ')
    (c : Fin β.numClosed) :
    ((pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r')).filterMap
        CellItem.closedInIndex).lookup (.inr (Fin.castAdd β'.numClosed c)) =
      (((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup
        (.inr c)).map quadLeft := by
  rw [pairList_nil_union, List.filterMap_append, List.lookup_append,
    filterMap_index _ _ _ _ (closedInIndex_transport _ _ _ _ _),
    filterMap_index _ _ _ _ (closedInIndex_transport _ _ _ _ _)]
  erw [lookup_sum_map_eq_none (f := Sum.map (Fin.natAdd α.numClosed) (Fin.natAdd β.numClosed))
    quadRight (fun a h => by
      rcases a with a | a
      · exact nomatch h
      · have := congrArg Fin.val (Sum.inr.inj h)
        simp at this
        omega), Option.or_none]
  exact lookup_sum_map ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)) quadLeft _
    (.inr c)

/-- The glued closed boundaries of the second part. -/
theorem lookup_closedIn_union_right (r : CellList β γ) (r' : CellList β' γ')
    (c : Fin β'.numClosed) :
    ((pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r')).filterMap
        CellItem.closedInIndex).lookup (.inr (Fin.natAdd β.numClosed c)) =
      (((pairList ([] : CellList α' β') r').filterMap CellItem.closedInIndex).lookup
        (.inr c)).map quadRight := by
  rw [pairList_nil_union, List.filterMap_append, List.lookup_append,
    filterMap_index _ _ _ _ (closedInIndex_transport _ _ _ _ _),
    filterMap_index _ _ _ _ (closedInIndex_transport _ _ _ _ _)]
  erw [lookup_sum_map_eq_none (f := Sum.map (Fin.castAdd α'.numClosed) (Fin.castAdd β'.numClosed))
    quadLeft (fun a h => by
      rcases a with a | a
      · exact nomatch h
      · have := congrArg Fin.val (Sum.inr.inj h)
        simp at this
        omega), Option.none_or]
  exact lookup_sum_map ((Fin.natAdd_injective _ _).sumMap (Fin.natAdd_injective _ _)) quadRight _
    (.inr c)

/-- The room at the slots of the first part. -/
theorem room_union_left (r : CellList β γ) (r' : CellList β' γ') (x : ℕ) :
    ((pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r')).any fun y =>
        y.isStable && y.word.any fun z => z.1 = quadLeft x) =
      (pairList ([] : CellList α β) r).any fun y => y.isStable && y.word.any fun z => z.1 = x := by
  simp [pairList_nil_union, List.any_append, List.any_map, Function.comp_def, word_transport,
    isStable_transport, quadLeft_injective.eq_iff, Ne.symm (quadLeft_ne_quadRight x _)]

/-- The room at the slots of the second part. -/
theorem room_union_right (r : CellList β γ) (r' : CellList β' γ') (x : ℕ) :
    ((pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r')).any fun y =>
        y.isStable && y.word.any fun z => z.1 = quadRight x) =
      (pairList ([] : CellList α' β') r').any fun y =>
        y.isStable && y.word.any fun z => z.1 = x := by
  simp [pairList_nil_union, List.any_append, List.any_map, Function.comp_def, word_transport,
    isStable_transport, quadRight_injective.eq_iff, quadLeft_ne_quadRight _ x]

/-- Corners are carried along maps that intertwine the steps around faces. -/
theorem circleCorners_intertwines {α₁ β₁ γ₁ : OpenClosedBoundary L} {r : CellList β γ}
    {R : CellList β₁ γ₁} (hr : r.IsNodal) {g F : ℕ → ℕ} (hg : Function.Injective g)
    (hF : ∀ a, F (2 * a + 1) = 2 * g a + 1) (h : PermIntertwines g r.faceStep R.faceStep)
    (hlen : r.slots.length ≤ R.slots.length) {a : ℕ} (ha : a ∈ r.slots) :
    circleCorners (pairList ([] : CellList α₁ β₁) R) (F (2 * a + 1)) =
      (circleCorners (pairList ([] : CellList α β) r) (2 * a + 1)).map F := by
  obtain ⟨k, hk, hret⟩ := hr.exists_iterate_faceStep ha
  have hstep : ∀ j b, (⇑R.faceStep)^[j] (g b) = g ((⇑r.faceStep)^[j] b) := fun j => by
    induction j with
    | zero => exact fun b => rfl
    | succ j ih =>
      intro b
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, ih]
  have hlen' : ∀ {β γ : OpenClosedBoundary L} {α : OpenClosedBoundary L} (r : CellList β γ),
      ((pairList ([] : CellList α β) r).flatMap CellItem.word).length = r.slots.length :=
    fun {β γ α} r => by
      have e : ∀ x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen)
          (Fin γ.numOpen),
          ((x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl :
            PairItem α β γ).word.length = x.word.length := fun x => by
        cases x <;> simp [mapSlots, mapIndex, word]
      simp [pairList, slots, List.length_flatMap, List.map_map, Function.comp_def, e]
  unfold circleCorners
  simp only [hlen', hF, iterate_step_pairList, hstep, List.map_cons]
  refine congrArg _ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlen
  rw [hm, List.range_add, List.map_append, List.takeWhile_append, if_neg fun e => ?_]
  · have e₁ : ((List.range r.slots.length).map fun j => 2 * g ((⇑r.faceStep)^[j + 1] a) + 1) =
        ((List.range r.slots.length).map fun j => 2 * (⇑r.faceStep)^[j + 1] a + 1).map F := by
      rw [List.map_map]
      exact List.map_congr_left fun j _ => (hF _).symm
    have e₂ : ∀ (p : ℕ → Bool) (l : List ℕ), (l.map F).takeWhile p =
        (l.takeWhile (p ∘ F)).map F := fun p l => List.takeWhile_map ..
    rw [e₁, e₂, List.takeWhile_map, List.takeWhile_map]
    refine congrArg (fun q => List.map F (List.map _ (List.takeWhile q _))) (funext fun j => ?_)
    rw [Bool.eq_iff_iff]
    simp [hF, hg.eq_iff]
  · have := List.mem_takeWhile_imp (p := fun x => x != 2 * g a + 1)
      (l := (List.range r.slots.length).map fun j => 2 * g ((⇑r.faceStep)^[j + 1] a) + 1)
      (x := 2 * g ((⇑r.faceStep)^[k + 1] a) + 1) (by
        rw [(List.takeWhile_prefix _).eq_of_length e]
        exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    simp [hret] at this

/-- The corners along a circle of the first part. -/
theorem circleCorners_union_left {r : CellList β γ} (hr : r.IsNodal) (r' : CellList β' γ')
    (c : Fin β.numClosed) (s : ℕ)
    (hs : ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (.inr c) =
      some s) :
    circleCorners (pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r'))
        (quadLeft s) =
      (circleCorners (pairList ([] : CellList α β) r) s).map quadLeft := by
  obtain ⟨a, rfl, ha⟩ := exists_of_lookup_closedInIndex _ r hs
  exact circleCorners_intertwines hr two_mul_injective
    (fun a => by simp only [quadLeft]; omega) (faceStep_left r r')
    (by simp [slots_disjointUnion]) (hr.closedIn_mem_slots ha)

/-- The corners along a circle of the second part. -/
theorem circleCorners_union_right (r : CellList β γ) {r' : CellList β' γ'} (hr : r'.IsNodal)
    (c : Fin β'.numClosed) (s : ℕ)
    (hs : ((pairList ([] : CellList α' β') r').filterMap CellItem.closedInIndex).lookup
      (.inr c) = some s) :
    circleCorners (pairList ([] : CellList (α.union α') (β.union β')) (r.disjointUnion r'))
        (quadRight s) =
      (circleCorners (pairList ([] : CellList α' β') r') s).map quadRight := by
  obtain ⟨a, rfl, ha⟩ := exists_of_lookup_closedInIndex _ r' hs
  exact circleCorners_intertwines hr two_mul_add_one_injective
    (fun a => by simp only [quadRight]; omega) (faceStep_right r r')
    (by simp [slots_disjointUnion]) (hr.closedIn_mem_slots ha)

/-- An item of the second part has no glued closed boundary of the first. -/
theorem closedIn_pairUnionRight_ne (x : PairItem α' β' γ') (c : Fin β.numClosed) :
    (pairUnionRight α β γ α' β' γ' x).closedInIndex.map Prod.fst ≠
      some (.inr (Fin.castAdd β'.numClosed c)) := fun h => by
  cases x with
  | closedIn c' a =>
    rcases c' with c' | c'
    · exact nomatch Option.some.inj h
    · have := congrArg Fin.val (Sum.inr.inj (Option.some.inj h))
      simp at this
      omega
  | _ => exact nomatch h

/-- An item of the first part has no glued closed boundary of the second. -/
theorem closedIn_pairUnionLeft_ne (x : PairItem α β γ) (c : Fin β'.numClosed) :
    (pairUnionLeft α β γ α' β' γ' x).closedInIndex.map Prod.fst ≠
      some (.inr (Fin.natAdd β.numClosed c)) := fun h => by
  cases x with
  | closedIn c' a =>
    rcases c' with c' | c'
    · exact nomatch Option.some.inj h
    · have := congrArg Fin.val (Sum.inr.inj (Option.some.inj h))
      simp at this
      omega
  | _ => exact nomatch h

/-- The number of markers that the annuli `cs` bring. -/
def markerCount (V : Fin β.numClosed → List (ℕ × Option L)) (cs : List (Fin β.numClosed)) : ℤ :=
  (cs.map fun c => (((V c).length - 1 : ℕ) : ℤ)).sum

/-- Steps on one part, the items of the other standing by. -/
theorem foldl_rightStep_transport (d : ℤ) {f : ℕ → ℕ} (hf : Function.Injective f)
    (fW : Fin γ.numClosed ⊕ Fin β.numClosed → Fin γ'.numClosed ⊕ Fin β'.numClosed)
    (fCI : Fin α.numClosed ⊕ Fin β.numClosed → Fin α'.numClosed ⊕ Fin β'.numClosed)
    (fOI : Fin α.numOpen ⊕ Fin β.numOpen → Fin α'.numOpen ⊕ Fin β'.numOpen)
    (fOO : Fin γ.numOpen ⊕ Fin β.numOpen → Fin γ'.numOpen ⊕ Fin β'.numOpen)
    (hCI : Function.Injective fCI) (ι : Fin β.numClosed → Fin β'.numClosed)
    (hι : ∀ c, fCI (.inr c) = .inr (ι c)) {r : CellList β γ} (hr : r.IsNodal)
    {r' : CellList β' γ'}
    (hlookup : ∀ c, ((pairList ([] : CellList α' β') r').filterMap CellItem.closedInIndex).lookup
        (.inr (ι c)) =
      (((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (.inr c)).map f)
    (hcorners : ∀ c s, ((pairList ([] : CellList α β) r).filterMap
        CellItem.closedInIndex).lookup (.inr c) = some s →
      circleCorners (pairList ([] : CellList α' β') r') (f s) =
        (circleCorners (pairList ([] : CellList α β) r) s).map f)
    (hroom : ∀ x, ((pairList ([] : CellList α' β') r').any fun y =>
        y.isStable && y.word.any fun z => z.1 = f x) =
      (pairList ([] : CellList α β) r).any fun y => y.isStable && y.word.any fun z => z.1 = x)
    {V : Fin β.numClosed → List (ℕ × Option L)} (hV : ∀ c, ∀ z ∈ V c, Even z.1)
    {V' : Fin β'.numClosed → List (ℕ × Option L)}
    (hV' : ∀ c, V' (ι c) = (V c).map (Prod.map f id)) {X Y : List (PairItem α' β' γ')}
    (hXY : ∀ y ∈ X ++ Y, (∀ c, y.closedInIndex.map Prod.fst ≠ some (.inr (ι c))) ∧
      ∀ a, f a ∉ y.word.map Prod.fst) :
    ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))) (e : ℤ), cs.Nodup →
      (∀ t ∈ ts, IsRightState r cs t.2) →
      (cs.map ι).foldl (fun ts c => ts.flatMap (rightStep d r' V' c))
          (ts.map fun t => (t.1 + e, X ++ (t.2.map (transport f fW fCI fOI fOO) ++ Y))) =
        (cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts).map fun t =>
          (t.1 + (e + markerCount V cs * (2 * itemsDegree d X + itemsDegree d Y)),
            X ++ (t.2.map (transport f fW fCI fOI fOO) ++ Y)) := by
  intro cs
  induction cs with
  | nil => simp [markerCount]
  | cons c cs ih =>
    intro ts e hn hts
    rw [List.nodup_cons] at hn
    have hstep : ∀ t ∈ ts, rightStep d r' V' (ι c)
        (t.1 + e, X ++ (t.2.map (transport f fW fCI fOI fOO) ++ Y)) =
        (rightStep d r V c t).map fun u =>
          (u.1 + (e + (((V c).length - 1 : ℕ) : ℤ) * (2 * itemsDegree d X + itemsDegree d Y)),
            X ++ (u.2.map (transport f fW fCI fOI fOO) ++ Y)) := fun t ht => by
      have hhost : HostsCorners (pairList ([] : CellList α β) r) t.2 c := fun s hs x hx hroom =>
        ((hts t ht).stable c List.mem_cons_self s hs x hx hroom).1
      rw [rightStep, rightStep, hV' c, insertAnnulus_transport d hf fW fCI fOI fOO hCI (hι c)
        (hlookup c) (hcorners c) hroom (V c) hhost fun y hy => ⟨(hXY y hy).1 c, (hXY y hy).2⟩,
        List.map_map, List.map_map, List.length_map]
      refine List.map_congr_left fun u _ => Prod.ext ?_ rfl
      simp only [Function.comp_apply, itemsDegree, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, degree_transport]
      ring
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, List.flatMap_map,
      List.flatMap_congr hstep, ← List.map_flatMap,
      ih _ _ hn.2 (IsRightState.of_mem_flatMap hr hV hn.1 hts)]
    refine List.map_congr_left fun t _ => Prod.ext ?_ rfl
    simp only [markerCount, List.map_cons, List.sum_cons]
    ring

/-- A fold of branching steps branches from each of its starts. -/
theorem foldl_flatMap_eq {A C : Type*} (step : C → A → List A) :
    ∀ (cs : List C) (ts : List A), cs.foldl (fun ts c => ts.flatMap (step c)) ts =
      ts.flatMap fun t => cs.foldl (fun ts c => ts.flatMap (step c)) [t]
  | [], ts => by simp
  | c :: cs, ts => by
    simp only [List.foldl_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [foldl_flatMap_eq step cs (ts.flatMap (step c)), List.flatMap_assoc]
    exact List.flatMap_congr fun t _ => (foldl_flatMap_eq step cs (step c t)).symm

/-- The indices of a union, those of the first part first. -/
theorem finRange_add (n m : ℕ) : List.finRange (n + m) =
    (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  simp only [List.finRange, List.ofFn_add, List.map_ofFn, Function.comp_def]
  congr 1

/-- **The side of the second cell for a union**: the pairs of terms of the two parts. -/
theorem glueRight_union (d : ℤ) {r : CellList β γ} (hr : r.IsNodal) {r' : CellList β' γ'}
    (hr' : r'.IsNodal) {V : Fin β.numClosed → List (ℕ × Option L)}
    (hV : ∀ c, ∀ z ∈ V c, Even z.1) {V' : Fin β'.numClosed → List (ℕ × Option L)}
    (hV' : ∀ c, ∀ z ∈ V' c, Even z.1)
    {W : Fin (β.union β').numClosed → List (ℕ × Option L)}
    (hWl : ∀ c, W (Fin.castAdd β'.numClosed c) = (V c).map (Prod.map quadLeft id))
    (hWr : ∀ c, W (Fin.natAdd β.numClosed c) = (V' c).map (Prod.map quadRight id)) :
    glueRight (α := α.union α') d (r.disjointUnion r') W
        (List.finRange (β.union β').numClosed) =
      (glueRight (α := α) d r V (List.finRange β.numClosed)).flatMap fun t =>
        (glueRight (α := α') d r' V' (List.finRange β'.numClosed)).map fun t' =>
          (t.1 + t'.1 + markerCount V (List.finRange β.numClosed) * r'.degree d +
              markerCount V' (List.finRange β'.numClosed) * (2 * itemsDegree d t.2),
            t.2.map (pairUnionLeft α β γ α' β' γ') ++
              t'.2.map (pairUnionRight α β γ α' β' γ')) := by
  have hcast : Function.Injective
      (Sum.map (Fin.castAdd α'.numClosed : Fin α.numClosed → _)
        (Fin.castAdd β'.numClosed : Fin β.numClosed → _)) :=
    (Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)
  have hnat : Function.Injective
      (Sum.map (Fin.natAdd α.numClosed : Fin α'.numClosed → _)
        (Fin.natAdd β.numClosed : Fin β'.numClosed → _)) :=
    (Fin.natAdd_injective _ _).sumMap (Fin.natAdd_injective _ _)
  have hdeg : itemsDegree d ((joinOpen (pairList ([] : CellList α' β') r')).map
      (pairUnionRight α β γ α' β' γ')) = r'.degree d := by
    rw [show r'.degree d = itemsDegree d (joinOpen (pairList ([] : CellList α' β') r')) by
      rw [degree_joinOpen, degree_pairList]; simp [degree]]
    simp [itemsDegree, Function.comp_def, degree_transport]
  rw [glueRight, joinOpen_pairList_nil_union, show List.finRange (β.union β').numClosed =
    _ from finRange_add β.numClosed β'.numClosed]
  erw [List.foldl_append]
  have h₁ := foldl_rightStep_transport d quadLeft_injective
    (Sum.map (Fin.castAdd γ'.numClosed) (Fin.castAdd β'.numClosed)) _
    (Sum.map (Fin.castAdd α'.numOpen) (Fin.castAdd β'.numOpen))
    (Sum.map (Fin.castAdd γ'.numOpen) (Fin.castAdd β'.numOpen)) hcast
    (Fin.castAdd β'.numClosed) (fun c => rfl) hr (r' := r.disjointUnion r')
    (lookup_closedIn_union_left r r') (circleCorners_union_left hr r') (room_union_left r r')
    hV hWl (X := [])
    (Y := (joinOpen (pairList ([] : CellList α' β') r')).map (pairUnionRight α β γ α' β' γ'))
    (fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      refine ⟨fun c => closedIn_pairUnionRight_ne x c, fun a h => ?_⟩
      rw [word_transport, List.map_map] at h
      obtain ⟨z, -, hz⟩ := List.mem_map.1 h
      exact quadLeft_ne_quadRight a z.1 hz.symm)
    (List.finRange β.numClosed) [(0, joinOpen (pairList ([] : CellList α β) r))] 0
    (List.nodup_finRange _) (fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      exact isRightState_joinOpen hr _)
  simp only [List.map_cons, List.map_nil, List.nil_append, add_zero] at h₁
  erw [h₁]
  refine (foldl_flatMap_eq _ _ _).trans ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun t _ => ?_
  have h₂ := foldl_rightStep_transport d quadRight_injective
    (Sum.map (Fin.natAdd γ.numClosed) (Fin.natAdd β.numClosed)) _
    (Sum.map (Fin.natAdd α.numOpen) (Fin.natAdd β.numOpen))
    (Sum.map (Fin.natAdd γ.numOpen) (Fin.natAdd β.numOpen)) hnat
    (Fin.natAdd β.numClosed) (fun c => rfl) hr' (r' := r.disjointUnion r')
    (lookup_closedIn_union_right r r') (circleCorners_union_right r hr') (room_union_right r r')
    hV' hWr (X := t.2.map (pairUnionLeft α β γ α' β' γ')) (Y := [])
    (fun y hy => by
      rw [List.append_nil] at hy
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      refine ⟨fun c => closedIn_pairUnionLeft_ne x c, fun a h => ?_⟩
      rw [word_transport, List.map_map] at h
      obtain ⟨z, -, hz⟩ := List.mem_map.1 h
      exact quadLeft_ne_quadRight z.1 a hz)
    (List.finRange β'.numClosed) [(0, joinOpen (pairList ([] : CellList α' β') r'))]
    (t.1 + markerCount V (List.finRange β.numClosed) * r'.degree d) (List.nodup_finRange _)
    (fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      exact isRightState_joinOpen hr' _)
  simp only [List.map_cons, List.map_nil, zero_add, List.append_nil] at h₂
  simp only [hdeg, show itemsDegree d ([] : List (PairItem (α.union α') (β.union β')
    (γ.union γ'))) = 0 from rfl, mul_zero, zero_add]
  erw [h₂]
  refine List.map_congr_left fun t' _ => Prod.ext ?_ rfl
  simp [itemsDegree, Function.comp_def, degree_transport]
  ring

/-- **The degree on the side of the second cell**: its own and the inserted markers. -/
theorem degree_of_mem_glueRight (d : ℤ) {r : CellList β γ} (hr : r.IsNodal)
    {V : Fin β.numClosed → List (ℕ × Option L)} (hV : ∀ c, ∀ z ∈ V c, Even z.1)
    {cs : List (Fin β.numClosed)} (hcs : cs.Nodup) {t : ℤ × List (PairItem α β γ)}
    (ht : t ∈ glueRight d r V cs) : itemsDegree d t.2 = r.degree d + markerCount V cs := by
  have key : ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))) (k : ℤ),
      cs.Nodup → (∀ t ∈ ts, IsRightState r cs t.2 ∧ itemsDegree d t.2 = k) →
        ∀ t ∈ cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts,
          itemsDegree d t.2 = k + markerCount V cs := by
    intro cs
    induction cs with
    | nil => exact fun ts k _ h t ht => by simp [markerCount, (h t ht).2]
    | cons c cs ih =>
      intro ts k hn hts t ht
      rw [List.nodup_cons] at hn
      rw [ih _ (k + (((V c).length - 1 : ℕ) : ℤ)) hn.2 (fun u hu => ⟨IsRightState.of_mem_flatMap
        hr hV hn.1 (fun t ht => (hts t ht).1) u hu, ?_⟩) t ht]
      · simp only [markerCount, List.map_cons, List.sum_cons]
        ring
      obtain ⟨t₀, ht₀, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      unfold insertAnnulus at hu'
      split at hu'
      case h_2 => cases hu'
      rename_i s first rest hl hw
      obtain ⟨pieces, hp, rfl⟩ := List.mem_map.1 hu'
      obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
      have hblocks : ∀ b ∈ (circleCorners (pairList ([] : CellList α β) r) s).zip pieces,
          b.2 = [] ∨ IsStableSlot t₀.2 b.1 := by
        rintro ⟨x, B⟩ hb
        by_cases hx : ((pairList ([] : CellList α β) r).any fun y =>
            y.isStable && y.word.any fun z => z.1 = x) = true
        · exact .inr ((hts t₀ ht₀).1.stable c List.mem_cons_self s hl x (List.of_mem_zip hb).1 hx)
        · refine .inl (List.forall₂_zip hfit (a := (pairList ([] : CellList α β) r).any fun y =>
            y.isStable && y.word.any fun z => z.1 = x) ?_ (by simpa using hx))
          rw [List.zip_map_left]
          exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
      simp only [itemsDegree, List.map_map, Function.comp_def, degree_modifyWord_map]
      rw [show ∀ g : List (PairItem α β γ), (g.map fun x => x.degree d).sum = itemsDegree d g from
        fun _ => rfl, degree_filter_closedIn, (degree_foldr_insertAfter d _ _ hblocks).1,
        List.flatMap_def, List.map_snd_zip (by rw [length_of_mem_distributions hp]; simp), hflat,
        (hts t₀ ht₀).2, hw]
      simp
  exact key cs _ _ hcs (fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    refine ⟨isRightState_joinOpen hr cs, ?_⟩
    rw [degree_joinOpen, degree_pairList]
    simp [degree]) t ht

end CellList

end ChainFactorization
