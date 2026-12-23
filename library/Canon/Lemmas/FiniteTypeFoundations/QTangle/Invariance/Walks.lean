import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.SameValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Successor
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramWord

/-!
# The components of a stack of levels

Levels whose neighbours share their words are the levels of a diagram, and the diagram is unique
up to naming its components: these are the orbits of the successor of a point, each cycle begun
at its first downward point.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_of_levels`: the diagram of a stack of levels.
* `FiniteTypeFoundations.QTangleDecomposition.exists_equiv_of_levels_eq`: it is unique up to names.
-/

namespace FiniteTypeFoundations

open Kontsevich

/-- Two cycles that begin at their first downward point begin alike. -/
theorem head_eq_of_startsFirst {dirs : List (List Bool)} {w w' : List (ℕ × ℕ)} (hne : w ≠ [])
    (hne' : w' ≠ []) (h : w.IsRotated w') (hs : Level.StartsFirst dirs w)
    (hs' : Level.StartsFirst dirs w') (hd : ∃ s ∈ w, (dirs.getD s.1 []).getD s.2 false = false) :
    w.head hne = w'.head hne' := by
  obtain ⟨s, hsw, hsd⟩ := hd
  have h1 := hs s hsw hsd
  have h2 := hs' s (h.perm.mem_iff.mp hsw) hsd
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne] at h1
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne'] at h2
  simp only [Option.getD_some] at h1 h2
  have a := hs _ (h.perm.mem_iff.mpr (List.head_mem hne')) h2.1
  have b := hs' _ (h.perm.mem_iff.mp (List.head_mem hne)) h1.1
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne] at a
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne'] at b
  simp only [Option.getD_some] at a b
  exact Prod.ext (by omega) (by omega)

open Autonomous.WordCat Diagram.Sliced in
/-- The slab of a level leads from its bottom word to its top word. -/
theorem isPath_levelSlab (l : Level) :
    IsPath (S := TangleB.RibbonCat.sig) (boundarySigns l.bottom) (levelSlab l).toList
      (boundarySigns l.top) := by
  have h := l.oriented
  obtain ⟨sh, top, bot, _, _, _⟩ := l
  dsimp only at h ⊢
  cases sh with
  | @crossing p t i hp =>
    rw [Level.Shape.row, List.append_assoc, List.singleton_append] at h
    obtain ⟨A, t', b', hA, ht, hb, h'⟩ := exists_of_orientedRow_replicate_append h
    match p, t', b', h' with
    | true, x :: y :: tt, u :: v :: bb, h' | false, x :: y :: tt, u :: v :: bb, h' =>
      simp only [if_true, Bool.false_eq_true, if_false, orientedRow, Bool.and_eq_true,
        beq_iff_eq] at h'
      obtain ⟨⟨rfl, rfl⟩, h'⟩ := h'
      obtain rfl := eq_of_orientedRow_replicate h'
      simp [levelSlab, boundarySigns, ht, hb, ← hA, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod,
        List.drop_append, List.drop_eq_nil_of_le]
    | true, [], _, h' | true, [_], _, h' | true, _ :: _ :: _, [], h'
    | true, _ :: _ :: _, [_], h' | false, [], _, h' | false, [_], _, h'
    | false, _ :: _ :: _, [], h' | false, _ :: _ :: _, [_], h' =>
      simp [orientedRow] at h'
  | @cap t i hp =>
    rw [Level.Shape.row, List.append_assoc, List.singleton_append] at h
    obtain ⟨A, t', b', hA, ht, hb, h'⟩ := exists_of_orientedRow_replicate_append h
    match t', b', h' with
    | _, [], h' | _, [_], h' => simp [orientedRow] at h'
    | tt, u :: v :: bb, h' =>
      simp only [orientedRow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h'
      obtain ⟨huv, h'⟩ := h'
      obtain rfl : v = !u := Bool.eq_not.2 (Ne.symm huv)
      obtain rfl := eq_of_orientedRow_replicate h'
      simp [levelSlab, boundarySigns, ht, hb, ← hA, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
  | @cup t i hp =>
    rw [Level.Shape.row, List.append_assoc, List.singleton_append] at h
    obtain ⟨A, t', b', hA, ht, hb, h'⟩ := exists_of_orientedRow_replicate_append h
    match t', b', h' with
    | [], _, h' | [_], _, h' => simp [orientedRow] at h'
    | x :: y :: tt, bb, h' =>
      simp only [orientedRow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h'
      obtain ⟨hxy, h'⟩ := h'
      obtain rfl : y = !x := Bool.eq_not.2 (Ne.symm hxy)
      obtain rfl := eq_of_orientedRow_replicate h'
      simp [levelSlab, boundarySigns, ht, hb, ← hA, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
  | @move rev t i A B C hp =>
    rw [Level.Shape.row] at h
    simp [levelSlab, boundarySigns, eq_of_orientedRow_replicate h, IsPath]

namespace QTangleDecomposition

variable {X Y : Type}

/-- The list of a component is an orbit of the successor. -/
theorem isOrbit_walk (D : QTangleDecomposition X) (x : X) :
    IsOrbit (QTangle.next? D.top D.levels) (QTangle.points D.top D.levels).toFinset
      (D.closed x) (D.walk x) := by
  refine ⟨D.walk_ne_nil x, (D.walk_nodup x).1,
    fun a ha => List.mem_toFinset.mpr ((D.walk_nodup x).2 a ha), fun h => ⟨?_, (D.walk_arc x h).2⟩,
    fun h => D.walk_circle x h⟩
  refine (QTangle.enters_iff_no_predecessor D.joins
    ((D.walk_nodup x).2 _ (List.head_mem _))).mp ?_
  simpa [List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x)] using
    (D.walk_arc x h).1

/-- A point at which a strand enters is where an arc begins. -/
theorem exists_arc_of_enters (D : QTangleDecomposition X) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points D.top D.levels) (he : QTangle.enters D.top D.levels s = true) :
    ∃ x, D.closed x = false ∧ (D.walk x).head (D.walk_ne_nil x) = s := by
  obtain ⟨x, hx, -⟩ := D.covers s hs
  have ho := D.isOrbit_walk x
  have hno := (QTangle.enters_iff_no_predecessor D.joins hs).mp he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi0 : i = 0 := by
    by_contra h0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact hno _ (ho.subset _ (List.getElem_mem _)) (ho.map_getElem k hi)
  subst hi0
  refine ⟨x, ?_, List.head_eq_getElem _⟩
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have := ho.map_getLast
  simp only [hc, if_true, List.head_eq_getElem] at this
  exact hno _ (ho.subset _ (List.getLast_mem _)) this

/-- A point without successor is where an arc ends. -/
theorem exists_arc_of_next?_eq_none (D : QTangleDecomposition X) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points D.top D.levels) (he : QTangle.next? D.top D.levels s = none) :
    ∃ x, D.closed x = false ∧ (D.walk x).getLast (D.walk_ne_nil x) = s := by
  obtain ⟨x, hx, -⟩ := D.covers s hs
  have ho := D.isOrbit_walk x
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hlast : i = (D.walk x).length - 1 := by
    by_contra h
    rw [ho.map_getElem i (by omega)] at he
    cases he
  subst hlast
  refine ⟨x, ?_, List.getLast_eq_getElem _⟩
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have := ho.map_getLast
  simp [List.getLast_eq_getElem, he, hc] at this

/-- Lists that are components of one diagram agree when they share a point. -/
theorem walk_eq_of_mem {t b : NonAssocWord Bool} {ls : List Level}
    (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) {cl cl' : Bool} {w w' : List (ℕ × ℕ)}
    (ho : IsOrbit (QTangle.next? t ls) (QTangle.points t ls).toFinset cl w)
    (ho' : IsOrbit (QTangle.next? t ls) (QTangle.points t ls).toFinset cl' w')
    (hs : cl = true → Level.StartsFirst (QTangle.dirs t ls) w)
    (hs' : cl' = true → Level.StartsFirst (QTangle.dirs t ls) w')
    {s : ℕ × ℕ} (hm : s ∈ w) (hm' : s ∈ w') : cl = cl' ∧ w = w' := by
  obtain ⟨rfl, harc, hrot⟩ := ho.sameLegs (QTangle.isPartialInjection_next? h) ho' hm hm'
  refine ⟨rfl, ?_⟩
  cases cl
  · exact harc rfl
  · exact ho.eq_of_head_eq ho' (head_eq_of_startsFirst ho.ne_nil ho'.ne_nil hrot (hs rfl) (hs' rfl)
      (QTangle.exists_downward_of_cycle h ho))

/-- An orbit through a point, a cycle begun at its first downward point. -/
theorem exists_component {t b : NonAssocWord Bool} {ls : List Level}
    (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points t ls) :
    ∃ p : Bool × List (ℕ × ℕ),
      IsOrbit (QTangle.next? t ls) (QTangle.points t ls).toFinset p.1 p.2 ∧
        (p.1 = true → Level.StartsFirst (QTangle.dirs t ls) p.2) ∧ s ∈ p.2 := by
  obtain ⟨cl, w, ho, hsw⟩ :=
    exists_isOrbit (QTangle.isPartialInjection_next? h) (List.mem_toFinset.mpr hs)
  cases cl
  · exact ⟨(false, w), ho, by simp, hsw⟩
  obtain ⟨d, hd, hdown⟩ := QTangle.exists_downward_of_cycle h ho
  obtain ⟨m, hm, hmin⟩ := (w.filter fun y => !QTangle.isUp t ls y).toFinset.exists_min_image
    (fun y => toLex y) ⟨d, by simp [hd, hdown]⟩
  simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at hm hmin
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm.1
  refine ⟨(true, w.rotate i), ho.rotate i, fun _ y hy hyd => ?_, List.mem_rotate.mpr hsw⟩
  have e : (w.rotate i).headD y = w[i] := by
    rw [List.headD_eq_head?_getD, List.head?_rotate hi, List.getElem?_eq_getElem hi,
      Option.getD_some]
  rw [e]
  refine ⟨hm.2, ?_⟩
  rcases Prod.Lex.le_iff.mp (hmin y ⟨List.mem_rotate.mp hy, hyd⟩) with h' | ⟨h', h''⟩
  · exact Or.inl h'
  · exact Or.inr ⟨h', h''⟩

/-- **Levels whose neighbours share their words are the levels of a diagram.** -/
theorem exists_of_levels (t b : NonAssocWord Bool) (ls : List Level)
    (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) :
    ∃ (n : ℕ) (D : QTangleDecomposition (Fin n)), D.levels = ls ∧ D.top = t ∧ D.bottom = b := by
  classical
  choose p hp using fun s : {s // s ∈ QTangle.points t ls} => exists_component h s.2
  set comps : Finset (Bool × List (ℕ × ℕ)) := (QTangle.points t ls).toFinset.attach.image
    fun s => p ⟨s.1, List.mem_toFinset.mp s.2⟩ with hcomps
  let e := comps.equivFin
  have hP : ∀ x : Fin comps.card,
      IsOrbit (QTangle.next? t ls) (QTangle.points t ls).toFinset (e.symm x).1.1 (e.symm x).1.2 ∧
        ((e.symm x).1.1 = true → Level.StartsFirst (QTangle.dirs t ls) (e.symm x).1.2) := by
    intro x
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (e.symm x).2
    rw [← hs]
    exact ⟨(hp _).1, (hp _).2.1⟩
  refine ⟨comps.card,
    { levels := ls, top := t, bottom := b, joins := h
      closed := fun x => (e.symm x).1.1
      walk := fun x => (e.symm x).1.2
      walk_nodup := fun x => ⟨(hP x).1.nodup, fun s hs => List.mem_toFinset.mp ((hP x).1.subset s hs)⟩
      covers := ?_
      walk_ne_nil := fun x => (hP x).1.ne_nil
      walk_arc := fun x hx => ?_
      walk_circle := fun x hx => (hP x).1.cycle hx
      walk_start := fun x hx => (hP x).2 hx }, rfl, rfl, rfl⟩
  · intro s hs
    refine ⟨e ⟨p ⟨s, hs⟩, Finset.mem_image.mpr
      ⟨⟨s, List.mem_toFinset.mpr hs⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_, ?_⟩
    · simpa using (hp ⟨s, hs⟩).2.2
    · intro x hx
      apply e.symm.injective
      rw [e.symm_apply_apply]
      obtain ⟨e1, e2⟩ := walk_eq_of_mem h (hP x).1 (hp ⟨s, hs⟩).1 (hP x).2 (hp ⟨s, hs⟩).2.1 hx
        (hp ⟨s, hs⟩).2.2
      exact Subtype.ext (Prod.ext e1 e2)
  · refine ⟨?_, ((hP x).1.chain hx).2⟩
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (hP x).1.ne_nil, Option.getD_some]
    exact (QTangle.enters_iff_no_predecessor h
      (List.mem_toFinset.mp ((hP x).1.subset _ (List.head_mem _)))).mpr ((hP x).1.chain hx).1

/-- **The levels determine a diagram up to naming its components.** -/
theorem exists_equiv_of_levels_eq (D : QTangleDecomposition X) (D' : QTangleDecomposition Y)
    (hl : D.levels = D'.levels) (ht : D.top = D'.top) :
    ∃ π : Y ≃ X, D.IsMatching D' π ∧ ∀ y, D.walk (π y) = D'.walk y := by
  classical
  have hhead : ∀ (y : Y), (D'.walk y).head (D'.walk_ne_nil y) ∈ QTangle.points D.top D.levels :=
    fun y => by rw [hl, ht]; exact (D'.walk_nodup y).2 _ (List.head_mem _)
  choose f hf hfu using fun y => D.covers _ (hhead y)
  have key : ∀ y, D.closed (f y) = D'.closed y ∧ D.walk (f y) = D'.walk y := by
    intro y
    have ho := D.isOrbit_walk (f y)
    have hs := D.walk_start (f y)
    rw [hl, ht] at ho hs
    exact walk_eq_of_mem D'.joins ho (D'.isOrbit_walk y) hs (D'.walk_start y) (hf y)
      (List.head_mem _)
  have hinj : Function.Injective f := fun y y' e => by
    have hw : D'.walk y = D'.walk y' := by rw [← (key y).2, e, (key y').2]
    exact (D'.covers _ ((D'.walk_nodup y).2 _ (List.head_mem (D'.walk_ne_nil y)))).unique
      (List.head_mem _) (hw ▸ List.head_mem _)
  have hsurj : Function.Surjective f := fun x => by
    have hm := (D.walk_nodup x).2 _ (List.head_mem (D.walk_ne_nil x))
    obtain ⟨y, hy, -⟩ := D'.covers _ (hl ▸ ht ▸ hm)
    exact ⟨y, (D.covers _ hm).unique ((key y).2 ▸ hy) (List.head_mem _)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ⟨fun y => (key y).1, fun y _ => ?_, fun y _ => ?_⟩,
    fun y => (key y).2⟩
  · change D.entryPlace (f y) = D'.entryPlace y
    simp only [entryPlace, QTangleDecomposition.isUp, (key y).2, hl, ht]
  · change D.exitPlace (f y) = D'.exitPlace y
    simp only [exitPlace, QTangleDecomposition.isUp, (key y).2, hl, ht]

/-- The word of slabs of a diagram leads from its bottom line to its top line. -/
theorem isPath_slabWord (D : QTangleDecomposition X) :
    Autonomous.WordCat.IsPath (S := TangleB.RibbonCat.sig) (boundarySigns D.bottom) D.slabWord
      (boundarySigns D.top) := by
  have key : ∀ (ls : List Level) (t b : NonAssocWord Bool),
      ls.map Level.top ++ [b] = t :: ls.map Level.bottom →
      Autonomous.WordCat.IsPath (S := TangleB.RibbonCat.sig) (boundarySigns b)
        (ls.map fun l => (levelSlab l).toList).reverse.flatten (boundarySigns t) := by
    intro ls
    induction ls with
    | nil =>
      intro t b h
      obtain rfl : b = t := by simpa using h
      exact rfl
    | cons l ls ih =>
      intro t b h
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_singleton]
      exact (ih l.bottom b h).append (isPath_levelSlab l)
  exact key D.levels D.top D.bottom D.joins

end QTangleDecomposition

end FiniteTypeFoundations
