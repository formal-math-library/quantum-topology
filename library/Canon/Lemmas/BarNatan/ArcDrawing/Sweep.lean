/-
Lines across a planar wiring diagram.
-/
import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.Diagram.Realization.Sweep

/-!
# Lines across a planar wiring diagram

A horizontal line across a picture of a wiring diagram has some holes below it, and it cuts arcs,
which end above it in marked points.  It can be moved down past the lowest point of an arc, and past
a hole.

## Main definitions

* `RefinedNotions.IsLine D C L`: a line with the holes `C` below it, which cuts the arcs that end in
  the marked points `L`, from left to right.
* `RefinedNotions.HasPotentials D C L`: the flows of the picture below the line are differences of
  functions on the regions.

## Main results

* `RefinedNotions.exists_arc`: if no arc leads from the line to a hole below it, an arc joins two
  neighbours on the line.
-/

namespace RefinedNotions

open BarNatan ArcDiagram

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-! ### Lines -/

/-- The marked points of a hole, counterclockwise from its base point. -/
def holeEnds (i : ι) : List (ArcEnd ι ks k) :=
  List.ofFn fun j : Fin (ks i) => Sum.inr ⟨i, j⟩

/-- The marked points of the outer circle, clockwise from its base point. -/
def outerEnds (ks : ι → ℕ) (k : ℕ) : List (ArcEnd ι ks k) :=
  (List.ofFn Sum.inl).reverse

theorem mem_holeEnds {i : ι} {x : ArcEnd ι ks k} : x ∈ holeEnds i ↔ circle x = some i := by
  rw [holeEnds, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · rcases x with q | ⟨i', j⟩
    · exact fun h => nomatch h
    · rintro h
      obtain rfl := Option.some_injective _ h
      exact ⟨j, rfl⟩

theorem nodup_holeEnds (i : ι) : (holeEnds i : List (ArcEnd ι ks k)).Nodup :=
  List.nodup_ofFn.2 fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2

/-- A marked point takes part in the picture below a line: it lies on a hole below the line, or its
arc is cut by the line. -/
def IsActive (C : Finset ι) (L : List (ArcEnd ι ks k)) (x : ArcEnd ι ks k) : Prop :=
  x ∈ L ∨ ∃ i ∈ C, circle x = some i

/-- A line across the diagram `D` with the holes `C` below it, which cuts the arcs that end above it
in the marked points `L`, from left to right. -/
structure IsLine (D : ArcDiagram ι ks k) (C : Finset ι) (L : List (ArcEnd ι ks k)) : Prop where
  /-- Every arc is cut at most once. -/
  nodup : L.Nodup
  /-- The arcs that are cut end above the line. -/
  circle_ne : ∀ x ∈ L, ∀ i ∈ C, circle x ≠ some i
  /-- Below the line, arcs join marked points to each other or to the line. -/
  active_pair : ∀ x, IsActive C L x → IsActive C L (D.pair x)

section Moves

variable {D : ArcDiagram ι ks k} {C : Finset ι} {L₁ L₂ M : List (ArcEnd ι ks k)}
  {x : ArcEnd ι ks k}

/-- The two ends of an arc between neighbours on a line are no longer active after its removal. -/
theorem IsLine.isActive_arc (h : IsLine D C (L₁ ++ x :: D.pair x :: L₂)) {y : ArcEnd ι ks k} :
    IsActive C (L₁ ++ L₂) y ↔
      IsActive C (L₁ ++ x :: D.pair x :: L₂) y ∧ y ≠ x ∧ y ≠ D.pair x := by
  have h1 := h.nodup
  rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons] at h1
  have h2 := h.circle_ne x (by simp)
  have h3 := h.circle_ne (D.pair x) (by simp)
  simp only [List.mem_append, List.mem_cons, not_or] at h1
  unfold IsActive
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h4 | ⟨i, hi, h4⟩)
    · refine ⟨by tauto, ?_, ?_⟩ <;> rintro rfl <;> tauto
    · refine ⟨Or.inr ⟨i, hi, h4⟩, ?_, ?_⟩ <;> rintro rfl
      exacts [h2 i hi h4, h3 i hi h4]
  · tauto

/-- An arc between neighbours on a line can be removed. -/
theorem IsLine.arc (h : IsLine D C (L₁ ++ x :: D.pair x :: L₂)) : IsLine D C (L₁ ++ L₂) where
  nodup := h.nodup.sublist (List.Sublist.append (List.Sublist.refl _)
    ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)))
  circle_ne y hy := h.circle_ne y (by
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    tauto)
  active_pair y hy := by
    obtain ⟨h1, h2, h3⟩ := h.isActive_arc.1 hy
    refine h.isActive_arc.2 ⟨h.active_pair y h1, fun h4 => h3 ?_, fun h4 => h2 ?_⟩
    · rw [← h4, D.pair_pair]
    · rw [← D.pair_pair y, h4, D.pair_pair]

variable [DecidableEq ι] {i : ι}

/-- Moving a hole from below a line to the line does not change the active points. -/
theorem isActive_hole (hM : M ~r holeEnds i) {y : ArcEnd ι ks k} :
    IsActive C (L₁ ++ (M ++ L₂)) y ↔ IsActive (insert i C) (L₁ ++ L₂) y := by
  unfold IsActive
  simp only [List.mem_append, Finset.mem_insert, exists_eq_or_imp, hM.mem_iff, mem_holeEnds]
  tauto

/-- A hole can be moved from below a line to the line. -/
theorem IsLine.hole (h : IsLine D (insert i C) (L₁ ++ L₂)) (hi : i ∉ C) (hM : M ~r holeEnds i) :
    IsLine D C (L₁ ++ (M ++ L₂)) where
  nodup := by
    have h1 : ∀ y ∈ M, y ∉ L₁ ∧ y ∉ L₂ := fun y hy => by
      have h2 := h.circle_ne y
      simp only [List.mem_append, Finset.mem_insert, forall_eq_or_imp] at h2
      have h3 := mem_holeEnds.1 (hM.mem_iff.1 hy)
      tauto
    have h2 := List.nodup_append.1 h.nodup
    refine List.nodup_append.2 ⟨h2.1, List.nodup_append.2
      ⟨hM.nodup_iff.2 (nodup_holeEnds i), h2.2.1, fun a ha b hb hab => (h1 a ha).2 (hab ▸ hb)⟩,
      fun a ha b hb hab => ?_⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact (h1 b hb).1 (hab ▸ ha)
    · exact h2.2.2 a ha b hb hab
  circle_ne y hy j hj := by
    simp only [List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact h.circle_ne y (List.mem_append_left _ hy) j (Finset.mem_insert_of_mem hj)
    · rw [mem_holeEnds.1 (hM.mem_iff.1 hy)]
      exact fun h2 => hi (Option.some_injective _ h2 ▸ hj)
    · exact h.circle_ne y (List.mem_append_right _ hy) j (Finset.mem_insert_of_mem hj)
  active_pair y hy := (isActive_hole hM).2 (h.active_pair y ((isActive_hole hM).1 hy))

end Moves

/-! ### Potentials -/

section Potentials

/-- Along the list `l` the function `g` takes at each marked point the value which it takes at the
other end of the arc of the point before.  The first value is `u`, and the value at the other end of
the last arc is `v`. -/
def IsChained (D : ArcDiagram ι ks k) (g : ArcEnd ι ks k → ℚ) : ℚ → List (ArcEnd ι ks k) → ℚ → Prop
  | u, [], v => u = v
  | u, x :: l, v => g x = u ∧ IsChained D g (g (D.pair x)) l v

variable {D : ArcDiagram ι ks k} {C : Finset ι} {L L₁ L₂ M : List (ArcEnd ι ks k)}
  {x : ArcEnd ι ks k} {g : ArcEnd ι ks k → ℚ}

theorem isChained_append {u v : ℚ} :
    IsChained D g u (L₁ ++ L₂) v ↔ ∃ w, IsChained D g u L₁ w ∧ IsChained D g w L₂ v := by
  induction L₁ generalizing u with
  | nil => simp [IsChained]
  | cons x l ih => simp [IsChained, ih, and_assoc]

/-- A cyclic chain can be rotated. -/
theorem exists_isChained_of_isRotated (h : L₁ ~r L₂) (h₁ : ∃ u, IsChained D g u L₁ u) :
    ∃ u, IsChained D g u L₂ u := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 h
  obtain ⟨u, hu⟩ := h₁
  rw [← List.take_append_drop n L₁, isChained_append] at hu
  obtain ⟨w, h₁, h₂⟩ := hu
  rw [List.rotate_eq_drop_append_take hn]
  exact ⟨w, isChained_append.2 ⟨u, h₂, h₁⟩⟩

/-- The flows of the picture below a line have potentials on the regions: a flow `z` changes sign
along the arcs, and it sums to zero around the holes and along the line. -/
def HasPotentials (D : ArcDiagram ι ks k) (C : Finset ι) (L : List (ArcEnd ι ks k)) : Prop :=
  ∀ z : ArcEnd ι ks k → ℤ, (∀ x, IsActive C L x → z (D.pair x) = -z x) → (L.map z).sum = 0 →
    (∀ i ∈ C, ((holeEnds i).map z).sum = 0) →
      ∃ g : ArcEnd ι ks k → ℚ, (∃ u, IsChained D g u L u) ∧
        (∀ i ∈ C, ∃ u, IsChained D g u (holeEnds i) u) ∧
          ∀ x, IsActive C L x → (z x : ℚ) = g x - g (D.pair x)

/-- Potentials survive when an arc between neighbours on a line is removed. -/
theorem HasPotentials.arc (hp : HasPotentials D C (L₁ ++ x :: D.pair x :: L₂))
    (h : IsLine D C (L₁ ++ x :: D.pair x :: L₂)) : HasPotentials D C (L₁ ++ L₂) := by
  classical
  intro z hz hL hC
  have h1 := h.nodup
  rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons] at h1
  simp only [List.mem_append, List.mem_cons, not_or] at h1
  have hcx := h.circle_ne x (by simp)
  have hcy := h.circle_ne (D.pair x) (by simp)
  set z' : ArcEnd ι ks k → ℤ := fun y => if y = x ∨ y = D.pair x then 0 else z y with hz'
  have e1 : z' x = 0 := if_pos (Or.inl rfl)
  have e2 : z' (D.pair x) = 0 := if_pos (Or.inr rfl)
  have e3 {y : ArcEnd ι ks k} (h1 : y ≠ x) (h2 : y ≠ D.pair x) : z' y = z y :=
    if_neg (not_or.2 ⟨h1, h2⟩)
  have e4 (l : List (ArcEnd ι ks k)) (h1 : x ∉ l) (h2 : D.pair x ∉ l) : l.map z' = l.map z :=
    List.map_congr_left fun y hy => e3 (fun h => h1 (h ▸ hy)) (fun h => h2 (h ▸ hy))
  have key := hp z' (fun y hy => ?_) ?_ fun i hi => ?_
  · obtain ⟨g, ⟨u, hu⟩, hg, hgz⟩ := key
    refine ⟨g, ⟨u, ?_⟩, hg, fun y hy => ?_⟩
    · rw [isChained_append] at hu ⊢
      obtain ⟨w, h2, h3, h4, h5⟩ := hu
      rw [D.pair_pair, h3] at h5
      exact ⟨w, h2, h5⟩
    · obtain ⟨h2, h3, h4⟩ := h.isActive_arc.1 hy
      rw [← e3 h3 h4]
      exact hgz y h2
  · by_cases h2 : y = x
    · rw [h2, e1, e2, neg_zero]
    by_cases h3 : y = D.pair x
    · rw [h3, D.pair_pair, e1, e2, neg_zero]
    rw [e3 h2 h3, e3 (fun h4 => h3 (by rw [← h4, D.pair_pair]))
      (fun h4 => h2 (by rw [← D.pair_pair y, h4, D.pair_pair]))]
    exact hz y (h.isActive_arc.2 ⟨hy, h2, h3⟩)
  · rw [List.map_append, List.map_cons, List.map_cons, e1, e2, e4 L₁ (by tauto) (by tauto),
      e4 L₂ (by tauto) (by tauto)]
    simpa using hL
  · rw [e4 _ (fun h => hcx i hi (mem_holeEnds.1 h)) (fun h => hcy i hi (mem_holeEnds.1 h))]
    exact hC i hi

variable [DecidableEq ι] {i : ι}

/-- Potentials survive when a hole joined to a line by an arc is moved to the line: its other
marked points take the place of this arc. -/
theorem HasPotentials.join (hp : HasPotentials D (insert i C) (L₁ ++ x :: L₂)) (hi : i ∉ C)
    (h : IsLine D (insert i C) (L₁ ++ x :: L₂)) (hM : (D.pair x :: M) ~r holeEnds i) :
    HasPotentials D C (L₁ ++ (M ++ L₂)) := by
  classical
  intro z hz hL hC
  have e0 : L₁ ++ x :: L₂ = (L₁ ++ [x]) ++ L₂ := by simp
  have e0' : (L₁ ++ [x]) ++ ((D.pair x :: M) ++ L₂) = L₁ ++ x :: D.pair x :: (M ++ L₂) := by simp
  rw [e0] at hp h
  have h' := h.hole hi hM
  rw [e0'] at h'
  have hact {y : ArcEnd ι ks k} : IsActive (insert i C) ((L₁ ++ [x]) ++ L₂) y ↔
      IsActive C (L₁ ++ x :: D.pair x :: (M ++ L₂)) y := by
    rw [← e0', isActive_hole hM]
  have h1 := h'.nodup
  rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons] at h1
  simp only [List.mem_append, List.mem_cons, not_or] at h1
  have hcx := h'.circle_ne x (by simp)
  have hcy := h'.circle_ne (D.pair x) (by simp)
  set s : ℤ := (M.map z).sum with hs
  set z' : ArcEnd ι ks k → ℤ := fun y => if y = x then s else if y = D.pair x then -s else z y
    with hz'
  have e1 : z' x = s := if_pos rfl
  have e2 : z' (D.pair x) = -s := (if_neg (D.pair_ne x)).trans (if_pos rfl)
  have e3 {y : ArcEnd ι ks k} (h1 : y ≠ x) (h2 : y ≠ D.pair x) : z' y = z y :=
    (if_neg h1).trans (if_neg h2)
  have e4 (l : List (ArcEnd ι ks k)) (h1 : x ∉ l) (h2 : D.pair x ∉ l) : l.map z' = l.map z :=
    List.map_congr_left fun y hy => e3 (fun h => h1 (h ▸ hy)) (fun h => h2 (h ▸ hy))
  have key := hp z' (fun y hy => ?_) ?_ fun j hj => ?_
  · obtain ⟨g, ⟨u, hu⟩, hg, hgz⟩ := key
    obtain ⟨v, hv, hv'⟩ := exists_isChained_of_isRotated hM.symm (hg i (Finset.mem_insert_self i C))
    refine ⟨g, ⟨u, ?_⟩, fun j hj => hg j (Finset.mem_insert_of_mem hj), fun y hy => ?_⟩
    · rw [← e0, isChained_append] at hu
      obtain ⟨w, h2, h3, h4⟩ := hu
      rw [D.pair_pair, h3, ← hv] at hv'
      exact isChained_append.2 ⟨w, h2, isChained_append.2 ⟨_, hv', h4⟩⟩
    · obtain ⟨h2, h3, h4⟩ := h'.isActive_arc.1 hy
      rw [← e3 h3 h4]
      exact hgz y (hact.2 h2)
  · by_cases h2 : y = x
    · rw [h2, e1, e2]
    by_cases h3 : y = D.pair x
    · rw [h3, D.pair_pair, e1, e2, neg_neg]
    rw [e3 h2 h3, e3 (fun h4 => h3 (by rw [← h4, D.pair_pair]))
      (fun h4 => h2 (by rw [← D.pair_pair y, h4, D.pair_pair]))]
    exact hz y (h'.isActive_arc.2 ⟨hact.1 hy, h2, h3⟩)
  · rw [← e0, List.map_append, List.map_cons, e1, e4 L₁ (by tauto) (by tauto),
      e4 L₂ (by tauto) (by tauto)]
    simpa using hL
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [← (hM.perm.map z').sum_eq, List.map_cons, e2, e4 M (by tauto) (by tauto)]
      simp [hs]
    · rw [e4 _ (fun h => hcx j hj (mem_holeEnds.1 h)) (fun h => hcy j hj (mem_holeEnds.1 h))]
      exact hC j hj

end Potentials

/-! ### Chains around circles -/

section Chains

variable {D : ArcDiagram ι ks k} {C : Finset ι} {L : List (ArcEnd ι ks k)}
  {g : ArcEnd ι ks k → ℚ}

/-- A function is chained along a list in which it takes at each point the value at the other end of
the arc of the point before. -/
theorem isChained_cons {x : ArcEnd ι ks k} {u v : ℚ} :
    IsChained D g u (x :: L) v ↔ g x = u ∧ (x :: L).IsChain (fun a b => g b = g (D.pair a)) ∧
      g (D.pair ((x :: L).getLast (List.cons_ne_nil x L))) = v := by
  induction L generalizing x u with
  | nil => simp [IsChained]
  | cons y l ih =>
    rw [IsChained, ih, List.isChain_cons_cons, List.getLast_cons (List.cons_ne_nil y l)]
    tauto

/-- A function is chained along a cyclic list when it takes at each point the value at the other end
of the arc of the point before. -/
theorem exists_isChained (h : ∀ t (ht : t < L.length),
    g (L[(t + 1) % L.length]'(Nat.mod_lt _ (by omega))) = g (D.pair L[t])) :
    ∃ u, IsChained D g u L u := by
  rcases L with - | ⟨x, l⟩
  · exact ⟨0, rfl⟩
  · refine ⟨_, isChained_cons.2 ⟨rfl, List.isChain_iff_getElem.2 fun t ht => ?_, ?_⟩⟩
    · have h1 := h t (by omega)
      simp only [Nat.mod_eq_of_lt ht] at h1
      exact h1
    · have h1 := h l.length (by simp)
      simp only [List.length_cons, Nat.mod_self, List.getElem_cons_zero] at h1
      rw [h1, List.getLast_eq_getElem]
      simp

/-- When no arc that is cut by the line leads to a hole below it, two neighbours on the line are
joined by an arc. -/
theorem exists_arc (h : IsLine D C L) (hp : HasPotentials D C L) (hL : L ≠ [])
    (hpair : ∀ x ∈ L, D.pair x ∈ L) : ∃ L₁ x L₂, L = L₁ ++ x :: D.pair x :: L₂ := by
  classical
  have hft {t : ℕ} (ht : t < L.length) : L.getD t (L.head hL) = L[t] := List.getD_eq_getElem _ _ ht
  obtain ⟨t, ht, he⟩ := Diagram.Realization.exists_adjacent_arc D.pair D.pair_pair D.pair_ne
    L.length (fun t => L.getD t (L.head hL)) (List.length_pos_of_ne_nil hL)
    (fun s hs t ht h1 => by
      simp only [hft hs, hft ht] at h1
      exact h.nodup.getElem_inj_iff.1 h1)
    (fun s hs => by
      obtain ⟨t, ht, h1⟩ := List.getElem_of_mem (hpair _ (List.getElem_mem hs))
      exact ⟨t, ht, by simp only [hft hs, hft ht, h1]⟩)
    (fun z hz hz0 => by
      have hz1 (x) (hx : x ∉ L) : z x = 0 := hz0 x fun t ht h1 => hx (by
        rw [h1, hft ht]
        exact List.getElem_mem ht)
      have h1 : (L.map D.pair).Perm L :=
        (List.perm_ext_iff_of_nodup (h.nodup.map (Function.Involutive.injective D.pair_pair))
          h.nodup).2 fun x => by
          rw [List.mem_map]
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hpair y hy, fun hx => ⟨_, hpair x hx, D.pair_pair x⟩⟩
      have h2 : (L.map z).sum = 0 := by
        have h3 := (h1.map z).sum_eq
        rw [List.map_map, show z ∘ D.pair = Neg.neg ∘ z from funext hz, ← List.map_map,
          ← List.sum_neg] at h3
        omega
      obtain ⟨g, ⟨u, hu⟩, -, hg⟩ := hp z (fun x _ => hz x) h2 fun i hi =>
        List.sum_eq_zero fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact hz1 x fun h3 => h.circle_ne x h3 i hi (mem_holeEnds.1 hx)
      refine ⟨g, fun t ht => ?_, fun t ht => ?_⟩
      · simp only [hft ht, hft (Nat.lt_of_succ_lt ht)]
        obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hL
        exact List.isChain_iff_getElem.1 (isChained_cons.1 hu).2.1 t ht
      · simp only [hft ht]
        exact hg _ (Or.inl (List.getElem_mem ht)))
  refine ⟨L.take t, L[t], L.drop (t + 2), ?_⟩
  simp only [hft ht, hft (Nat.lt_of_succ_lt ht)] at he
  rw [he, ← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]

/-- The rotation of the numbers below `n`. -/
theorem coe_finRotate_eq_mod {n : ℕ} (j : Fin n) : (finRotate n j : ℕ) = (j + 1) % n := by
  rcases n with - | n
  · exact j.elim0
  · rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A function on the regions is chained along the circles. -/
theorem exists_isChained_ends (hg : ∀ x, g (rotPerm ι ks k x) = g (D.pair x)) :
    (∃ u, IsChained D g u (outerEnds ks k) u) ∧ ∀ i, ∃ u, IsChained D g u (holeEnds i) u := by
  refine ⟨exists_isChained fun t ht => ?_, fun i => exists_isChained fun t ht => ?_⟩
  · rw [← hg]
    have hk : t < k := by simpa [outerEnds] using ht
    congr 1
    simp only [outerEnds, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn,
      List.length_reverse]
    refine congrArg Sum.inl ((finRotate k).eq_symm_apply.2 (Fin.ext ?_))
    rw [coe_finRotate_eq_mod]
    rcases Nat.lt_or_ge (t + 1) k with h2 | h2
    · simp only [Nat.mod_eq_of_lt h2]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · obtain rfl : k = t + 1 := by omega
      simp
  · rw [← hg]
    have h1 : t < ks i := by simpa [holeEnds] using ht
    congr 1
    simp only [holeEnds, List.getElem_ofFn, List.length_ofFn]
    exact congrArg (fun j => (Sum.inr ⟨i, j⟩ : ArcEnd ι ks k))
      (Fin.ext (coe_finRotate_eq_mod ⟨t, h1⟩).symm)

variable [Fintype ι]

/-- Every marked point lies on a hole or on the outer circle. -/
theorem isActive_univ (x : ArcEnd ι ks k) : IsActive Finset.univ (outerEnds ks k) x := by
  rcases x with q | y
  · exact Or.inl (List.mem_reverse.2 (List.mem_ofFn.2 ⟨q, rfl⟩))
  · exact Or.inr ⟨y.1, Finset.mem_univ _, rfl⟩

/-- All holes lie below the line that cuts the arcs to the outer circle. -/
theorem isLine_univ (D : ArcDiagram ι ks k) : IsLine D Finset.univ (outerEnds ks k) where
  nodup := List.nodup_reverse.2 (List.nodup_ofFn.2 Sum.inl_injective)
  circle_ne x hx i _ := by
    rw [outerEnds, List.mem_reverse, List.mem_ofFn] at hx
    obtain ⟨q, rfl⟩ := hx
    exact fun h => nomatch h
  active_pair x _ := isActive_univ _

end Chains

end RefinedNotions
