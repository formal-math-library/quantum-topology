/-
Exploring a diagram arc by arc.
-/
import Canon.Lemmas.Diagram.Rim

/-!
# Holes in the known part of a diagram

A diagram is explored arc by arc.  At every moment some crossings are known, and some of the arcs
between them, so that these arcs join the known crossings.  The darts of the known crossings whose
arcs are not known yet are the open ones.  The rest of the plane falls into holes, and the open
darts round each hole have a cyclic order.

An open dart leads to a new crossing, or to another open dart of the same hole, which falls into two
holes then.  No other case occurs, even if a new crossing cuts the unknown part in pieces: for a
closed curve through the new arc and known arcs separates the two holes.

## Main definition

* `RefinedNotions.HasHoles`: the holes of the known part of a diagram.

## Main results

* `RefinedNotions.HasHoles.insert`: an open dart leads to a new crossing.
* `RefinedNotions.HasHoles.exists_split`: an open dart leads to another one of the same hole.
* `RefinedNotions.HasHoles.even_length`: the number of open darts round a hole is even.
* `RefinedNotions.HasHoles.fill`: all that lies in a hole is added to the known part.
* `RefinedNotions.hasHoles_of_isRim`: the hole of a part with a connected outside.
-/

open Diagram

namespace RefinedNotions

variable {D : PD} {X : Set D.Crossing} {E : Set D.Dart} {a b c : D.Crossing} {x : D.Dart}
  {l t : List D.Dart} {L : List (List D.Dart)}

/-- A flow of strength one leads from the crossing `a` to the crossing `b` along arcs with darts in
the set `E`. -/
def HasFlow (D : PD) (E : Set D.Dart) (a b : D.Crossing) : Prop :=
  ∃ z : D.Dart → ℤ, (∀ d, z (D.edge d) = -z d) ∧ (∀ d, z d ≠ 0 → d ∈ E) ∧
    ∀ c, ∑ i : ZMod 4, z (c, i) = (if c = a then 1 else 0) - if c = b then 1 else 0

theorem HasFlow.mono {F : Set D.Dart} (h : HasFlow D E a b) (hEF : E ⊆ F) : HasFlow D F a b := by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact ⟨z, h1, fun d hd => hEF (h2 d hd), h3⟩

theorem HasFlow.refl (E : Set D.Dart) (a : D.Crossing) : HasFlow D E a a :=
  ⟨0, by simp, by simp, by simp⟩

theorem HasFlow.symm (h : HasFlow D E a b) : HasFlow D E b a := by
  obtain ⟨z, h1, h2, h3⟩ := h
  refine ⟨-z, fun d => by simp [h1], fun d hd => h2 d (by simpa using hd), fun c => ?_⟩
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, h3, neg_sub]

theorem HasFlow.trans (h : HasFlow D E a b) (h' : HasFlow D E b c) : HasFlow D E a c := by
  obtain ⟨z, h1, h2, h3⟩ := h
  obtain ⟨w, h4, h5, h6⟩ := h'
  refine ⟨z + w, fun d => ?_, fun d hd => ?_, fun c => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, h1, h4, neg_add]
  · by_cases hz : z d = 0
    · exact h5 d fun hw => hd (by rw [Pi.add_apply, hz, hw, add_zero])
    · exact h2 d hz
  · simp only [Pi.add_apply, Finset.sum_add_distrib, h3, h6]
    ring

/-- The flow along one arc. -/
theorem hasFlow_of_mem (hx : x ∈ E) (hx' : D.edge x ∈ E) : HasFlow D E x.1 (D.edge x).1 := by
  refine ⟨D.arcFlow x, D.arcFlow_edge x, fun d hd => ?_, D.sum_arcFlow x⟩
  by_contra h
  have h1 : d ≠ x := fun e => h (e ▸ hx)
  have h2 : d ≠ D.edge x := fun e => h (e ▸ hx')
  simp [PD.arcFlow, h1, h2] at hd

/-- The crossings in `X` are known, and so are the arcs at their darts, but for the darts in the
lists `L`.  Each list belongs to one hole of the known part. -/
structure HasHoles (D : PD) (X : Set D.Crossing) (L : List (List D.Dart)) : Prop where
  /-- Every open dart is listed once. -/
  nodup : L.flatten.Nodup
  /-- The open darts belong to known crossings. -/
  fst_mem : ∀ d ∈ L.flatten, d.1 ∈ X
  /-- Darts that lead to unknown crossings are open. -/
  mem_flatten : ∀ d : D.Dart, d.1 ∈ X → (D.edge d).1 ∉ X → d ∈ L.flatten
  /-- The known arcs join the known crossings. -/
  flow : ∀ a ∈ X, ∀ b ∈ X, HasFlow D {d | d.1 ∈ X ∧ d ∉ L.flatten} a b
  /-- Neighbours round a hole have a region between them. -/
  chain : ∀ l ∈ L, (l : Cycle D.Dart).Chain fun a b => D.nextCorner.SameCycle (D.edge a) b
  /-- What lies in a hole is joined to the open darts of this hole only. -/
  hole : ∀ l ∈ L, ∃ T : Set D.Dart, (∀ d ∈ T, D.edge d ∈ T) ∧ (∀ d ∈ T, d.1 ∉ X → D.rot d ∈ T) ∧
    ∀ d : D.Dart, d.1 ∈ X → (d ∈ T ↔ d ∈ l)

/-- The order of the holes does not matter. -/
theorem HasHoles.perm {L' : List (List D.Dart)} (h : HasHoles D X L) (hL : L.Perm L') :
    HasHoles D X L' := by
  have h1 : ∀ d, d ∈ L'.flatten ↔ d ∈ L.flatten := fun d => hL.flatten.mem_iff.symm
  refine ⟨hL.flatten.nodup_iff.1 h.nodup, fun d hd => h.fst_mem d ((h1 d).1 hd),
    fun d hd hd' => (h1 d).2 (h.mem_flatten d hd hd'), fun a ha b hb =>
      (h.flow a ha b hb).mono fun d hd => ⟨hd.1, fun hd' => hd.2 ((h1 d).1 hd')⟩,
    fun l hl => h.chain l (hL.mem_iff.2 hl), fun l hl => h.hole l (hL.mem_iff.2 hl)⟩

/-- The open darts round a hole may be read from any of them. -/
theorem HasHoles.of_isRotated {l' : List D.Dart} (h : HasHoles D X (l :: L)) (hl : l ~r l') :
    HasHoles D X (l' :: L) := by
  have h1 : ∀ d, d ∈ (l' :: L).flatten ↔ d ∈ (l :: L).flatten := fun d => by
    simp [hl.mem_iff]
  refine ⟨((hl.perm.append_right L.flatten).nodup_iff).1 h.nodup,
    fun d hd => h.fst_mem d ((h1 d).1 hd), fun d hd hd' => (h1 d).2 (h.mem_flatten d hd hd'),
    fun a ha b hb => (h.flow a ha b hb).mono fun d hd => ⟨hd.1, fun hd' => hd.2 ((h1 d).1 hd')⟩,
    fun m hm => ?_, fun m hm => ?_⟩
  · rcases List.mem_cons.1 hm with rfl | hm
    · rw [← Cycle.coe_eq_coe.2 hl]
      exact h.chain l List.mem_cons_self
    · exact h.chain m (List.mem_cons_of_mem _ hm)
  · rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨T, h2, h3, h4⟩ := h.hole l List.mem_cons_self
      exact ⟨T, h2, h3, fun d hd => by rw [h4 d hd, hl.mem_iff]⟩
    · exact h.hole m (List.mem_cons_of_mem _ hm)

/-- **An open dart leads to a new crossing.**  The other darts of the new crossing take the place of
the open dart. -/
protected theorem HasHoles.insert (h : HasHoles D X ((x :: t) :: L)) {i : ZMod 4}
    (hx : D.edge x = (c, i)) (hc : c ∉ X) :
    HasHoles D (insert c X) (((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: t) :: L) := by
  have hx' : D.edge (c, i) = x := by rw [← hx, D.edge_edge]
  have hxX : x.1 ∈ X := h.fst_mem x (by simp)
  have hne : ∀ d ∈ ((x :: t) :: L).flatten, d.1 ≠ c := fun d hd e => hc (e ▸ h.fst_mem d hd)
  have hnd := h.nodup
  rw [List.flatten_cons, List.cons_append, List.nodup_cons] at hnd
  have key : ∀ i j : ZMod 4, j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ↔ j ≠ i := by decide
  have hfl : ∀ d, d ∈ (((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: t) :: L).flatten ↔
      d.1 = c ∧ d.2 ≠ i ∨ d ≠ x ∧ d ∈ ((x :: t) :: L).flatten := by
    rintro ⟨a, j⟩
    have h1 : (a, j) ∈ t ++ L.flatten → (a, j) ≠ x := fun h2 h3 => hnd.1 (h3 ▸ h2)
    simp only [List.flatten_cons, List.cons_append, List.mem_cons, Prod.mk.injEq, ← key]
    tauto
  have hflow : ∀ a ∈ insert c X, HasFlow D {d | d.1 ∈ insert c X ∧
      d ∉ (((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: t) :: L).flatten} a x.1 := by
    rintro a (rfl | ha)
    · refine HasFlow.symm ?_
      have h1 := hasFlow_of_mem (D := D) (x := x) (E := {d | d.1 ∈ insert a X ∧
        d ∉ (((a, i + 1) :: (a, i + 2) :: (a, i + 3) :: t) :: L).flatten})
        ⟨Or.inr hxX, fun h1 => ?_⟩ ⟨by rw [hx]; exact Or.inl rfl, fun h1 => ?_⟩
      · rwa [hx] at h1
      · rcases (hfl x).1 h1 with h2 | h2
        · exact hc (h2.1 ▸ hxX)
        · exact h2.1 rfl
      · rw [hx, hfl] at h1
        rcases h1 with h2 | h2
        · exact h2.2 rfl
        · exact hne _ h2.2 rfl
    · refine (h.flow a ha x.1 hxX).mono fun d hd => ⟨Or.inr hd.1, fun h1 => ?_⟩
      rcases (hfl d).1 h1 with h2 | h2
      · exact hc (h2.1 ▸ hd.1)
      · exact hd.2 h2.2
  refine ⟨?_, fun d hd => ?_, fun d hd hd' => ?_, fun a ha b hb => (hflow a ha).trans
    (hflow b hb).symm, fun l hl => ?_, fun l hl => ?_⟩
  · have h1 : ∀ j, (c, j) ∉ t ++ L.flatten := fun j hj =>
      hne (c, j) (by simpa using Or.inr (List.mem_append.1 hj)) rfl
    have h2 : ∀ i : ZMod 4, i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 2 ≠ i + 3 := by decide
    simp only [List.flatten_cons, List.cons_append, List.nodup_cons, List.mem_cons, Prod.mk.injEq,
      true_and, h1, or_false, not_or]
    exact ⟨⟨(h2 i).1, (h2 i).2.1⟩, (h2 i).2.2, not_false, hnd.2⟩
  · rcases (hfl d).1 hd with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr (h.fst_mem d h1.2)
  · rw [hfl]
    rcases hd with hd | hd
    · refine Or.inl ⟨hd, fun h1 => hd' (Or.inr ?_)⟩
      rwa [show d = (c, i) from Prod.ext hd h1, hx']
    · exact Or.inr ⟨fun h1 => hd' (Or.inl (by rw [h1, hx])),
        h.mem_flatten d hd fun h1 => hd' (Or.inr h1)⟩
  · rcases List.mem_cons.1 hl with rfl | hl
    · have h1 := h.chain _ List.mem_cons_self
      rw [Cycle.chain_coe_cons] at h1 ⊢
      have h2 : ∀ i : ZMod 4, i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 1 = i := by decide
      have h3 := D.sameCycle_edge_rot (c, i + 1)
      have h4 := D.sameCycle_edge_rot (c, i + 2)
      have h5 := D.sameCycle_edge_rot (c, i + 3)
      have h6 := D.sameCycle_edge_rot (c, i)
      rw [PD.rot, (h2 i).1] at h3
      rw [PD.rot, (h2 i).2.1] at h4
      rw [PD.rot, (h2 i).2.2, ← hx] at h5
      rw [hx'] at h6
      exact List.isChain_cons_cons.2 ⟨h3, List.isChain_cons_cons.2 ⟨h4,
        h1.replace_ends (fun q hq => h5.trans hq) fun p hp => hp.trans h6⟩⟩
    · exact h.chain l (List.mem_cons_of_mem _ hl)
  · rcases List.mem_cons.1 hl with rfl | hl
    · obtain ⟨T, h1, h2, h3⟩ := h.hole _ List.mem_cons_self
      have h4 : ∀ j, (c, j) ∈ T := by
        have h5 : (c, i) ∈ T := hx ▸ h1 x ((h3 x hxX).2 List.mem_cons_self)
        have h6 := h2 _ h5 hc
        have h7 := h2 _ h6 hc
        have h8 := h2 _ h7 hc
        have h9 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by
          decide
        intro j
        rcases h9 i j with rfl | rfl | rfl | rfl
        exacts [h5, h6, h7, h8]
      refine ⟨T \ {x, (c, i)}, fun d hd => ⟨h1 d hd.1, ?_⟩, fun d hd hd' => ⟨h2 d hd.1 fun h5 =>
        hd' (Or.inr h5), ?_⟩, fun d hd => ?_⟩
      · rintro (h5 | h5)
        · exact hd.2 (Or.inr (by rw [← D.edge_edge d, h5, hx]; rfl))
        · exact hd.2 (Or.inl (by rw [← D.edge_edge d, h5, hx']))
      · rintro (h5 | h5)
        · exact hd' (Or.inr (by rw [← h5] at hxX; exact hxX))
        · exact hd' (Or.inl (congrArg Prod.fst h5))
      · obtain ⟨a, j⟩ := d
        rcases eq_or_ne a c with rfl | ha
        · have h5 : (a, j) ∉ t := fun h5 => hne (a, j) (by simp [h5]) rfl
          have h6 : (a, j) ≠ x := fun h6 => hc (h6 ▸ hxX : (a, j).1 ∈ X)
          simp only [Set.mem_sdiff, h4, true_and, Set.mem_insert_iff, h6, false_or,
            Set.mem_singleton_iff, Prod.mk.injEq, List.mem_cons, h5, or_false, key]
        · have h5 : (a, j) ∈ t → (a, j) ≠ x := fun h2 h3 => hnd.1 (h3 ▸ List.mem_append_left _ h2)
          simp only [Set.mem_sdiff, h3 (a, j) (hd.resolve_left ha), Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq, List.mem_cons, ha, false_and, or_false, false_or]
          tauto
    · obtain ⟨T, h1, h2, h3⟩ := h.hole l (List.mem_cons_of_mem _ hl)
      refine ⟨T, h1, fun d hd hd' => h2 d hd fun h4 => hd' (Or.inr h4), fun d hd => ?_⟩
      rcases hd with hd | hd
      · refine ⟨fun h4 => ?_, fun h4 => ?_⟩
        · exfalso
          have h5 : (c, i) ∈ T := by
            obtain ⟨a, j⟩ := d
            obtain rfl : a = c := hd
            have h6 := h2 _ h4 hc
            have h7 := h2 _ h6 hc
            have h8 := h2 _ h7 hc
            have h9 : ∀ i j : ZMod 4, i = j ∨ i = j + 1 ∨ i = j + 1 + 1 ∨ i = j + 1 + 1 + 1 := by
              decide
            rcases h9 i j with rfl | h9 | h9 | h9
            · exact h4
            all_goals rw [h9]
            exacts [h6, h7, h8]
          have h6 := (h3 x hxX).1 (hx' ▸ h1 _ h5)
          exact hnd.1 (List.mem_append_right _ (List.mem_flatten_of_mem hl h6))
        · exact absurd hd (hne d (List.mem_flatten_of_mem (List.mem_cons_of_mem _ hl) h4))
      · exact h3 d hd

/-- If the two ends of a part of the boundary of a hole belong to one arc, then this part is the
boundary of a hole of its own. -/
theorem chain_of_isChain {y : D.Dart} (hxy : D.edge x = y)
    (h : (x :: (l ++ [y])).IsChain fun a b => D.nextCorner.SameCycle (D.edge a) b) :
    (l : Cycle D.Dart).Chain fun a b => D.nextCorner.SameCycle (D.edge a) b := by
  cases l with
  | nil => exact Cycle.Chain.nil _
  | cons a l =>
    rw [List.cons_append, List.isChain_cons_cons] at h
    rw [Cycle.chain_coe_cons]
    exact h.2.replace_ends (fun q hq => hq) fun p hp => hp.trans (hxy ▸ h.1)

/-- A function on the regions that does not change across some neighbouring open darts is constant
along them. -/
theorem eq_of_isChain {g : D.Dart → ℚ} (hg : ∀ d, g (D.nextCorner d) = g d)
    (h : (x :: l).IsChain fun a b => D.nextCorner.SameCycle (D.edge a) b)
    (hl : ∀ d ∈ l, g (D.edge d) = g d) : ∀ d ∈ l, g d = g (D.edge x) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.isChain_cons_cons] at h
    have h1 : g a = g (D.edge x) :=
      CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := g) hg h.1.symm
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h1
    · rw [ih h.2 (fun d hd => hl d (List.mem_cons_of_mem _ hd)) d hd, hl a List.mem_cons_self, h1]

/-- **An open dart leads to another open dart** of the same hole, and the hole falls into two
holes. -/
theorem HasHoles.exists_split (h : HasHoles D X ((x :: t) :: L)) (hx : (D.edge x).1 ∈ X) :
    ∃ A B, t = A ++ D.edge x :: B ∧ HasHoles D X (A :: B :: L) := by
  obtain ⟨T, hT1, hT2, hT3⟩ := h.hole _ List.mem_cons_self
  have hxm : x ∈ ((x :: t) :: L).flatten := by simp
  have hxX := h.fst_mem x hxm
  have hy : D.edge x ∈ t := by
    have h1 := (hT3 _ hx).1 (hT1 x ((hT3 x hxX).2 List.mem_cons_self))
    exact (List.mem_cons.1 h1).resolve_left (D.edge_ne x)
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  refine ⟨A, B, rfl, ?_⟩
  -- a closed curve runs through the arc and known arcs
  obtain ⟨z, hz1, hz2, hz3⟩ := h.flow _ hx _ hxX
  obtain ⟨g, hg, hg'⟩ : ∃ g : D.Dart → ℚ, (∀ d, g (D.nextCorner d) = g d) ∧
      ∀ d, ((z + D.arcFlow x) d : ℚ) = g d - g (D.edge d) := exists_flow_potential D.edge
    D.edge_edge D.edge_ne ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) (z + D.arcFlow x)
    (fun d => by rw [Pi.add_apply, Pi.add_apply, hz1, D.arcFlow_edge, neg_add]) fun c => by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hz3, D.sum_arcFlow]
      ring
  have hgx : g x = g (D.edge x) + 1 := by
    have h1 : z x = 0 := by_contra fun h1 => (hz2 x h1).2 hxm
    have h2 := hg' x
    rw [Pi.add_apply, h1, PD.arcFlow, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (D.edge_ne x).symm] at h2
    push_cast at h2
    linarith
  have hgT : ∀ d ∈ T, d ≠ x → d ≠ D.edge x → g (D.edge d) = g d := by
    intro d hd h1 h2
    have h3 : z d = 0 := by
      by_contra h3
      have h4 := hz2 d h3
      exact h4.2 (List.mem_flatten_of_mem List.mem_cons_self ((hT3 d h4.1).1 hd))
    have h4 := hg' d
    rw [Pi.add_apply, h3, PD.arcFlow, Pi.sub_apply, Pi.single_eq_of_ne h1,
      Pi.single_eq_of_ne h2] at h4
    push_cast at h4
    linarith
  have hnd := h.nodup
  have hfl : ∀ d, d ∈ ((x :: (A ++ D.edge x :: B)) :: L).flatten ↔
      d = x ∨ d = D.edge x ∨ d ∈ (A :: B :: L).flatten := fun d => by
    simp only [List.flatten_cons, List.mem_append, List.mem_cons]
    tauto
  have hsub : ∀ {m}, m ∈ A :: B :: L → ∀ d ∈ m, d ≠ x ∧ d ≠ D.edge x := by
    intro m hm d hd
    have h1 : d ∈ (A :: B :: L).flatten := List.mem_flatten_of_mem hm hd
    rw [List.flatten_cons, List.cons_append, List.nodup_cons, List.append_assoc,
      List.cons_append, List.nodup_middle, List.nodup_cons] at hnd
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine hnd.1 ?_
      simp only [List.flatten_cons, List.mem_append, List.mem_cons] at h1 ⊢
      tauto
    · rintro rfl
      refine hnd.2.1 ?_
      simpa only [List.flatten_cons, List.mem_append] using h1
  have hch := h.chain _ List.mem_cons_self
  rw [Cycle.chain_coe_cons, List.append_assoc, List.cons_append, ← List.cons_append,
    List.isChain_split] at hch
  have hmemT : ∀ d, d ∈ A ∨ d ∈ B → d ∈ T := fun d hd => by
    have h1 : d ∈ x :: (A ++ D.edge x :: B) := by
      simp only [List.mem_append, List.mem_cons]
      tauto
    exact (hT3 d (h.fst_mem d (List.mem_flatten_of_mem List.mem_cons_self h1))).2 h1
  have hA : ∀ d ∈ A, g d = g (D.edge x) := eq_of_isChain hg
    (hch.1.left_of_append (l₁ := x :: A)) fun d hd => hgT d (hmemT d (Or.inl hd))
      (hsub List.mem_cons_self d hd).1 (hsub List.mem_cons_self d hd).2
  have hB : ∀ d ∈ B, g d = g x := by
    have h1 := eq_of_isChain hg (hch.2.left_of_append (l₁ := D.edge x :: B)) fun d hd =>
      hgT d (hmemT d (Or.inr hd)) (hsub (List.mem_cons_of_mem _ List.mem_cons_self) d hd).1
        (hsub (List.mem_cons_of_mem _ List.mem_cons_self) d hd).2
    rwa [D.edge_edge] at h1
  -- the hole on one side of the curve
  have key : ∀ (v : ℚ) (m : List D.Dart), m ∈ A :: B :: L → (∀ d ∈ m, g d = v ∧ d ∈ T) →
      (∀ d : D.Dart, d ∈ A ∨ d ∈ B → g d = v → d ∈ m) →
      ∃ T : Set D.Dart, (∀ d ∈ T, D.edge d ∈ T) ∧ (∀ d ∈ T, d.1 ∉ X → D.rot d ∈ T) ∧
        ∀ d : D.Dart, d.1 ∈ X → (d ∈ T ↔ d ∈ m) := by
    intro v m hm h1 h2
    refine ⟨{d | d ∈ T ∧ d ≠ x ∧ d ≠ D.edge x ∧ g d = v}, ?_, ?_, fun d hd => ⟨?_, fun h3 =>
      ⟨(h1 d h3).2, (hsub hm d h3).1, (hsub hm d h3).2, (h1 d h3).1⟩⟩⟩
    · rintro d ⟨h3, h4, h5, h6⟩
      exact ⟨hT1 d h3, fun h7 => h5 (by rw [← h7, D.edge_edge]), fun h7 => h4 (by
        rw [← D.edge_edge d, h7, D.edge_edge]), by rw [hgT d h3 h4 h5, h6]⟩
    · rintro d ⟨h3, h4, h5, h6⟩ hd
      refine ⟨hT2 d h3 hd, fun h7 => hd (h7 ▸ hxX : (D.rot d).1 ∈ X),
        fun h7 => hd (h7 ▸ hx : (D.rot d).1 ∈ X), ?_⟩
      rw [← PD.nextCorner_edge, hg, hgT d h3 h4 h5, h6]
    · rintro ⟨h3, h4, h5, h6⟩
      refine h2 d ?_ h6
      have h7 := (hT3 d hd).1 h3
      simp only [List.mem_append, List.mem_cons] at h7
      tauto
  refine ⟨?_, fun d hd => h.fst_mem d ((hfl d).2 (Or.inr (Or.inr hd))), fun d hd hd' => ?_,
    fun a ha b hb => (h.flow a ha b hb).mono fun d hd => ⟨hd.1, fun h1 =>
      hd.2 ((hfl d).2 (Or.inr (Or.inr h1)))⟩, fun m hm => ?_, fun m hm => ?_⟩
  · rw [List.flatten_cons, List.cons_append, List.append_assoc] at hnd
    exact hnd.sublist (List.Sublist.cons _ ((List.Sublist.refl A).append
      (List.sublist_cons_self _ _)))
  · refine (((hfl d).1 (h.mem_flatten d hd hd')).resolve_left fun h1 => hd' (h1 ▸ hx)).resolve_left
      fun h1 => hd' ?_
    rwa [h1, D.edge_edge]
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact chain_of_isChain rfl hch.1
    rcases List.mem_cons.1 hm with rfl | hm
    · exact chain_of_isChain (D.edge_edge x) hch.2
    · exact h.chain m (List.mem_cons_of_mem _ hm)
  · rcases List.mem_cons.1 hm with rfl | hm
    · refine key _ m List.mem_cons_self (fun d hd => ⟨hA d hd, hmemT d (Or.inl hd)⟩) fun d hd h1 =>
        hd.resolve_right fun h2 => ?_
      have h3 := hB d h2
      linarith
    rcases List.mem_cons.1 hm with rfl | hm
    · refine key _ m (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun d hd => ⟨hB d hd, hmemT d (Or.inr hd)⟩) fun d hd h1 => hd.resolve_left fun h2 => ?_
      have h3 := hA d h2
      linarith
    · exact h.hole m (List.mem_cons_of_mem _ hm)

/-- The number of open darts round a hole is even. -/
theorem HasHoles.even_length (h : HasHoles D X (l :: L)) : Even l.length := by
  classical
  obtain ⟨T, h1, h2, h3⟩ := h.hole l List.mem_cons_self
  have hl : l.toFinset = Finset.univ.filter fun d : D.Dart => d ∈ T ∧ d.1 ∈ X := by
    ext d
    have h4 : d ∈ l → d.1 ∈ X := fun h4 =>
      h.fst_mem d (List.mem_flatten_of_mem List.mem_cons_self h4)
    have h5 := h3 d
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have key : ∀ (s : Finset D.Dart) (g : D.Dart → D.Dart), (∀ d ∈ s, g d ∈ s) →
      (∀ d, g (g d) = d) → (∀ d, g d ≠ d) → Even s.card := by
    intro s g hg hgg hne
    have h := Finset.sum_involution (s := s) (f := fun _ => (1 : ZMod 2)) (fun a _ => g a)
      (fun a ha => by decide) (fun a ha _ => hne a) hg (fun a _ => hgg a)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact (ZMod.natCast_eq_zero_iff_even).1 h
  have h4 := key (Finset.univ.filter (· ∈ T)) D.edge (fun d hd => by
    simpa using h1 d (by simpa using hd)) D.edge_edge D.edge_ne
  have h5 := key (Finset.univ.filter fun d : D.Dart => d ∈ T ∧ d.1 ∉ X) D.opp (fun d hd => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    have h6 := h2 _ (h2 d hd.1 hd.2) hd.2
    rw [PD.rot, PD.rot, add_assoc] at h6
    exact ⟨h6, hd.2⟩)
    (fun d => Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) d.2))
    (fun d h => (by decide : ∀ i : ZMod 4, i + 2 ≠ i) d.2 (congrArg Prod.snd h))
  have h6 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· ∈ T))
    fun d : D.Dart => d.1 ∈ X
  rw [Finset.filter_filter, Finset.filter_filter, ← hl, List.toFinset_card_of_nodup] at h6
  · rw [← h6] at h4
    exact (Nat.even_add.1 h4).2 h5
  · exact h.nodup.sublist (List.sublist_append_left _ _)

/-- A hole without open darts is none. -/
theorem HasHoles.of_nil_cons (h : HasHoles D X ([] :: L)) : HasHoles D X L :=
  ⟨h.nodup, h.fst_mem, h.mem_flatten, h.flow, fun l hl => h.chain l (List.mem_cons_of_mem _ hl),
    fun l hl => h.hole l (List.mem_cons_of_mem _ hl)⟩

/-- If no dart is open, then all crossings are known. -/
theorem HasHoles.mem_of_flatten_eq_nil (h : HasHoles D X L) (hL : L.flatten = [])
    (hD : D.numPieces ≤ 1) (hX : X.Nonempty) (c : D.Crossing) : c ∈ X := by
  obtain ⟨a, ha⟩ := hX
  refine PD.mem_of_closed_of_numPieces_le_one hD (fun c hc i => ?_) ha c
  by_contra hi
  simpa [hL] using h.mem_flatten (c, i) hc hi

/-- **A hole is filled.**  The crossings in it are added to the known part.  Darts that lead out of
them lead to open darts round the hole. -/
theorem HasHoles.fill (h : HasHoles D X (l :: L)) (hD : D.numPieces ≤ 1) (hX : X.Nonempty) :
    ∃ C : Set D.Crossing, Disjoint X C ∧ HasHoles D (X ∪ C) L ∧
      (∀ d : D.Dart, d.1 ∈ C → (D.edge d).1 ∉ C → D.edge d ∈ l) ∧
      ∀ d ∈ l, (D.edge d).1 ∉ C → D.edge d ∈ l := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨T, hT1, hT2, hT3⟩ := h.hole l List.mem_cons_self
  set C : Set D.Crossing := {c | c ∉ X ∧ (c, 0) ∈ T} with hC
  have hrot : ∀ d ∈ T, d.1 ∉ X → ∀ j, (d.1, j) ∈ T := by
    intro d hd hd' j
    have h6 := hT2 _ hd hd'
    have h7 := hT2 _ h6 hd'
    have h8 := hT2 _ h7 hd'
    have h9 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by decide
    rcases h9 d.2 j with rfl | rfl | rfl | rfl
    exacts [hd, h6, h7, h8]
  have hCT : ∀ d : D.Dart, d.1 ∉ X → (d.1 ∈ C ↔ d ∈ T) := fun d hd =>
    ⟨fun h1 => hrot _ h1.2 hd d.2, fun h1 => ⟨hd, hrot d h1 hd 0⟩⟩
  have hout : ∀ d ∈ T, (D.edge d).1 ∉ C → D.edge d ∈ l := by
    intro d hd hd'
    have h1 : (D.edge d).1 ∈ X := by
      by_contra h1
      exact hd' ((hCT _ h1).2 (hT1 d hd))
    exact (hT3 _ h1).1 (hT1 d hd)
  have hlX : ∀ d ∈ l, d.1 ∈ X := fun d hd =>
    h.fst_mem d (List.mem_flatten_of_mem List.mem_cons_self hd)
  have hnd := h.nodup
  rw [List.flatten_cons, List.nodup_append'] at hnd
  refine ⟨C, Set.disjoint_left.2 fun c hc hc' => hc'.1 hc, ⟨hnd.2.1, fun d hd => Or.inl
    (h.fst_mem d (List.mem_append_right _ hd)), fun d hd hd' => ?_, ?_, fun m hm =>
      h.chain m (List.mem_cons_of_mem _ hm), fun m hm => ?_⟩,
    fun d hd hd' => hout d ((hCT d hd.1).1 hd) hd',
    fun d hd hd' => hout d ((hT3 d (hlX d hd)).2 hd) hd'⟩
  · have h1 : d ∉ T := fun h1 => hd' ((em ((D.edge d).1 ∈ X)).imp_right fun h2 =>
      (hCT _ h2).2 (hT1 d h1))
    have h2 : d.1 ∈ X := hd.resolve_right fun h2 => h1 ((hCT d h2.1).1 h2)
    refine (List.mem_append.1 (h.mem_flatten d h2 fun h3 => hd' (Or.inl h3))).resolve_left
      fun h3 => h1 ((hT3 d h2).2 h3)
  · set F : Set D.Dart := {d | d.1 ∈ X ∪ C ∧ d ∉ L.flatten}
    have key : ∀ a ∈ X ∪ C, HasFlow D F a x₀ := by
      have hXflow : ∀ a ∈ X, HasFlow D F a x₀ := fun a ha =>
        (h.flow a ha x₀ hx₀).mono fun d hd => ⟨Or.inl hd.1, fun h1 =>
          hd.2 (List.mem_append_right _ h1)⟩
      rintro a (ha | ha)
      · exact hXflow a ha
      by_contra hcon
      refine (PD.mem_of_closed_of_numPieces_le_one hD (S := {c | c ∈ C ∧ ¬ HasFlow D F c x₀})
        (fun c hc i => ?_) ⟨ha, hcon⟩ x₀).1.1 hx₀
      have h1 : (c, i) ∈ T := (hCT (c, i) hc.1.1).1 hc.1
      have h2 : (D.edge (c, i)).1 ∈ X ∪ C := (em ((D.edge (c, i)).1 ∈ X)).imp_right fun h2 =>
        (hCT _ h2).2 (hT1 _ h1)
      have h3 : (c, i) ∈ F := ⟨Or.inr hc.1, fun h4 =>
        hc.1.1 (h.fst_mem (c, i) (List.mem_append_right _ h4))⟩
      have h4 : D.edge (c, i) ∈ F := ⟨h2, fun h4 => hnd.2.2 ((hT3 _ (h.fst_mem _
        (List.mem_append_right _ h4))).1 (hT1 _ h1)) h4⟩
      have h5 : ¬ HasFlow D F (D.edge (c, i)).1 x₀ := fun h5 =>
        hc.2 ((hasFlow_of_mem h3 h4).trans h5)
      exact ⟨h2.resolve_left fun h6 => h5 (hXflow _ h6), h5⟩
    exact fun a ha b hb => (key a ha).trans (key b hb).symm
  · obtain ⟨S, h1, h2, h3⟩ := h.hole m (List.mem_cons_of_mem _ hm)
    refine ⟨{d | d ∈ S ∧ d.1 ∉ C}, fun d hd => ⟨h1 d hd.1, fun h4 => ?_⟩, fun d hd hd' =>
      ⟨h2 d hd.1 fun h4 => hd' (Or.inl h4), hd.2⟩, fun d hd => ?_⟩
    · have h5 : d ∈ T := by
        rw [← D.edge_edge d]
        exact hT1 _ ((hCT _ h4.1).1 h4)
      have h6 : d.1 ∈ X := by_contra fun h6 => hd.2 ((hCT d h6).2 h5)
      exact hnd.2.2 ((hT3 d h6).1 h5) (List.mem_flatten_of_mem hm ((h3 d h6).1 hd.1))
    · by_cases h4 : d.1 ∈ X
      · exact ⟨fun h5 => (h3 d h4).1 h5.1, fun h5 => ⟨(h3 d h4).2 h5, fun h6 => h6.1 h4⟩⟩
      · exact ⟨fun h5 => absurd (hd.resolve_left h4) h5.2, fun h5 => absurd (h.fst_mem d
          (List.mem_append_right _ (List.mem_flatten_of_mem hm h5))) h4⟩

/-- A connected part of a diagram with a rim has one hole. -/
theorem hasHoles_of_isRim (hX : ((SimpleGraph.fromRel D.Adj).induce X).Preconnected)
    (hl : D.IsRim X l) : HasHoles D X [l] := by
  have h0 : [l].flatten = l := by simp
  refine ⟨by rw [h0]; exact hl.nodup, fun d hd => ((hl.mem_iff d).1 (h0 ▸ hd)).1,
    fun d hd hd' => by rw [h0]; exact (hl.mem_iff d).2 ⟨hd, hd'⟩, fun a ha b hb => ?_,
    fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨z, h1, h2, h3⟩ := PD.exists_flow_of_preconnected hX ha hb
    exact ⟨z, h1, fun d hd => ⟨(h2 d hd).1, fun h4 => ((hl.mem_iff d).1 (h0 ▸ h4)).2 (h2 d hd).2⟩,
      h3⟩
  · rw [List.mem_singleton.1 hm]
    exact hl.chain
  · rw [List.mem_singleton.1 hm]
    refine ⟨{d | d.1 ∈ X → d ∈ l}, fun d hd h1 => (hl.mem_iff _).2 ⟨h1, fun h2 => ?_⟩,
      fun d _ hd' h1 => absurd h1 hd', fun d hd => ⟨fun h1 => h1 hd, fun h1 _ => h1⟩⟩
    rw [D.edge_edge] at h2
    exact ((hl.mem_iff d).1 (hd h2)).2 h1

end RefinedNotions
