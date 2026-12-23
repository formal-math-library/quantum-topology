import Canon.Jacobi.Union
import Canon.Lemmas.Jacobi.KeepPlain
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Graphs with named legs, placed on the sites of a skeleton

A placing lists named legs at the sites.  It turns a class of graphs with these legs into a class
of diagrams on the sites, a graph with a component without legs going to zero.  Sharing the legs
of one site with another moves some of them, in their order, to the front of the other site.

## Main definitions

* `SkeinStructure.NullType.Placing`: the lists of named legs at the sites.
* `SkeinStructure.NullType.Placing.classOn`: the class of a graph placed on the sites.
* `SkeinStructure.NullType.Placing.share`: the placing after some legs have moved.

## Main results

* `SkeinStructure.NullType.Placing.classOn_sub_classOn_swap`: STU for placed graphs.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi

/-- Named legs listed at the sites, each leg once. -/
structure Placing (S L : Type) where
  /-- The legs at each site, in order. -/
  legs : S → List L
  legs_nodup : ∀ s, (legs s).Nodup
  legs_disjoint : ∀ s t, s ≠ t → (legs s).Disjoint (legs t)
  legs_cover : ∀ l, ∃ s, l ∈ legs s

namespace Placing

variable {S L M : Type}

/-- A placing is given by its lists. -/
@[ext]
theorem ext {p q : Placing S L} (h : ∀ s, p.legs s = q.legs s) : p = q := by
  cases p; cases q
  obtain rfl : _ = _ := funext h
  rfl

/-- The legs placed at one site, in their order. -/
def kept (p : Placing S L) (x : S) : Placing Unit {l : L // l ∈ p.legs x} where
  legs _ := (p.legs x).attach
  legs_nodup _ := (p.legs_nodup x).attach
  legs_disjoint _ _ h := absurd (Subsingleton.elim _ _) h
  legs_cover l := ⟨(), List.mem_attach _ l⟩

/-- The placing carried along a bijection of the names. -/
def map (p : Placing S L) (e : L ≃ M) : Placing S M where
  legs s := (p.legs s).map e
  legs_nodup s := (p.legs_nodup s).map e.injective
  legs_disjoint s t h := List.disjoint_map e.injective (p.legs_disjoint s t h)
  legs_cover l := (p.legs_cover (e.symm l)).imp fun _ hs => List.mem_map.2 ⟨_, hs, by simp⟩

/-- The placing of the legs that remain when the leg `y` is merged into another. -/
def fuse [DecidableEq L] (p : Placing S L) (y : L) : Placing S {l : L // l ≠ y} where
  legs s := (p.legs s).filterMap fun l => if h : l ≠ y then some ⟨l, h⟩ else none
  legs_nodup s := by
    refine (p.legs_nodup s).filterMap fun a a' b hb hb' => ?_
    simp only [Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at hb hb'
    obtain ⟨_, rfl⟩ := hb
    exact (congrArg Subtype.val hb'.2).symm
  legs_disjoint s t h l hs ht := by
    simp only [List.mem_filterMap, Option.dite_none_right_eq_some, Option.some.injEq] at hs ht
    obtain ⟨a, ha, _, rfl⟩ := hs
    obtain ⟨b, hb, _, hba⟩ := ht
    have e : b = a := congrArg Subtype.val hba
    exact p.legs_disjoint s t h ha (e ▸ hb)
  legs_cover l := (p.legs_cover l.1).imp fun _ hs =>
    List.mem_filterMap.2 ⟨l.1, hs, by simp [l.2]⟩

/-- The legs that remain at a site, under their old names. -/
theorem map_val_fuse_legs [DecidableEq L] (p : Placing S L) (y : L) (s : S) :
    ((p.fuse y).legs s).map Subtype.val = (p.legs s).filter (· ≠ y) := by
  change ((p.legs s).filterMap _).map _ = _
  rw [List.map_filterMap, ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun a _ => ?_
  by_cases h : a = y <;> simp [h, Option.guard]

section Share

variable [DecidableEq S] [DecidableEq L]

/-- The placing after the legs in `T` at the site `a` have moved, in their order, to the front of
the site `b`. -/
def share (p : Placing S L) {a b : S} (hab : a ≠ b) (T : Finset L) : Placing S L where
  legs s := if s = a then (p.legs a).filter (· ∉ T) else
    if s = b then (p.legs a).filter (· ∈ T) ++ p.legs b else p.legs s
  legs_nodup s := by
    split_ifs with h₁ h₂
    · exact (p.legs_nodup a).filter _
    · exact ((p.legs_nodup a).filter _).append (p.legs_nodup b)
        fun _ hx => p.legs_disjoint a b hab (List.mem_of_mem_filter hx)
    · exact p.legs_nodup s
  legs_disjoint s t h l hs ht := by
    have key : ∀ u, (l ∈ (if u = a then (p.legs a).filter (· ∉ T) else
        if u = b then (p.legs a).filter (· ∈ T) ++ p.legs b else p.legs u)) →
        (l ∈ p.legs a ∧ ((l ∉ T ∧ u = a) ∨ (l ∈ T ∧ u = b))) ∨ (u ≠ a ∧ l ∈ p.legs u) := by
      intro u hu
      split_ifs at hu with h₁ h₂
      · exact Or.inl ⟨List.mem_of_mem_filter hu,
          Or.inl ⟨by simpa using (List.mem_filter.1 hu).2, h₁⟩⟩
      · rcases List.mem_append.1 hu with hu | hu
        · exact Or.inl ⟨List.mem_of_mem_filter hu,
            Or.inr ⟨by simpa using (List.mem_filter.1 hu).2, h₂⟩⟩
        · exact Or.inr ⟨h₁, h₂ ▸ hu⟩
      · exact Or.inr ⟨h₁, hu⟩
    rcases key s hs with ⟨ha, hs'⟩ | ⟨hsa, hs'⟩ <;> rcases key t ht with ⟨ha', ht'⟩ | ⟨hta, ht'⟩
    · rcases hs' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases ht' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      exacts [h rfl, h1 h2, h2 h1, h rfl]
    · exact p.legs_disjoint a t hta.symm ha ht'
    · exact p.legs_disjoint a s hsa.symm ha' hs'
    · exact p.legs_disjoint s t h hs' ht'
  legs_cover l := by
    obtain ⟨s, hs⟩ := p.legs_cover l
    by_cases hsa : s = a
    · subst hsa
      by_cases hT : l ∈ T
      · exact ⟨b, by simp [hab.symm, hs, hT]⟩
      · exact ⟨s, by simp [hs, hT]⟩
    · by_cases hsb : s = b
      · subst hsb
        exact ⟨s, by simp [hsa, hs]⟩
      · exact ⟨s, by simp [hsa, hsb, hs]⟩

variable (p : Placing S L) {a b : S} (hab : a ≠ b)

/-- The legs that stay. -/
theorem share_legs_left (T : Finset L) :
    (p.share hab T).legs a = (p.legs a).filter (· ∉ T) :=
  if_pos rfl

/-- The legs at the site that receives. -/
theorem share_legs_right (T : Finset L) :
    (p.share hab T).legs b = (p.legs a).filter (· ∈ T) ++ p.legs b :=
  (if_neg hab.symm).trans (if_pos rfl)

/-- The other sites keep their legs. -/
theorem share_legs_of_ne (T : Finset L) {s : S} (ha : s ≠ a) (hb : s ≠ b) :
    (p.share hab T).legs s = p.legs s :=
  (if_neg ha).trans (if_neg hb)

/-- Moving nothing changes nothing. -/
theorem share_empty : p.share hab ∅ = p := by
  refine ext fun s => ?_
  rcases eq_or_ne s a with rfl | ha
  · simp [share_legs_left]
  rcases eq_or_ne s b with rfl | hb
  · simp [share_legs_right]
  · exact p.share_legs_of_ne hab ∅ ha hb

/-- Sharing commutes with renaming. -/
theorem map_share [DecidableEq M] (e : L ≃ M) (T : Finset L) :
    (p.share hab T).map e = (p.map e).share hab (T.map e.toEmbedding) := by
  have hf : ∀ (q : L → Prop) (q' : M → Prop) [DecidablePred q] [DecidablePred q'],
      (∀ x, q' (e x) ↔ q x) →
        ((p.legs a).filter fun x => q x).map e = ((p.legs a).map e).filter fun x => q' x := by
    intro q q' _ _ h
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x _ => by simp [h x])
  refine ext fun s => ?_
  rcases eq_or_ne s a with rfl | ha
  · rw [share_legs_left]
    change List.map e ((p.share hab T).legs s) = _
    rw [share_legs_left]
    exact hf (· ∉ T) (· ∉ T.map e.toEmbedding) fun x => by simp
  rcases eq_or_ne s b with rfl | hb
  · rw [share_legs_right]
    change List.map e ((p.share hab T).legs s) = _
    rw [share_legs_right, List.map_append,
      hf (· ∈ T) (· ∈ T.map e.toEmbedding) fun x => by simp]
    rfl
  · rw [share_legs_of_ne _ _ _ ha hb]
    change List.map e ((p.share hab T).legs s) = _
    rw [share_legs_of_ne _ _ _ ha hb]
    rfl

/-- Sharing commutes with merging. -/
theorem fuse_share (y : L) (T : Finset L) :
    (p.share hab T).fuse y = (p.fuse y).share hab (T.subtype (· ≠ y)) := by
  refine ext fun s => List.map_injective_iff.2 Subtype.val_injective ?_
  rw [map_val_fuse_legs]
  have hf : ∀ (q : L → Prop) (q' : {l : L // l ≠ y} → Prop) [DecidablePred q] [DecidablePred q'],
      (∀ x : {l : L // l ≠ y}, q' x ↔ q x) →
      (((p.fuse y).legs a).filter fun x => q' x).map Subtype.val =
        ((p.legs a).filter (· ≠ y)).filter fun x => q x := by
    intro q q' _ _ h
    rw [← map_val_fuse_legs, List.filter_map]
    exact congrArg _ (List.filter_congr fun x _ => by simp [h x])
  rcases eq_or_ne s a with rfl | ha
  · rw [share_legs_left, share_legs_left, hf (· ∉ T) _ fun x => by simp, List.filter_comm]
  rcases eq_or_ne s b with rfl | hb
  · rw [share_legs_right, share_legs_right, List.map_append, hf (· ∈ T) _ fun x => by simp,
      map_val_fuse_legs, List.filter_append, List.filter_comm]
  · rw [share_legs_of_ne _ _ _ ha hb, share_legs_of_ne _ _ _ ha hb, map_val_fuse_legs]

end Share

section Graphs

variable [Fintype L] [DecidableEq L]

/-- A linked graph with the named legs, placed on the sites. -/
def diagram (p : Placing S L) {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V L)
    (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) : TangleDiagram S where
  V := V
  L := L
  graph := G
  legs := p.legs
  legs_nodup := p.legs_nodup
  legs_disjoint := p.legs_disjoint
  legs_cover := p.legs_cover
  linked_leg := h

variable (R : Type) [CommRing R] (κ : S → SiteKind) (p : Placing S L)

omit [Fintype L] [DecidableEq L] in
/-- Linkedness does not see the names of the vertices and of the legs. -/
theorem linked_leg_map_iff {V W : Type} (G : Diagram V L) (f : V ≃ W) (e : L ≃ M) :
    (∀ w, ∃ m, (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) e)).Linked
        (Sum.inl w) (Sum.inr m)) ↔ ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l) :=
  ⟨fun h v => let ⟨m, hm⟩ := h (f v)
    ⟨e.symm m, (Diagram.linked_map_sumCongr_iff G f e (Sum.inl v) (Sum.inr (e.symm m))).1
      (by simpa using hm)⟩,
  fun h w => let ⟨l, hl⟩ := h (f.symm w)
    ⟨e l, by simpa using Diagram.Linked.map_sumCongr f e hl⟩⟩

omit [Fintype L] [DecidableEq L] in
/-- Linkedness does not see the names of the vertices. -/
theorem linked_leg_relabel_iff {V W : Type} (G : Diagram V L) (f : V ≃ W) :
    (∀ w, ∃ l, (G.relabel f).Linked (Sum.inl w) (Sum.inr l)) ↔
      ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l) :=
  linked_leg_map_iff G f (Equiv.refl L)

open Classical in
/-- **The class of a graph with named legs placed on the sites**, zero when a component has no
leg. -/
def classOn : Space R L →ₗ[R] TangleSpace R κ :=
  Space.lift
    (fun n G => if h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l) then
      TangleSpace.of R κ (p.diagram G h) else 0)
    (fun n G f => by
      by_cases h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)
      · rw [dif_pos h, dif_pos ((linked_leg_relabel_iff G f).2 h)]
        refine TangleSpace.of_iso ⟨f, Equiv.refl L, rfl, fun s => ?_⟩
        change (κ s).SameLegs (p.legs s) ((p.legs s).map id)
        rw [List.map_id]
        cases κ s <;> first | rfl | exact List.IsRotated.refl _ | exact List.Perm.refl _
      · rw [dif_neg h, dif_neg fun h' => h ((linked_leg_relabel_iff G f).1 h')])
    (fun n G v i j hij => by
      have hc : ∀ {G : Diagram (Fin n) L}, (∀ u, ∃ l, G.Linked (Sum.inl u) (Sum.inr l)) →
          ∀ u, ∃ l, (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Linked
            (Sum.inl u) (Sum.inr l) :=
        fun h u => (h u).imp fun _ hl => hl.conj_swap_slots v i j
      by_cases h : ∀ u, ∃ l, G.Linked (Sum.inl u) (Sum.inr l)
      · rw [dif_pos h, dif_pos (hc h)]
        exact TangleSpace.of_swapSlots (p.diagram G h) v hij
      · rw [dif_neg h, dif_neg fun h' => h (by simpa [Diagram.conj_swap_swap] using hc h'),
          neg_zero])
    (fun n G v w hvw hG => by
      have hc : ∀ (j : Fin 3), j ≠ 0 →
          ((∀ u, ∃ l, G.Linked (Sum.inl u) (Sum.inr l)) ↔
          ∀ u, ∃ l, (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Linked
            (Sum.inl u) (Sum.inr l)) := by
        refine fun j hj => ⟨fun h u => (h u).imp fun _ hl =>
          hl.conj_swap_ihx (i := 2) hG (by decide) hj, fun h u => (h u).imp fun _ hl => ?_⟩
        have hG' : (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair
            (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
          simp [Diagram.conj, Equiv.swap_apply_of_ne_of_ne, hvw, hvw.symm, hj.symm, hG]
        simpa [Diagram.conj_swap_swap] using hl.conj_swap_ihx (i := 2) hG' (by decide) hj
      by_cases h : ∀ u, ∃ l, G.Linked (Sum.inl u) (Sum.inr l)
      · rw [dif_pos h, dif_pos ((hc 1 (by decide)).1 h), dif_pos ((hc 2 (by decide)).1 h)]
        exact TangleSpace.of_ihx (p.diagram G h) hG hvw
      · rw [dif_neg h, dif_neg fun h' => h ((hc 1 (by decide)).2 h'),
          dif_neg fun h' => h ((hc 2 (by decide)).2 h'), add_zero])

open Classical in
/-- The value on the class of a graph on any set of vertices. -/
theorem classOn_cls {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V L) :
    p.classOn R κ (G.cls R) = if h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l) then
      TangleSpace.of R κ (p.diagram G h) else 0 := by
  rw [Diagram.cls, classOn, Space.lift_of]
  set f := Fintype.equivFin V
  by_cases h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)
  · rw [dif_pos h, dif_pos ((linked_leg_relabel_iff G f).2 h)]
    refine TangleSpace.of_iso ⟨f, Equiv.refl L, rfl, fun s => ?_⟩
    change (κ s).SameLegs (p.legs s) ((p.legs s).map id)
    rw [List.map_id]
    cases κ s <;> first | rfl | exact List.IsRotated.refl _ | exact List.Perm.refl _
  · rw [dif_neg h, dif_neg fun h' => h ((linked_leg_relabel_iff G f).1 h')]

/-- The value on the class of a linked graph. -/
theorem classOn_cls_of_linked {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V L)
    (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) :
    p.classOn R κ (G.cls R) = TangleSpace.of R κ (p.diagram G h) := by
  classical
  rw [classOn_cls, dif_pos h]

/-- Renaming the legs of the graph and of the placing together changes nothing. -/
theorem classOn_map_relabelLegs [Fintype M] [DecidableEq M] (e : L ≃ M) (x : Space R L) :
    (p.map e).classOn R κ (Space.relabelLegs R e x) = p.classOn R κ x := by
  classical
  refine LinearMap.congr_fun (f := (p.map e).classOn R κ ∘ₗ Space.relabelLegs R e)
    (g := p.classOn R κ) (Space.hom_ext fun n G => ?_) x
  rw [LinearMap.comp_apply, ← Diagram.cls_fin, Space.relabelLegs_cls, classOn_cls, classOn_cls]
  have hG : G.relabelLegs e =
      G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3))) e) := by
    rw [Diagram.relabelLegs]
    congr 1
  by_cases h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)
  · rw [dif_pos h, dif_pos (hG ▸ (linked_leg_map_iff G (Equiv.refl _) e).2 h)]
    refine TangleSpace.of_iso ⟨Equiv.refl _, e, hG, fun s => ?_⟩
    change (κ s).SameLegs ((p.map e).legs s) ((p.legs s).map e)
    cases κ s <;> first | rfl | exact List.IsRotated.refl _ | exact List.Perm.refl _
  · rw [dif_neg h, dif_neg fun h' => h ((linked_leg_map_iff G (Equiv.refl _) e).1 (hG ▸ h'))]

/-- **STU for placed graphs**: exchanging two neighbours on a component of the skeleton costs
the graph with the two merged. -/
theorem classOn_sub_classOn_swap {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V L)
    (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {l₁ l₂ : List L} {x y : L}
    (hxy : x ≠ y) (hl : p.legs s = l₁ ++ x :: y :: l₂) :
    p.classOn R κ (G.cls R) - (p.map (Equiv.swap x y)).classOn R κ (G.cls R) =
      (p.fuse y).classOn R κ (((p.diagram G h).fuse x y hxy).graph.cls R) := by
  refine (congrArg₂ (· - ·) (p.classOn_cls_of_linked R κ G h)
    ((p.map _).classOn_cls_of_linked R κ G h)).trans ?_
  refine Eq.trans ?_ (classOn_cls_of_linked R κ (p.fuse y) _
    ((p.diagram G h).fuse x y hxy).linked_leg).symm
  exact (TangleSpace.of_stu (p.diagram G h) hxy hs hl).symm

/-- The placing of a diagram. -/
def ofDiagram (D : TangleDiagram S) : Placing S D.L :=
  ⟨D.legs, D.legs_nodup, D.legs_disjoint, D.legs_cover⟩

/-- A diagram is its graph placed. -/
theorem classOn_ofDiagram (D : TangleDiagram S) :
    (ofDiagram D).classOn R κ (D.graph.cls R) = TangleSpace.of R κ D := by
  exact classOn_cls_of_linked R κ (ofDiagram D) D.graph D.linked_leg

end Graphs

end Placing

end SkeinStructure.NullType

end
