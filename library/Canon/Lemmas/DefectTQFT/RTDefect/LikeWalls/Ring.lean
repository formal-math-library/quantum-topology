/-
The circle of new vertices on the edges that leave a tree on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Basic
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Joined

/-!
# Rings around trees

The edges that leave a tree are cut one after the other.  The new vertices on neighbouring edges are
joined by edges in the regions.

## Main results

* `DefectTQFT.RTDefect.exists_isRing`: the ring around a tree.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

section Triangles

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {δ : ℤˣ} {a b w x y z : ℕ}

/-- The half of an edge that is cut. -/
theorem label_starEdge_left (he : {a, b} ∈ S.faces) (hab : a ≠ b) (hw : w ∉ S.vertices) :
    (S.starEdge a b w).label {a, w} = S.label {a, b} := by
  have ha : a ≠ w := ne_of_mem_of_not_mem (mem_vertices_of_mem he (by simp)) hw
  have hb : b ≠ w := ne_of_mem_of_not_mem (mem_vertices_of_mem he (by simp)) hw
  rw [label_starEdge, starLabel, if_neg, starParent, if_pos (by simp), Finset.pair_comm a w,
    Finset.erase_insert (by simpa using ha.symm), Finset.singleton_union, Finset.insert_idem]
  intro h
  have := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact this.elim hab.symm hb

/-- Triangles that do not contain an edge remain when it is cut. -/
theorem _root_.FurtherNotions.RTDefect.IsTri.starEdge (h : IsTri S δ x y z) (hw : w ∉ S.vertices)
    (hab : ¬ {a, b} ⊆ ({x, y, z} : Finset ℕ)) : IsTri (S.starEdge a b w) δ x y z := by
  have hwt : w ∉ ({x, y, z} : Finset ℕ) := notMem_of_mem_faces hw h.2.1
  have hf : {x, y, z} ∈ (S.starEdge a b w).faces :=
    mem_faces_starEdge.2 ⟨hab, (starParent_of_notMem hwt).symm ▸ h.2.1⟩
  exact ⟨h.1, hf, (orient_starEdge hf hwt).symm ▸ h.2.2⟩

/-- The half of a triangle at the first end of an edge that is cut. -/
theorem _root_.FurtherNotions.RTDefect.IsTri.starEdge_left (h : IsTri S δ a b z) (hw : w ∉ S.vertices) :
    IsTri (S.starEdge a b w) δ a w z := by
  have hn := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hV {v : ℕ} (hv : v ∈ ({a, b, z} : Finset ℕ)) : v ≠ w :=
    ne_of_mem_of_not_mem (mem_vertices_of_mem h.2.1 hv) hw
  have ha := hV (v := a) (by simp)
  have hz := hV (v := z) (by simp)
  have hf : {a, w, z} ∈ (S.starEdge a b w).faces := by
    refine mem_faces_starEdge.2 ⟨fun h => ?_, ?_⟩
    · have := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim (Ne.symm hn.1.1) fun h => h.elim (hV (v := b) (by simp)) hn.2.1
    · have e : starParent a b w {a, w, z} = {a, b, z} := by
        ext v
        simp only [starParent, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true,
          Finset.mem_union, Finset.mem_erase]
        grind
      exact e ▸ h.2.1
  have h' : IsTri (S.starEdge a b w) ((S.starEdge a b w).orient {a, w, z} * shuffleSign {a} {w} *
      shuffleSign {a, w} {z}) a w z := ⟨by simp [ha, hn.1.2, hz.symm], hf, rfl⟩
  have := h'.of_starEdge_left ha
  rw [if_pos rfl, if_neg hz] at this
  exact (this.2.2.symm.trans h.2.2) ▸ h'

/-- The half of a triangle at the second end of an edge that is cut. -/
theorem _root_.FurtherNotions.RTDefect.IsTri.starEdge_right (h : IsTri S δ a b z)
    (hw : w ∉ S.vertices) : IsTri (S.starEdge a b w) δ w b z := by
  have hab : a ≠ b := by
    have := h.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.1
  rw [starEdge_comm hab]
  have := (h.rotate.rotate.swap.starEdge_left hw).rotate.rotate.swap
  rwa [neg_neg] at this

/-- An edge lies in a wall or in a region. -/
theorem exists_region_of_not_isWallEdge (hf : {x, y} ∈ S.faces) (hxy : x ≠ y)
    (h : ¬ IsWallEdge S x y) : ∃ r, S.label {x, y} = some ⟨3, r⟩ := by
  obtain ⟨⟨i, r⟩, hr⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
  have hi := S.card_le hr
  rw [Finset.card_pair hxy] at hi
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact absurd hi (by norm_num)
  · exact absurd ⟨hxy, r, hr⟩ h
  · exact ⟨r, hr⟩

/-- Simplices without new vertices keep their orientations when edges are cut. -/
theorem orient_eq_of_isEdgeCut {B : Set (Finset ℕ)}
    (h : Relation.ReflTransGen (IsEdgeCut B) S S') : S.vertices ⊆ S'.vertices ∧
      ∀ s ∈ S'.faces, (∀ v ∈ s, v ∈ S.vertices) → s ∈ S.faces ∧ S'.orient s = S.orient s := by
  induction h with
  | refl => exact ⟨subset_rfl, fun s hs _ => ⟨hs, rfl⟩⟩
  | tail _ h ih =>
    obtain ⟨a, b, w, hab, he, -, hw, rfl⟩ := h
    refine ⟨ih.1.trans (isFiner_starEdge hab he hw).subset, fun s hs hv => ?_⟩
    have hws : w ∉ s := fun h => hw (ih.1 (hv w h))
    have h := ih.2 s (starParent_of_notMem hws ▸ (mem_faces_starEdge.1 hs).2) hv
    exact ⟨h.1, (orient_starEdge hs hws).trans h.2⟩

/-- The direction of an edge in a wall at the new vertex, after it is cut. -/
theorem isInward_starEdge (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
    (h : IsWallEdge S a b) : IsInward (S.starEdge a b w) w a ↔ IsInward S b a := by
  have haw : a ≠ w := ne_of_mem_of_not_mem (mem_vertices_of_mem he (by simp)) hw
  obtain ⟨-, c, hc⟩ := h
  have hs := (label_of_starName hab he hw (x := (a, b)) (y := (a, w)) (if_pos rfl)
    (mem_faces.2 ((label_starEdge_left he hab hw).symm ▸ mem_faces.1 he))).2 c hc
  rw [isInward_iff_endSign, isInward_iff_endSign]
  have h₁ := endSign_swap (S := S.starEdge a b w) (x := (a, w)) haw
  have h₂ := endSign_swap (S := S) (x := (a, b)) hab
  rw [Prod.swap] at h₁ h₂
  rw [h₁, h₂, hs]

/-- Cutting edges of a decorated sphere leaves a decorated sphere. -/
theorem isDefectSphere_of_isEdgeCut {D : DefectTQFT.DefectData.{u} 3}
    {S S' : StratifiedComplex D.Label 1} {B : Set (Finset ℕ)}
    (hS : IsDefectSphere D.adjacency (i := 0) S) (h : Relation.ReflTransGen (IsEdgeCut B) S S') :
    IsDefectSphere D.adjacency (i := 0) S' := by
  induction h with
  | refl => exact hS
  | tail _ h ih =>
    obtain ⟨a, b, w, hab, he, -, hw, rfl⟩ := h
    exact FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ ih

end Triangles

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S' : StratifiedComplex (HigherLabel P E) 1} {X : StrandLabel P E I} {ε : ℤˣ}
  {a b p u v w : ℕ}

/-- Tangent vectors along other edges remain when an edge is cut. -/
theorem IsTangentOf.starEdge (h : IsTangentOf S X ε p v)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) (hab : a ≠ b)
    (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) (hv : ({p, v} : Finset ℕ) ≠ {a, b}) :
    IsTangentOf (S.starEdge a b w) X ε p v :=
  (isTangentOf_starEdge_iff hab he hw hS h.ne_and_mem.1.symm h.ne_and_mem.2 hv).2 h

/-- The tangent vector along an edge that is cut. -/
theorem IsTangentOf.starEdge_left (h : IsTangentOf S X ε a b)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) (hw : w ∉ S.vertices) :
    IsTangentOf (S.starEdge a b w) X ε a w := by
  obtain ⟨hab, he⟩ := h.ne_and_mem
  have ha : a ∈ S.vertices := mem_vertices_of_mem he (by simp)
  have hwa : w ≠ a := (ne_of_mem_of_not_mem ha hw).symm
  have hS' : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab.symm hw he⟩ hS
  have hl := label_starEdge_left he hab.symm hw
  exact (isTangentOf_iff (areRenamed_starName hab.symm he hw hS' ha) hS hS' (if_pos rfl)
    ⟨hwa, mem_faces.2 (hl ▸ mem_faces.1 he)⟩).2 h

/-- A point in a wall, with one triangle on the side of the neighbour `u`. -/
theorem exists_isStar_cons (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hab : a ≠ b) (hW : ∀ x, IsWallEdge S w x ↔ x = a ∨ x = b) (hu : u ≠ a ∧ u ≠ b)
    (ht : IsTri S 1 w u a ∨ IsTri S 1 w b u) :
    ∃ l, IsStar S w (u :: l) ∧ onWalls S w l = [a, b] := by
  have hwu : u ≠ w ∧ {w, u} ∈ S.faces := by
    rcases ht with ⟨hn, hf, -⟩ | ⟨hn, hf, -⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    · exact ⟨Ne.symm hn.1.1, S.isSome_of_subset hf (by simp [Finset.insert_subset_iff]) (by simp)⟩
    · exact ⟨Ne.symm hn.1.2, S.isSome_of_subset hf (by simp [Finset.insert_subset_iff]) (by simp)⟩
  have hw : w ∈ S.vertices := mem_vertices_of_mem hwu.2 (by simp)
  obtain ⟨t, hs⟩ := exists_isStar hS hw
  obtain ⟨s, r, rfl⟩ := List.append_of_mem ((hs.2.1 u).2 hwu)
  replace hs := hs.of_isRotated (List.isRotated_append (l := s) (l' := u :: r))
  rw [List.cons_append] at hs
  generalize r ++ s = l at hs
  refine ⟨l, hs, ?_⟩
  have hc := hs.chain_isTri hS hw
  rw [Cycle.chain_coe_cons] at hc
  have hm (x : ℕ) : x ∈ onWalls S w l ↔ x = a ∨ x = b := by
    rw [mem_onWalls, hW, and_iff_right_iff_imp]
    intro hx
    have h := (hs.2.1 x).2 ⟨((hW x).2 hx).1.symm, ((hW x).2 hx).mem_faces⟩
    exact (List.mem_cons.1 h).resolve_left (by rcases hx with rfl | rfl <;> grind)
  have hn : (onWalls S w l).Nodup := hs.1.of_cons.filter _
  have key {x y : ℕ} {m : List ℕ} (h : (x :: m).Nodup) (hxy : x ≠ y)
      (hm : ∀ z, z ∈ x :: m ↔ z = x ∨ z = y) : m = [y] := by
    rw [List.nodup_cons] at h
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup h.2 (by simp)).2 fun z => ?_)
    have := hm z
    rw [List.mem_cons] at this
    rw [List.mem_singleton]
    constructor
    · exact fun hz => (this.1 (.inr hz)).resolve_left (ne_of_mem_of_not_mem hz h.1)
    · exact fun hz => (this.2 (.inr hz)).resolve_left (hz ▸ hxy.symm)
  have hl : l ≠ [] := by
    rintro rfl
    simpa using hm a
  rcases ht with ht | ht
  · obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    obtain rfl := ht.unique hS.1 (List.isChain_cons_cons.1 hc).1
    have e : onWalls S w (a :: l) = a :: onWalls S w l :=
      List.filter_cons_of_pos (by simpa using (hW a).2 (.inl rfl))
    rw [e] at hn hm ⊢
    rw [key hn hab hm]
  · obtain ⟨l, x, rfl⟩ := l.eq_nil_or_concat'.resolve_left hl
    have h : [x, u] <:+: u :: (l ++ [x] ++ [u]) := ⟨u :: l, [], by simp⟩
    obtain rfl := ht.rotate.unique hS.1 (List.isChain_pair.1 (hc.infix h)).rotate
    have e : onWalls S w (l ++ [b]) = onWalls S w l ++ [b] := by
      rw [onWalls, List.filter_append, List.filter_cons_of_pos (by simpa using (hW b).2 (.inr rfl))]
      rfl
    rw [e] at hn hm ⊢
    rw [key (List.perm_append_singleton b _ |>.nodup_iff.1 hn) hab.symm fun z => by
      rw [← (List.perm_append_singleton b _).mem_iff, hm, or_comm]]
    rfl

/-- The edges at a contour are cut one after the other, together with the triangles at them. -/
theorem exists_isRing_and_isTri {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {T : List ℕ} {c : List (ℕ × ℕ)}
    (hc : ∀ e ∈ c, e.1 ∈ T ∧ e.2 ∉ T ∧ {e.1, e.2} ∈ S.faces) (hn : c.Nodup)
    (h : c.IsChain (IsNext S)) : ∃ S' m, IsRing S S' c m ∧
      (∀ δ x y z, IsTri S δ x y z → (∀ e ∈ c, ¬ {e.1, e.2} ⊆ ({x, y, z} : Finset ℕ)) →
        IsTri S' δ x y z) ∧
      ∀ e ∈ c, ∀ δ z, IsTri S δ e.1 e.2 z →
        (∀ e' ∈ c, {e'.1, e'.2} ⊆ ({e.1, e.2, z} : Finset ℕ) → e' = e) →
          IsTri S' δ e.1 (m e) z ∧ IsTri S' δ (m e) e.2 z := by
  induction c generalizing S with
  | nil =>
    refine ⟨S, fun _ => 0, ⟨.refl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ _ _ _ h _ => h, ?_⟩ <;> simp
  | cons e c ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨⟨ha, hb, he⟩, hc⟩ := List.forall_mem_cons.1 hc
    dsimp only at ha hb he
    obtain ⟨hn', hn⟩ := List.nodup_cons.1 hn
    have hab : a ≠ b := ne_of_mem_of_not_mem ha hb
    obtain ⟨w, hw⟩ := S.finite_vertices.exists_notMem
    have hV {v : ℕ} : v ∈ (S.starEdge a b w).vertices ↔ v = w ∨ v ∈ S.vertices := by
      rw [← mem_vertexFinset, vertexFinset_starEdge hab hw he, Finset.mem_insert, mem_vertexFinset]
    have hS₁ : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
      FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
    -- the other edges are not cut
    have hsub {e : ℕ × ℕ} (h : e ∈ c) {z : ℕ} (hz : z ∈ T → (z, e.2) ∈ c)
        (hz' : z ∉ T → (e.1, z) ∈ c) : ¬ {a, b} ⊆ ({e.1, e.2, z} : Finset ℕ) := by
      have h₁ := (hc e h).1
      have h₂ := (hc e h).2.1
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton]
      rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | contradiction | tauto
    have hpair {e : ℕ × ℕ} (h : e ∈ c) : ({a, b} : Finset ℕ) ≠ {e.1, e.2} := fun h' =>
      hsub h (z := e.1) (fun _ => h) (fun h' => absurd (hc e h).1 h') (h' ▸ by
        simp [Finset.insert_subset_iff])
    have hmem {e : ℕ × ℕ} (h : e ∈ c) : e.1 ∈ S.vertices ∧ e.2 ∈ S.vertices :=
      ⟨mem_vertices_of_mem (hc e h).2.2 (by simp), mem_vertices_of_mem (hc e h).2.2 (by simp)⟩
    have hlab {u v : ℕ} (hu : u ∈ S.vertices) (hv : v ∈ S.vertices)
        (h : ({u, v} : Finset ℕ) ≠ {a, b}) : (S.starEdge a b w).label {u, v} = S.label {u, v} := by
      rw [label_starEdge_of_mem hw hu hv, if_neg]
      intro h'
      refine h (Finset.eq_of_subset_of_card_le h' ?_).symm
      rw [Finset.card_pair hab]
      exact Finset.card_le_two
    have hface {e : ℕ × ℕ} (h : e ∈ c) : (S.starEdge a b w).label {e.1, e.2} = S.label {e.1, e.2} :=
      hlab (hmem h).1 (hmem h).2 (hpair h).symm
    have hchain : c.IsChain (IsNext (S.starEdge a b w)) := by
      refine (List.isChain_cons.1 h).2.imp_of_mem_imp fun x y hx hy hxy => ?_
      rcases hxy with ⟨e, ht⟩ | ⟨e, ht⟩
      · exact .inl ⟨e, ht.starEdge hw (hsub hx (fun h => absurd h (hc y hy).2.1) fun _ => by
          rwa [e])⟩
      · exact .inr ⟨e, ht.starEdge hw (hsub hx (fun _ => by rwa [e]) fun h =>
          absurd (hc y hy).1 h)⟩
    obtain ⟨S', m', h', K₁, K₂⟩ := ih hS₁ (fun e h => ⟨(hc e h).1, (hc e h).2.1,
      mem_faces.2 (hface h ▸ mem_faces.1 (hc e h).2.2)⟩) hn hchain
    have G := orient_eq_of_isEdgeCut h'.isEdgeCut
    have hm {e : ℕ × ℕ} (h : e ∈ c) : Function.update m' (a, b) w e = m' e :=
      Function.update_of_ne (ne_of_mem_of_not_mem h hn') _ _
    have hma : Function.update m' (a, b) w (a, b) = w := Function.update_self ..
    have hwc (u : ℕ) (e) (h : e ∈ c) : ({w, u} : Finset ℕ) ≠ {e.1, e.2} := fun h' => by
      have := h'.subset (Finset.mem_insert_self w _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [hw (hmem h).1, hw (hmem h).2]
    have haV : a ∈ S.vertices := mem_vertices_of_mem he (by simp)
    have hbV : b ∈ S.vertices := mem_vertices_of_mem he (by simp)
    have hnew {e : ℕ × ℕ} (h : e ∈ c) : m' e ≠ w ∧ m' e ∉ S.vertices := by
      have := h'.notMem e h
      rw [hV, not_or] at this
      exact this
    have hl {u v : ℕ} (hu : u ∈ (S.starEdge a b w).vertices) (hv : v ∈ (S.starEdge a b w).vertices)
        (h : ∀ e ∈ c, ({u, v} : Finset ℕ) ≠ {e.1, e.2}) :
        S'.label {u, v} = (S.starEdge a b w).label {u, v} := h'.label_pair u hu v hv h
    have hwV : w ∈ (S.starEdge a b w).vertices := hV.2 (.inl rfl)
    have hawl : S'.label {a, w} = S.label {a, b} := by
      rw [Finset.pair_comm, hl hwV (hV.2 (.inr haV)) (hwc a), Finset.pair_comm,
        label_starEdge_left he hab hw]
    have hwbl : S'.label {w, b} = S.label {a, b} := by
      rw [hl hwV (hV.2 (.inr hbV)) (hwc b), starEdge_comm hab, Finset.pair_comm,
        label_starEdge_left (Finset.pair_comm a b ▸ he) hab.symm hw, Finset.pair_comm]
    -- the triangles between the first edge and the next one
    have hK {e e' : ℕ × ℕ} (h : e ∈ c) (h' : e' ∈ c)
        (hs : {e'.1, e'.2} ⊆ ({e.1, e.2, w} : Finset ℕ)) : e' = e := by
      have h₁ := hc e h
      have h₂ := hc e' h'
      have h₃ := hmem h'
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at hs
      refine Prod.ext ?_ ?_
      · exact hs.1.resolve_right fun h => h.elim (fun h => h₁.2.1 (h ▸ h₂.1)) fun h => hw (h ▸ h₃.1)
      · exact (hs.2.resolve_left fun h => h₂.2.1 (h ▸ h₁.1)).resolve_right fun h => hw (h ▸ h₃.2)
    have hP {y : ℕ × ℕ} (hy : [y] <+: c) :
        IsTri S' (-1) y.1 (m' y) w ∧ IsTri S' (-1) (m' y) y.2 w := by
      obtain ⟨c', rfl⟩ := hy
      refine K₂ y (by simp) (-1) w ?_ fun e' he' => hK (by simp) he'
      rcases (List.isChain_cons_cons.1 h).1 with ⟨e, ht⟩ | ⟨e, ht⟩ <;> dsimp only at e
      · exact e ▸ (ht.starEdge_left hw).swap
      · exact e ▸ (ht.starEdge_right hw).rotate.swap
    have hW (u : ℕ) : IsWallEdge S' w u ↔ (u = a ∨ u = b) ∧ IsWallEdge S a b := by
      by_cases hu : u ∈ (S.starEdge a b w).vertices
      · rw [IsWallEdge, hl hwV hu (hwc u), ← IsWallEdge, isWallEdge_starEdge_iff hab he hw,
          IsWallEdge, and_iff_right hab]
      · refine iff_of_false (fun h => ?_) fun h => hu (hV.2 (.inr (by
          rcases h.1 with rfl | rfl <;> assumption)))
        obtain ⟨e, he, rfl⟩ := ((h'.mem_vertices_iff u).1
          (mem_vertices_of_mem h.mem_faces (by simp))).resolve_left hu
        rcases ((h'.isWallEdge_iff e he w).1 h.symm).1 with rfl | rfl
        exacts [hw (hmem he).1, hw (hmem he).2]
    have hwall {e : ℕ × ℕ} (h : e ∈ c) :
        IsWallEdge (S.starEdge a b w) e.1 e.2 ↔ IsWallEdge S e.1 e.2 := by
      rw [IsWallEdge, hface h, ← IsWallEdge]
    refine ⟨S', Function.update m' (a, b) w, {
      isEdgeCut := .head ⟨a, b, w, hab, he, fun h => h _ List.mem_cons_self rfl, hw, rfl⟩
        (Relation.ReflTransGen.mono (fun _ _ h => IsEdgeCut.mono h
          (Set.ofPred_subset_ofPred.2 fun _ h e he => h e (List.mem_cons_of_mem _ he))) _ _
            h'.isEdgeCut)
      notMem := List.forall_mem_cons.2 ⟨hma.symm ▸ hw, fun e h => hm h ▸ (hnew h).2⟩
      injOn := ?_
      mem_vertices_iff := fun v => ?_
      notMem_faces := List.forall_mem_cons.2 ⟨fun h => ?_, h'.notMem_faces⟩
      label_pair := fun u hu v hv h => ?_
      label_new := List.forall_mem_cons.2 ⟨?_, fun e h => ?_⟩
      isInward_iff := List.forall_mem_cons.2 ⟨fun h => ?_, fun e h h₁ => ?_⟩
      isWallEdge_iff := List.forall_mem_cons.2 ⟨fun u => hma.symm ▸ hW u, fun e h u => ?_⟩
      triangle_mem := fun x y hxy => ?_
      exists_region := fun x y hxy => ?_
      exists_isStar := fun x y hxy hx => ?_
      isTri := ?_
      isTangentOf := fun I X ε => List.forall_mem_cons.2 ⟨?_, fun e h => ?_⟩
      isTangentOf_of_ne := fun I X ε p v h ht => ?_ }, fun δ x y z ht h => ?_,
      List.forall_mem_cons.2 ⟨fun δ z ht h => ?_, fun e h δ z ht h₁ => ?_⟩⟩
    · rintro x hx y hy hxy
      rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · rw [hma, hm hy] at hxy
        exact absurd hxy.symm (hnew hy).1
      · rw [hma, hm hx] at hxy
        exact absurd hxy (hnew hx).1
      · rw [hm hx, hm hy] at hxy
        exact h'.injOn hx hy hxy
    · rw [h'.mem_vertices_iff, hV]
      constructor
      · rintro ((rfl | h) | ⟨e, h, rfl⟩)
        exacts [.inr ⟨_, List.mem_cons_self, hma⟩, .inl h, .inr ⟨e, List.mem_cons_of_mem _ h, hm h⟩]
      · rintro (h | ⟨e, h, rfl⟩)
        · exact .inl (.inr h)
        · rcases List.mem_cons.1 h with rfl | h
          exacts [.inl (.inl hma), .inr ⟨e, h, (hm h).symm⟩]
    · rw [mem_faces, hl (hV.2 (.inr haV)) (hV.2 (.inr hbV)) fun _ => hpair, ← mem_faces] at h
      exact (mem_faces_starEdge.1 h).1 subset_rfl
    · rw [hl (hV.2 (.inr hu)) (hV.2 (.inr hv)) fun e he => h e (List.mem_cons_of_mem _ he),
        hlab hu hv (h _ List.mem_cons_self)]
    · have := hl hwV hwV (hwc w)
      rw [Finset.pair_eq_singleton, label_starEdge_new hab] at this
      exact hma.symm ▸ ⟨this, hawl, hwbl⟩
    · rw [hm h, ← hface h]
      exact h'.label_new e h
    · rw [hma]
      have hf {u : ℕ} (hu : u ∈ S.vertices) (h : IsWallEdge S' w u) :
          IsInward S' w u ↔ IsInward (S.starEdge a b w) w u := by
        rw [IsInward, IsInward, (G.2 _ h.mem_faces (by simp [hV, hu])).2]
      rw [hf haV ((hW a).2 ⟨.inl rfl, h⟩), hf hbV ((hW b).2 ⟨.inr rfl, h⟩)]
      refine ⟨isInward_starEdge hab he hw h, ?_⟩
      rw [starEdge_comm hab]
      exact isInward_starEdge hab.symm (Finset.pair_comm a b ▸ he) hw h.symm
    · have hf {u v : ℕ} (hu : u ∈ S.vertices) (hv : v ∈ S.vertices)
          (h : {u, v} ∈ (S.starEdge a b w).faces) :
          IsInward (S.starEdge a b w) u v ↔ IsInward S u v := by
        rw [IsInward, IsInward, orient_starEdge h]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(ne_of_mem_of_not_mem hu hw).symm, (ne_of_mem_of_not_mem hv hw).symm⟩
      have h₂ := (hwall h).2 h₁
      rw [hm h, h'.isInward_iff e h h₂ |>.1, h'.isInward_iff e h h₂ |>.2,
        hf (hmem h).1 (hmem h).2 h₂.mem_faces, hf (hmem h).2 (hmem h).1 h₂.symm.mem_faces]
      exact ⟨.rfl, .rfl⟩
    · rw [hm h, h'.isWallEdge_iff e h u, hwall h]
    · rcases List.infix_cons_iff.1 hxy with hxy | hxy
      · obtain ⟨rfl, hy⟩ := List.cons_prefix_cons.1 hxy
        obtain ⟨h₁, h₂⟩ := hP hy
        rw [hma, hm (hy.subset (List.mem_singleton_self y))]
        exact ⟨h₁.rotate.swap.2.1, h₂.rotate.2.1⟩
      · rw [hm (hxy.subset (by simp)), hm (hxy.subset (by simp))]
        exact h'.triangle_mem x y hxy
    · rcases List.infix_cons_iff.1 hxy with hxy | hxy
      · obtain ⟨rfl, hy⟩ := List.cons_prefix_cons.1 hxy
        obtain ⟨h₁, h₂⟩ := hP hy
        have hyc : y ∈ c := hy.subset (List.mem_singleton_self y)
        have hr {u : ℕ} (hu : w ≠ u) (hf : {w, u} ∈ S'.faces) (h : u ≠ a ∧ u ≠ b) :
            ∃ r, S'.label {w, u} = some ⟨3, r⟩ :=
          exists_region_of_not_isWallEdge hf hu fun h' => ((hW u).1 h').1.elim h.1 h.2
        rw [hma, hm hyc]
        have h₃ := hnew hyc
        refine ⟨hr h₃.1.symm (S'.isSome_of_subset h₂.rotate.2.1 (by simp [Finset.insert_subset_iff])
          (by simp)) ⟨(ne_of_mem_of_not_mem haV h₃.2).symm, (ne_of_mem_of_not_mem hbV h₃.2).symm⟩,
          fun e => ?_⟩
        dsimp only at e
        refine hr (ne_of_mem_of_not_mem (hmem hyc).2 hw).symm (S'.isSome_of_subset h₂.rotate.2.1
          (by simp [Finset.insert_subset_iff]) (by simp)) ⟨?_, ?_⟩
        · exact (ne_of_mem_of_not_mem ha (hc y hyc).2.1).symm
        · rintro h
          exact hn' (h ▸ e ▸ hyc)
      · have hx := hxy.subset (List.mem_cons_self (a := x))
        rw [hm hx, hm (hxy.subset (by simp))]
        exact h'.exists_region x y hxy
    · rcases List.infix_cons_iff.1 hxy with hxy | hxy
      · obtain ⟨rfl, hy⟩ := List.cons_prefix_cons.1 hxy
        obtain ⟨h₁, h₂⟩ := hP hy
        have hyc : y ∈ c := hy.subset (List.mem_singleton_self y)
        have h₃ := (hnew hyc).2
        rw [hma, hm hyc]
        refine exists_isStar_cons (isDefectSphere_of_isEdgeCut hS₁ h'.isEdgeCut) hab
          (fun u => (hW u).trans (and_iff_left hx)) ⟨(ne_of_mem_of_not_mem haV h₃).symm,
            (ne_of_mem_of_not_mem hbV h₃).symm⟩ ?_
        obtain ⟨c', rfl⟩ := hy
        rcases (List.isChain_cons_cons.1 h).1 with ⟨e, -⟩ | ⟨e, -⟩ <;> dsimp only at e
        · exact .inl (by simpa [e] using h₁.rotate.swap)
        · exact .inr (by simpa [e] using h₂.rotate.swap)
      · have hxc := hxy.subset (List.mem_cons_self (a := x))
        rw [hm hxc, hm (hxy.subset (by simp))]
        exact h'.exists_isStar x y hxy ((hwall hxc).2 hx)
    · intro e he e' he' h₁ ht
      obtain rfl : (a, b) = e := by simpa using he
      rcases List.mem_cons.1 (List.mem_of_mem_getLast? he') with rfl | hec
      · have := ht.1
        simp at this
      · dsimp only at h₁ ht
        rw [hma, hm hec]
        subst h₁
        exact (K₂ e' hec 1 w (by simpa using (ht.swap.starEdge_left hw).swap) fun _ h =>
          hK hec h).1
    · refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hma]
      · refine h'.isTangentOf_of_ne I X ε a w (fun e h => ?_) (h.starEdge_left hS hw)
        rw [Finset.pair_comm]
        exact hwc a e h
      · refine h'.isTangentOf_of_ne I X ε b w (fun e h => ?_) ?_
        · rw [Finset.pair_comm]
          exact hwc b e h
        · rw [starEdge_comm hab]
          exact h.starEdge_left hS hw
    · rw [hm h]
      refine ⟨fun ht => (h'.isTangentOf I X ε e h).1 (ht.starEdge hS hab he hw (hpair h).symm),
        fun ht => (h'.isTangentOf I X ε e h).2 (ht.starEdge hS hab he hw ?_)⟩
      rw [Finset.pair_comm]
      exact (hpair h).symm
    · exact h'.isTangentOf_of_ne I X ε p v (fun e he => h e (List.mem_cons_of_mem _ he))
        (ht.starEdge hS hab he hw (h _ List.mem_cons_self))
    · exact K₁ δ x y z (ht.starEdge hw (h _ List.mem_cons_self)) fun e he =>
        h e (List.mem_cons_of_mem _ he)
    · have key {x : ℕ} (hx : x = a ∨ x = b) (e) (he : e ∈ c)
          (hs : {e.1, e.2} ⊆ ({w, x, z} : Finset ℕ)) : False := by
        have h₁ := (ne_of_mem_of_not_mem (hmem he).1 hw)
        have h₂ := (ne_of_mem_of_not_mem (hmem he).2 hw)
        refine hn' (h e (List.mem_cons_of_mem _ he) (fun v hv => ?_) ▸ he)
        have h₃ := hs hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv h₃ ⊢
        rcases hv with rfl | rfl <;> rcases hx with rfl | rfl <;> tauto
      rw [hma]
      refine ⟨K₁ δ a w z (ht.starEdge_left hw) fun e he hs => key (.inl rfl) e he ?_,
        K₁ δ w b z (ht.starEdge_right hw) fun e he hs => key (.inr rfl) e he hs⟩
      rwa [Finset.insert_comm]
    · rw [hm h]
      exact K₂ e h δ z (ht.starEdge hw fun hs => hn' (h₁ _ List.mem_cons_self hs ▸ h)) fun e' he' =>
        h₁ e' (List.mem_cons_of_mem _ he')

/-- **The ring around a tree.**  When the edges of a contour are cut one after the other, the new
vertices are a row of edges in the regions. -/
theorem exists_isRing {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {T : List ℕ} {c : List (ℕ × ℕ)}
    (hc : ∀ e ∈ c, e.1 ∈ T ∧ e.2 ∉ T ∧ {e.1, e.2} ∈ S.faces) (hn : c.Nodup)
    (h : c.IsChain (IsNext S)) : ∃ S' m, IsRing S S' c m :=
  let ⟨S', m, h, _⟩ := exists_isRing_and_isTri hS hc hn h
  ⟨S', m, h⟩

end DefectTQFT.RTDefect

end
