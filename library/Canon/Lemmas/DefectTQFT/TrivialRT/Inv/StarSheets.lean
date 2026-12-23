/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarCells

/-!
# The order of the sheets along the starring of an edge

A frame at a piece of an edge of a line has the sign of the one from which it is cut off, so the
signs of the sheets agree.  A turn past the new vertex is half of a turn past the edge, so the
order of the sheets agrees in both directions, and markings pass to pieces and back.

## Main results

* `DefectTQFT.sheetSign_starParentCell`;
* `DefectTQFT.IsNextSheet.starParentCell`, `DefectTQFT.isNextSheet_of_starParentCell`;
* `DefectTQFT.Marking.exists_starEdge`, `DefectTQFT.Marking.exists_of_starEdge`.
-/

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

/-- The sign of two increasing listings in a row. -/
theorem natSign_sort_append (σ : Finset ℕ → ℤˣ) (s t : Finset ℕ) :
    natSign σ (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)) = σ (s ∪ t) * shuffleSign s t := by
  rw [natSign, List.toFinset_append, sort_toFinset, sort_toFinset,
    inversions_append (sort_nodup _ _) (sort_nodup _ _), sort_toFinset, sort_toFinset,
    inversions_eq_zero (pairwise_sort _ _), inversions_eq_zero (pairwise_sort _ _), zero_add,
    zero_add, shuffleSign]

/-- A renaming of `w` to a vertex outside a set is injective on it. -/
theorem injOn_update {w y : ℕ} {s : Finset ℕ} (hys : y ∉ s) :
    Set.InjOn (Function.update id w y) s := by
  intro a ha b hb h
  simp only [Function.update_apply, id_eq] at h
  split_ifs at h with h1 h2 h2
  exacts [h1.trans h2.symm, absurd (h ▸ hb) (by simpa using hys),
    absurd (h.symm ▸ ha) (by simpa using hys), h]

universe u

variable {k : Type u} [Field k]
  {K : StratifiedComplex (trivialRTLabel k) 0}

theorem neg_one_pow_inversions_two (a b : ℕ) :
    ((-1 : ℤˣ)) ^ inversions [a, b] = if b < a then -1 else 1 := by
  simp only [inversions, List.countP_cons, List.countP_nil, zero_add, add_zero]
  split_ifs <;> simp_all

/-- The sign of a sheet from listings of the edge and the triangle. -/
theorem sheetSign_eq (e : LineCell K) (t : SurfaceCell K) {e₀ e₁ r : ℕ} (hne : e₀ ≠ e₁)
    (hcell : e.cell = {e₀, e₁}) (hr : r ∉ e.cell) (ht : t.cell = insert r e.cell) :
    sheetSign e t = natSign K.orient [e₀, e₁] * natSign K.orient [e₀, e₁, r] := by
  have hE : [e₀, e₁].toFinset = e.cell := by simp [hcell]
  have hd : t.cell \ e.cell = {r} := by rw [ht, insert_sdiff_cancel hr]
  rw [show [e₀, e₁, r] = [e₀, e₁] ++ [r] from rfl, natSign_append _ (by simp [hne]) (by simp),
    natSign, hE, show [r].toFinset = {r} from rfl, natSign_sort_append,
    show e.cell ∪ {r} = t.cell by ext c; simp [ht],
    show inversions [r] = 0 from rfl, sheetSign, hd]
  rcases neg_one_pow_eq_or ℤˣ (inversions [e₀, e₁]) with h | h <;> rw [h] <;>
    simp [mul_comm, mul_left_comm]

/-- A turn from listings of the edge and the simplex around it. -/
theorem isTurn_iff_natSign (e : LineCell K) {e₀ e₁ : ℕ} (hne : e₀ ≠ e₁)
    (hcell : e.cell = {e₀, e₁}) (a b : ℕ) :
    IsTurn e a b ↔ a ≠ b ∧ a ∉ e.cell ∧ b ∉ e.cell ∧
      (K.label (insert a (insert b e.cell))).isSome ∧
        natSign K.orient [e₀, e₁] * natSign K.orient [e₀, e₁, a, b] = 1 := by
  refine and_congr_right fun hab => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => Iff.of_eq (congrArg (· = 1) ?_)
  have hE : [e₀, e₁].toFinset = e.cell := by simp [hcell]
  rw [show [e₀, e₁, a, b] = [e₀, e₁] ++ [a, b] from rfl,
    natSign_append _ (by simp [hne]) (by simp [hab]), natSign, hE,
    show [a, b].toFinset = {a, b} by simp, natSign_sort_append,
    show e.cell ∪ {a, b} = insert a (insert b e.cell) by
      ext c; simp only [mem_union, mem_insert, mem_singleton]; tauto,
    neg_one_pow_inversions_two a b]
  rcases neg_one_pow_eq_or ℤˣ (inversions [e₀, e₁]) with h | h <;> rw [h] <;>
    rcases lt_or_gt_of_ne hab with h' | h' <;>
    simp [h', h'.not_gt, mul_comm, mul_left_comm]

/-- A turn cannot be reversed. -/
theorem IsTurn.not_symm {e : LineCell K} {a b : ℕ} (h : IsTurn e a b) : ¬ IsTurn e b a := by
  obtain ⟨hab, -, -, -, h⟩ := h
  rintro ⟨-, -, -, -, h'⟩
  rw [Finset.insert_comm b a, pair_comm b a] at h'
  have h1 := mul_left_cancel (h.trans h'.symm)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [if_pos hlt, if_neg hlt.not_gt] at h1
    exact absurd h1 (by decide)
  · rw [if_neg hlt.not_gt, if_pos hlt] at h1
    exact absurd h1 (by decide)

variable {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
include hw he

/-- A top simplex cut off has the sign of the simplex with the missing end in place of the new
vertex. -/
theorem natSign_starEdge_update {l : List ℕ} (hl : l.Nodup) (hpq : p ≠ q)
    (ht : (A.starEdge p q w).IsTop l.toFinset) {y : ℕ} (hy : y ∈ ({p, q} : Finset ℕ))
    (hyl : y ∉ l) :
    natSign (A.starEdge p q w).orient l = natSign A.orient (l.map (Function.update id w y)) := by
  by_cases hwl : w ∈ l
  swap
  · rw [natSign_starEdge_of_notMem ht hwl, List.map_congr_left (g := id) fun x hx =>
      Function.update_of_ne (fun h : x = w => hwl (h ▸ hx)) _ _, List.map_id]
  have hz := forall_mem_of_card_eq (isTop_starParent ht).2 hy (mt List.mem_toFinset.1 hyl)
    (List.mem_toFinset.2 hwl)
  simp only [mem_insert, mem_singleton, List.mem_toFinset, forall_eq_or_imp, forall_eq] at hy hz
  rcases hy with rfl | rfl
  · exact natSign_starEdge_right hl ht hwl (hz.2 hpq.symm) (ne_new_right hw he)
  · exact natSign_starEdge_left hl ht hwl (hz.1 hpq) (ne_new_left hw he)

variable (hpq : p ≠ q)
include hpq

omit hpq in
/-- The edge and a piece of it under the renaming of the new vertex. -/
theorem LineCell.image_update_eq {e : LineCell (A.starEdge p q w)} {y : ℕ}
    (hy : y ∈ ({p, q} : Finset ℕ)) (hye : y ∉ e.cell) :
    e.cell.image (Function.update id w y) = e.starParentCell.cell :=
  image_update_eq_starParent hw he hy hye (forall_mem_of_card_eq e.card_starParent hy hye)

/-- The signs of the sheets are those at the edge from which the edge is cut off. -/
theorem sheetSign_starParentCell (e : LineCell (A.starEdge p q w))
    (t : SurfaceCell (A.starEdge p q w)) (ht : e.cell ⊆ t.cell) :
    sheetSign e.starParentCell t.starParentCell = sheetSign e t := by
  obtain ⟨e₀, e₁, hne, hcell⟩ := card_eq_two.1 (show e.cell.card = 2 from e.card_eq)
  obtain ⟨r, hr⟩ : ∃ r, t.cell \ e.cell = {r} := card_eq_one.1 (by
    rw [card_sdiff_of_subset ht]; have := e.card_eq; have := t.card_eq; omega)
  have hre : r ∉ e.cell := (mem_sdiff.1 (hr ▸ mem_singleton_self r)).2
  have htcell : t.cell = insert r e.cell := by
    rw [insert_eq, ← hr, sdiff_union_of_subset ht]
  obtain ⟨y, hy, hyt⟩ := exists_mem_pair_notMem t.mem_faces
  have hye : y ∉ e.cell := fun h => hyt (ht h)
  set g := Function.update id w y with hg
  have hinj : Set.InjOn g t.cell := injOn_update hyt
  have he' : e.starParentCell.cell = {g e₀, g e₁} := by
    rw [← LineCell.image_update_eq hw he hy hye, hcell, image_insert, image_singleton]
  have ht' : t.starParentCell.cell = insert (g r) e.starParentCell.cell := by
    rw [← LineCell.image_update_eq hw he hy hye, ← image_insert, ← htcell]
    exact (image_update_eq_starParent hw he hy hyt
      (forall_mem_of_card_eq t.card_starParent hy hyt)).symm
  have hsub : ∀ {a}, a ∈ insert r e.cell → a ∈ t.cell := fun h => htcell ▸ h
  have hgne : g e₀ ≠ g e₁ := fun h => hne (hinj (ht (by simp [hcell])) (ht (by simp [hcell])) h)
  have hgr : g r ∉ e.starParentCell.cell := by
    rw [← LineCell.image_update_eq hw he hy hye, mem_image]
    rintro ⟨a, ha, h⟩
    exact hre (hinj (ht ha) (hsub (mem_insert_self r _)) h ▸ ha)
  rw [sheetSign_eq e t hne hcell hre htcell, sheetSign_eq _ _ hgne he' hgr ht',
    natSign_starEdge_update hw he (y := y) (by simp [hne]) hpq
      (by simpa [hcell] using e.isTop) hy (by simpa [hcell] using hye),
    natSign_starEdge_update hw he (y := y) (l := [e₀, e₁, r]) ?_ hpq ?_ hy ?_]
  · simp [g]
  · simp only [hcell, mem_insert, mem_singleton, not_or] at hre
    simp [hne, Ne.symm hre.1, Ne.symm hre.2]
  · rw [show [e₀, e₁, r].toFinset = t.cell by
      ext a; simp [htcell, hcell]; tauto]
    exact t.isTop
  · simpa [htcell, hcell, and_assoc, and_comm, and_left_comm] using hyt

/-- A turn in the starred complex is one of the renamed vertices. -/
theorem isTurn_starEdge_iff (e : LineCell (A.starEdge p q w)) {a b y : ℕ}
    (hS : insert a (insert b e.cell) ∈ (A.starEdge p q w).faces) (hcard :
      (insert a (insert b e.cell)).card = 4) (hy : y ∈ ({p, q} : Finset ℕ))
    (hyS : y ∉ insert a (insert b e.cell)) :
    IsTurn e a b ↔
      IsTurn e.starParentCell (Function.update id w y a) (Function.update id w y b) := by
  obtain ⟨e₀, e₁, hne, hcell⟩ := card_eq_two.1 (show e.cell.card = 2 from e.card_eq)
  set g := Function.update id w y with hg
  set S := insert a (insert b e.cell) with hSdef
  have hinj : Set.InjOn g S := injOn_update hyS
  have hye : y ∉ e.cell := fun h => hyS (mem_insert_of_mem (mem_insert_of_mem h))
  have hab : a ≠ b ∧ a ∉ e.cell ∧ b ∉ e.cell := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals
      have h2 := e.card_eq
      have h3 := card_insert_le a (insert b e.cell)
      have h4 := card_insert_le b e.cell
    · rw [hSdef, h, Finset.insert_idem] at hcard; omega
    · rw [hSdef, insert_eq_of_mem (mem_insert_of_mem h)] at hcard; omega
    · rw [hSdef, insert_eq_of_mem h] at hcard
      have h5 := card_insert_le a e.cell
      omega
  have hmem : ∀ {c}, c ∈ e.cell → c ∈ S := fun h => mem_insert_of_mem (mem_insert_of_mem h)
  have htop : (A.starEdge p q w).IsTop S := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (StratifiedComplex.mem_faces.1 hS)
    refine ⟨x, hx, ?_⟩
    have h1 := StratifiedComplex.card_le _ hx
    have h2 := x.1.is_le
    omega
  have he' : e.starParentCell.cell = {g e₀, g e₁} := by
    rw [← LineCell.image_update_eq hw he hy hye, hcell, image_insert, image_singleton]
  have hSg : insert (g a) (insert (g b) e.starParentCell.cell) = starParent p q w S := by
    rw [← LineCell.image_update_eq hw he hy hye, ← image_insert, ← image_insert]
    exact image_update_eq_starParent hw he hy hyS
      (forall_mem_of_card_eq (isTop_starParent htop).2 hy hyS)
  have hgne : g e₀ ≠ g e₁ :=
    fun h => hne (hinj (hmem (by simp [hcell])) (hmem (by simp [hcell])) h)
  rw [isTurn_iff_natSign e hne hcell, isTurn_iff_natSign _ hgne he', hSg]
  have h1 : g a ≠ g b ∧ g a ∉ e.starParentCell.cell ∧ g b ∉ e.starParentCell.cell := by
    refine ⟨fun h => hab.1 (hinj (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) h),
      ?_, ?_⟩ <;> rw [← LineCell.image_update_eq hw he hy hye, mem_image] <;>
      rintro ⟨c, hc, h⟩
    · exact hab.2.1 (hinj (hmem hc) (mem_insert_self _ _) h ▸ hc)
    · exact hab.2.2 (hinj (hmem hc) (mem_insert_of_mem (mem_insert_self _ _)) h ▸ hc)
  have hS' : (A.label (starParent p q w S)).isSome := (mem_faces_starEdge.1 hS).2
  simp only [hab, h1, true_and, ne_eq, not_false_eq_true, hS',
    show ((A.starEdge p q w).label (insert a (insert b e.cell))).isSome from hS]
  rw [natSign_starEdge_update hw he (y := y) (by simp [hne]) hpq
      (by simpa [hcell] using e.isTop) hy (by simpa [hcell] using hye),
    natSign_starEdge_update hw he (y := y) (l := [e₀, e₁, a, b]) ?_ hpq ?_ hy ?_]
  · simp [g]
  · simp only [hcell, mem_insert, mem_singleton, not_or] at hab
    simp [hne, hab.1, Ne.symm hab.2.1.1, Ne.symm hab.2.1.2, Ne.symm hab.2.2.1,
      Ne.symm hab.2.2.2]
  · rw [show [e₀, e₁, a, b].toFinset = S by ext c; simp [hSdef, hcell]; tauto]
    exact htop
  · simpa [hSdef, hcell, and_assoc, and_comm, and_left_comm] using hyS

omit hw he hpq in
theorem IsTurn.mem_faces {e : LineCell K} {a b : ℕ} (h : IsTurn e a b) :
    insert a (insert b e.cell) ∈ K.faces :=
  h.2.2.2.1

omit hw he hpq in
theorem IsTurn.card_insert {e : LineCell K} {a b : ℕ} (h : IsTurn e a b) :
    (insert a (insert b e.cell)).card = 4 := by
  obtain ⟨hab, ha, hb, -, -⟩ := h
  rw [card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hb]
  have := e.card_eq
  omega

omit hw he hpq in
/-- A piece is a triangle of a surface iff the simplex from which it is cut off is one. -/
theorem forall_surfaceCell_ne_iff {f : Finset ℕ} (hf : f ∈ (A.starEdge p q w).faces)
    (hc : (starParent p q w f).card = f.card) :
    (∀ s : SurfaceCell (A.starEdge p q w), s.cell ≠ f) ↔
      ∀ s : SurfaceCell A, s.cell ≠ starParent p q w f := by
  refine ⟨fun h s hs => h (SurfaceCell.mk f s.label ?_ ?_) rfl,
    fun h s hs => h s.starParentCell (congrArg (starParent p q w) hs)⟩
  · rw [label_starEdge_eq (mem_faces_starEdge.1 hf).1, ← hs, s.label_eq]
  · rw [← hc, ← hs]
    exact s.card_eq

section End

variable {e : LineCell (A.starEdge p q w)} {x y : ℕ} (hpair : ({x, y} : Finset ℕ) = {p, q})
  (hx : x ∈ e.cell)
include hpair hx

omit hw he hpq in
theorem mem_pair_and_notMem {s : Finset ℕ} (hs : s ∈ (A.starEdge p q w).faces)
    (hes : e.cell ⊆ s) : y ∈ ({p, q} : Finset ℕ) ∧ y ∉ s :=
  ⟨hpair ▸ by simp, fun hys => (mem_faces_starEdge.1 hs).1
    (hpair ▸ insert_subset (hes hx) (singleton_subset_iff.2 hys))⟩

omit hpq in
/-- At an end of the edge the pieces are renamed simplices. -/
theorem image_update_eq_of_end {s : Finset ℕ} (hs : s ∈ (A.starEdge p q w).faces)
    (hes : e.cell ⊆ s) :
    s.image (Function.update id w y) = starParent p q w s ∧
      (starParent p q w s).card = s.card ∧
      (starParent p q w s).image (Function.update id y w) = s := by
  obtain ⟨hy, hys⟩ := mem_pair_and_notMem hpair hx hs hes
  have himg : s.image (Function.update id w y) = starParent p q w s := by
    refine image_update_eq_starParent hw he hy hys fun _ z hz hzy => ?_
    rw [← hpair, mem_insert, mem_singleton] at hz
    exact (hz.resolve_right hzy) ▸ hes hx
  refine ⟨himg, himg ▸ card_image_of_injOn (injOn_update hys), ?_⟩
  rw [← himg, image_image]
  refine (image_congr fun c hc => ?_).trans image_id
  have hcy : c ≠ y := fun h => hys (h ▸ mem_coe.1 hc)
  simp only [Function.comp_apply, Function.update_apply, id_eq]
  split_ifs with h1 h2 <;> simp_all

/-- A step around a piece at an end of the edge is a step of the renamed vertices. -/
theorem step_of_end {a b : ℕ} (h : IsTurn e a b) :
    IsTurn e.starParentCell (Function.update id w y a) (Function.update id w y b) ∧
      ((∀ s : SurfaceCell (A.starEdge p q w), s.cell ≠ insert b e.cell) ↔
        ∀ s : SurfaceCell A,
          s.cell ≠ insert (Function.update id w y b) e.starParentCell.cell) := by
  have hS := h.mem_faces
  have hsub : e.cell ⊆ insert a (insert b e.cell) :=
    (subset_insert _ _).trans (subset_insert _ _)
  obtain ⟨hy, hyS⟩ := mem_pair_and_notMem hpair hx hS hsub
  refine ⟨(isTurn_starEdge_iff hw he hpq e hS h.card_insert hy hyS).1 h, ?_⟩
  have hf : insert b e.cell ∈ (A.starEdge p q w).faces :=
    StratifiedComplex.mem_faces.2
      ((A.starEdge p q w).isSome_of_subset hS (subset_insert _ _) (insert_nonempty _ _))
  obtain ⟨himg, hc, -⟩ := image_update_eq_of_end hw he hpair hx hf (subset_insert _ _)
  rw [forall_surfaceCell_ne_iff hf hc, ← himg, image_insert,
    (image_update_eq_of_end hw he hpair hx e.mem_faces subset_rfl).1]
  rfl

/-- A step around the edge at one of its ends comes from a step around a piece. -/
theorem step_lift_of_end {a b : ℕ} (h : IsTurn e.starParentCell a b) :
    IsTurn e (Function.update id y w a) (Function.update id y w b) ∧
      ((∀ s : SurfaceCell A, s.cell ≠ insert b e.starParentCell.cell) ↔
        ∀ s : SurfaceCell (A.starEdge p q w),
          s.cell ≠ insert (Function.update id y w b) e.cell) := by
  have hsub : e.starParentCell.cell ⊆ insert a (insert b e.starParentCell.cell) :=
    (subset_insert _ _).trans (subset_insert _ _)
  obtain ⟨S, heS, hS, hSf, hSc⟩ :=
    StratifiedComplex.exists_child hw e.mem_faces h.mem_faces hsub
  obtain ⟨hy, hyS⟩ := mem_pair_and_notMem hpair hx hSf heS
  have hback := (image_update_eq_of_end hw he hpair hx hSf heS).2.2
  have hcell : e.starParentCell.cell.image (Function.update id y w) = e.cell :=
    (image_update_eq_of_end hw he hpair hx e.mem_faces subset_rfl).2.2
  rw [hS, image_insert, image_insert, hcell] at hback
  subst hback
  have hfix : ∀ c ∈ insert a (insert b e.starParentCell.cell),
      Function.update id w y (Function.update id y w c) = c := fun c hc => by
    have hcw : c ≠ w := fun hcw => notMem_of_mem_faces hw h.mem_faces (hcw ▸ hc)
    simp only [Function.update_apply, id_eq]
    split_ifs with h1 h2 <;> simp_all
  have hiff := isTurn_starEdge_iff hw he hpq e hSf (hSc.trans h.card_insert) hy hyS
  rw [hfix a (mem_insert_self _ _), hfix b (mem_insert_of_mem (mem_insert_self _ _))] at hiff
  refine ⟨hiff.2 h, ?_⟩
  have hf : insert (Function.update id y w b) e.cell ∈ (A.starEdge p q w).faces :=
    StratifiedComplex.mem_faces.2
      ((A.starEdge p q w).isSome_of_subset hSf (subset_insert _ _) (insert_nonempty _ _))
  obtain ⟨himg, hc, -⟩ := image_update_eq_of_end hw he hpair hx hf (subset_insert _ _)
  rw [forall_surfaceCell_ne_iff hf hc, ← himg, image_insert,
    (image_update_eq_of_end hw he hpair hx e.mem_faces subset_rfl).1,
    hfix b (mem_insert_of_mem (mem_insert_self _ _))]
  rfl

end End

section Across

variable {e : LineCell (A.starEdge p q w)} (hd : ∀ z ∈ ({p, q} : Finset ℕ), z ∉ e.cell)
include hd

omit hw he in
/-- An edge of a line away from the edge is kept. -/
theorem cell_starParentCell_of_across : w ∉ e.cell ∧ e.starParentCell.cell = e.cell := by
  have hwe : w ∉ e.cell := fun h => by
    have h1 := forall_mem_of_card_eq e.card_starParent (show p ∈ ({p, q} : Finset ℕ) by simp)
      (hd p (by simp)) h q (by simp) hpq.symm
    exact hd q (by simp) h1
  exact ⟨hwe, starParent_of_notMem hwe⟩

/-- The new vertex spans no triangle of a surface with an edge of a line away from the edge. -/
theorem ne_insert_of_across (s : SurfaceCell (A.starEdge p q w)) :
    s.cell ≠ insert w e.cell := by
  intro hs
  obtain ⟨y, hy, hys⟩ := exists_mem_pair_notMem s.mem_faces
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ ({p, q} : Finset ℕ), z ≠ y := by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    exacts [⟨q, by simp, hpq.symm⟩, ⟨p, by simp, hpq⟩]
  have hzs := forall_mem_of_card_eq s.card_starParent hy hys (hs ▸ mem_insert_self w _) z hz hzy
  rw [hs, mem_insert] at hzs
  rcases hzs with h | h
  · simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [ne_new_left hw he h, ne_new_right hw he h]
  · exact hd z hz h

/-- The triangles at an edge of a line away from the edge are kept. -/
theorem sheet_of_across {t : SurfaceCell (A.starEdge p q w)} {a : ℕ}
    (ht : insert a e.cell = t.cell) : a ≠ w ∧ t.starParentCell.cell = insert a e.cell := by
  have haw : a ≠ w := fun h => ne_insert_of_across hw he hpq hd t (h ▸ ht.symm)
  refine ⟨haw, ?_⟩
  rw [SurfaceCell.starParentCell, SurfaceCell.cell_mk, starParent_of_notMem, ht]
  rw [← ht, mem_insert, not_or]
  exact ⟨haw.symm, (cell_starParentCell_of_across hpq hd).1⟩

/-- Steps around an edge of a line away from the edge. -/
theorem step_of_across {a b : ℕ} (h : IsTurn e a b) :
    (a ≠ w → b ≠ w → IsTurn e.starParentCell a b) ∧
      (a = w → b ∈ ({p, q} : Finset ℕ) ∧
        ∀ z ∈ ({p, q} : Finset ℕ), z ≠ b → IsTurn e.starParentCell z b) ∧
      (b = w → a ∈ ({p, q} : Finset ℕ) ∧
        ∀ z ∈ ({p, q} : Finset ℕ), z ≠ a → IsTurn e.starParentCell a z) := by
  have hS := h.mem_faces
  obtain ⟨y, hy, hyS⟩ := exists_mem_pair_notMem hS
  have hiff := (isTurn_starEdge_iff hw he hpq e hS h.card_insert hy hyS).1 h
  have htop : (A.starEdge p q w).IsTop (insert a (insert b e.cell)) := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h.mem_faces
    refine ⟨x, hx, ?_⟩
    have h1 := StratifiedComplex.card_le _ hx
    have h2 := x.1.is_le
    have h3 := h.card_insert
    omega
  have hz : ∀ c, (a = w ∧ c = b) ∨ (b = w ∧ c = a) →
      c ∈ ({p, q} : Finset ℕ) ∧ ∀ z ∈ ({p, q} : Finset ℕ), z ≠ c → z = y := by
    intro c hc
    have hwS : w ∈ insert a (insert b e.cell) := by
      rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hall : ∀ z ∈ ({p, q} : Finset ℕ), z ≠ y → z = c := fun z hz hzy => by
      have hzS := forall_mem_of_card_eq (isTop_starParent htop).2 hy hyS hwS z hz hzy
      simp only [mem_insert] at hzS
      have hzw : z ≠ w := by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [ne_new_left hw he, ne_new_right hw he]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hzS with h' | h' | h' <;>
        first
          | exact h'.trans h2.symm
          | exact absurd (h'.trans h1) hzw
          | exact absurd h' (hd z hz)
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hy hall ⊢
    rcases hy with rfl | rfl
    · obtain rfl := hall.2 hpq.symm
      exact ⟨.inr rfl, fun _ => rfl, fun hne => absurd rfl hne⟩
    · obtain rfl := hall.1 hpq
      exact ⟨.inl rfl, fun hne => absurd rfl hne, fun _ => rfl⟩
  refine ⟨fun ha hb => ?_, fun ha => ?_, fun hb => ?_⟩
  · rwa [Function.update_of_ne ha, Function.update_of_ne hb] at hiff
  · obtain ⟨hb, hall⟩ := hz b (.inl ⟨ha, rfl⟩)
    refine ⟨hb, fun z hz' hzb => ?_⟩
    rw [ha, Function.update_self, Function.update_of_ne (fun h' => h.1 (ha.trans h'.symm))] at hiff
    rw [hall z hz' hzb]
    exact hiff
  · obtain ⟨ha, hall⟩ := hz a (.inr ⟨hb, rfl⟩)
    refine ⟨ha, fun z hz' hza => ?_⟩
    rw [hb, Function.update_self, Function.update_of_ne (fun h' => h.1 (h'.trans hb.symm))] at hiff
    rw [hall z hz' hza]
    exact hiff

/-- A step around an edge of a line away from the edge is one step or two. -/
theorem step_lift_of_across {a b : ℕ} (h : IsTurn e.starParentCell a b) :
    IsTurn e a b ∨ IsTurn e a w ∧ IsTurn e w b := by
  obtain ⟨hwe, hcell⟩ := cell_starParentCell_of_across hpq hd
  have hS := h.mem_faces
  have hcard := h.card_insert
  rw [hcell] at hS hcard
  have hwS := notMem_of_mem_faces hw hS
  have haw : a ≠ w := fun h' => hwS (mem_insert.2 (.inl h'.symm))
  have hbw : b ≠ w := fun h' => hwS (mem_insert_of_mem (mem_insert.2 (.inl h'.symm)))
  by_cases hpqS : {p, q} ⊆ insert a (insert b e.cell)
  swap
  · obtain ⟨y, hy, hyS⟩ := not_subset.1 hpqS
    refine .inl ((isTurn_starEdge_iff hw he hpq e (mem_faces_starEdge.2
      ⟨hpqS, (starParent_of_notMem hwS).symm ▸ hS⟩) hcard hy hyS).2 ?_)
    rwa [Function.update_of_ne haw, Function.update_of_ne hbw]
  have hz : ∀ z ∈ ({p, q} : Finset ℕ), z = a ∨ z = b := fun z hz => by
    have := hpqS hz
    simp only [mem_insert] at this
    rcases this with h' | h' | h'
    exacts [.inl h', .inr h', absurd h' (hd z hz)]
  have hab : ({a, b} : Finset ℕ) = {p, q} :=
    (eq_of_subset_of_card_le (fun z hz' => by simpa using hz z hz')
      (by rw [card_pair hpq]; exact card_le_two)).symm
  have hae : a ∉ e.cell := hcell ▸ h.2.1
  have hbe : b ∉ e.cell := hcell ▸ h.2.2.1
  have hface : ∀ c ∈ ({p, q} : Finset ℕ), ∀ d ∈ ({p, q} : Finset ℕ), d ≠ c → c ∉ e.cell →
      insert c (insert w e.cell) ∈ (A.starEdge p q w).faces ∧
        d ∉ insert c (insert w e.cell) ∧ (insert c (insert w e.cell)).card = 4 := by
    intro c hc d hd' hdc hce
    have hdw : d ≠ w := by
      simp only [mem_insert, mem_singleton] at hd'
      rcases hd' with rfl | rfl
      exacts [ne_new_left hw he, ne_new_right hw he]
    have hcw : c ≠ w := by
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl
      exacts [ne_new_left hw he, ne_new_right hw he]
    have hdS : d ∉ insert c (insert w e.cell) := by simp [hdc, hdw, hd d hd']
    refine ⟨mem_faces_starEdge.2 ⟨fun h' => hdS (h' hd'), ?_⟩, hdS, ?_⟩
    · convert hS using 1
      rw [starParent, if_pos (by simp), erase_insert_of_ne hcw,
        erase_insert hwe, ← hab]
      rw [← hab, mem_insert, mem_singleton] at hc
      ext z
      simp only [mem_union, mem_insert, mem_singleton]
      grind
    · rw [card_insert_of_notMem (by simp [hcw, hce]), card_insert_of_notMem hwe]
      have := e.card_eq
      omega
  have ha : a ∈ ({p, q} : Finset ℕ) := hab ▸ mem_insert_self _ _
  have hb : b ∈ ({p, q} : Finset ℕ) := hab ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hS₁, hb₁, hc₁⟩ := hface a ha b hb h.1.symm hae
  obtain ⟨hS₂, ha₂, hc₂⟩ := hface b hb a ha h.1 hbe
  rw [Finset.insert_comm b w] at hS₂ ha₂ hc₂
  refine .inr ⟨(isTurn_starEdge_iff hw he hpq e hS₁ hc₁ hb hb₁).2 ?_,
    (isTurn_starEdge_iff hw he hpq e hS₂ hc₂ ha ha₂).2 ?_⟩
  · rwa [Function.update_of_ne haw, Function.update_self]
  · rwa [Function.update_of_ne hbw, Function.update_self]

end Across

omit hw in
/-- The edge from which an edge of a line is cut off meets the edge or the edge is away. -/
theorem exists_end_or_across (e : LineCell (A.starEdge p q w)) :
    (∃ x y, ({x, y} : Finset ℕ) = {p, q} ∧ x ∈ e.cell) ∨
      ∀ z ∈ ({p, q} : Finset ℕ), z ∉ e.cell := by
  by_cases hp : p ∈ e.cell
  · exact .inl ⟨p, q, rfl, hp⟩
  by_cases hq : q ∈ e.cell
  · exact .inl ⟨q, p, pair_comm q p, hq⟩
  exact .inr fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

/-- The order of the sheets passes to the edge from which an edge of a line is cut off. -/
theorem IsNextSheet.starParentCell {e : LineCell (A.starEdge p q w)}
    {t t' : SurfaceCell (A.starEdge p q w)} (h : IsNextSheet e t t') :
    IsNextSheet e.starParentCell t.starParentCell t'.starParentCell := by
  obtain ⟨ht, ht', a, b, r, ha, hb, hr, hrb⟩ := h
  refine ⟨starParent_mono ht, starParent_mono ht', ?_⟩
  rcases exists_end_or_across he hpq e with ⟨x, y, hpair, hx⟩ | hd
  · refine ⟨Function.update id w y a, Function.update id w y b, Function.update id w y r, ?_, ?_,
      hr.lift _ fun c d hcd => ?_, (step_of_end hw he hpq hpair hx hrb).1⟩
    · change insert _ (starParent p q w e.cell) = starParent p q w t.cell
      rw [← (image_update_eq_of_end hw he hpair hx e.mem_faces subset_rfl).1,
        ← image_insert, ha]
      exact (image_update_eq_of_end hw he hpair hx t.mem_faces ht).1
    · change insert _ (starParent p q w e.cell) = starParent p q w t'.cell
      rw [← (image_update_eq_of_end hw he hpair hx e.mem_faces subset_rfl).1,
        ← image_insert, hb]
      exact (image_update_eq_of_end hw he hpair hx t'.mem_faces ht').1
    · obtain ⟨h1, h2⟩ := step_of_end hw he hpq hpair hx hcd.1
      exact ⟨h1, h2.1 hcd.2⟩
  · obtain ⟨haw, hta⟩ := sheet_of_across hw he hpq hd ha
    obtain ⟨hbw, htb⟩ := sheet_of_across hw he hpq hd hb
    obtain ⟨hwe, hcell⟩ := cell_starParentCell_of_across hpq hd
    let G := fun c d => IsTurn e.starParentCell c d ∧
      ∀ s : SurfaceCell A, s.cell ≠ insert d e.starParentCell.cell
    let I := fun c => if c = w then ∃ u ∈ ({p, q} : Finset ℕ), Relation.ReflTransGen G a u ∧
      ∀ z ∈ ({p, q} : Finset ℕ), z ≠ u → IsTurn e.starParentCell u z
      else Relation.ReflTransGen G a c
    have hnext : ∀ c d, I c → IsTurn e c d → d ≠ w →
        ∃ u, Relation.ReflTransGen G a u ∧ IsTurn e.starParentCell u d := by
      intro c d hI hcd hdw
      by_cases hcw : c = w
      · simp only [I, if_pos hcw] at hI
        obtain ⟨u, hu, hau, hall⟩ := hI
        obtain ⟨hd', hall'⟩ := (step_of_across hw he hpq hd hcd).2.1 hcw
        refine ⟨u, hau, hall d hd' fun hdu => ?_⟩
        subst hdu
        obtain ⟨z, hz, hzd⟩ : ∃ z ∈ ({p, q} : Finset ℕ), z ≠ d := by
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          exacts [⟨q, by simp, hpq.symm⟩, ⟨p, by simp, hpq⟩]
        exact (hall z hz hzd).not_symm (hall' z hz hzd)
      · simp only [I, if_neg hcw] at hI
        exact ⟨c, hI, (step_of_across hw he hpq hd hcd).1 hcw hdw⟩
    have hI : I r := by
      clear hrb
      induction hr with
      | refl => simp only [I, if_neg haw]; exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        by_cases hdw : d = w
        · obtain ⟨hc, hall⟩ := (step_of_across hw he hpq hd hcd.1).2.2 hdw
          have hcw : c ≠ w := fun h => hcd.1.1 (h.trans hdw.symm)
          simp only [I, if_neg hcw] at ih
          simp only [I, if_pos hdw]
          exact ⟨c, hc, ih, hall⟩
        · obtain ⟨u, hu, hud⟩ := hnext c d ih hcd.1 hdw
          simp only [I, if_neg hdw]
          refine hu.tail ⟨hud, ?_⟩
          have hf : insert d e.cell ∈ (A.starEdge p q w).faces :=
            StratifiedComplex.mem_faces.2 ((A.starEdge p q w).isSome_of_subset hcd.1.mem_faces
              (subset_insert _ _) (insert_nonempty _ _))
          have hwf : w ∉ insert d e.cell := by simp [Ne.symm hdw, hwe]
          have := (forall_surfaceCell_ne_iff hf (by rw [starParent_of_notMem hwf])).1 hcd.2
          rwa [starParent_of_notMem hwf, ← hcell] at this
    obtain ⟨u, hu, hub⟩ := hnext r b hI hrb hbw
    exact ⟨a, b, u, by rw [hcell, hta], by rw [hcell, htb], hu, hub⟩

/-- The order of the sheets at an edge of a line passes to its pieces. -/
theorem isNextSheet_of_starParentCell {e : LineCell (A.starEdge p q w)}
    {t t' : SurfaceCell (A.starEdge p q w)} (ht : e.cell ⊆ t.cell) (ht' : e.cell ⊆ t'.cell)
    (h : IsNextSheet e.starParentCell t.starParentCell t'.starParentCell) :
    IsNextSheet e t t' := by
  obtain ⟨-, -, a, b, r, ha, hb, hr, hrb⟩ := h
  refine ⟨ht, ht', ?_⟩
  rcases exists_end_or_across he hpq e with ⟨x, y, hpair, hx⟩ | hd
  · have hcell : e.starParentCell.cell.image (Function.update id y w) = e.cell :=
      (image_update_eq_of_end hw he hpair hx e.mem_faces subset_rfl).2.2
    refine ⟨Function.update id y w a, Function.update id y w b, Function.update id y w r, ?_, ?_,
      hr.lift _ fun c d hcd => ?_, (step_lift_of_end hw he hpq hpair hx hrb).1⟩
    · rw [← hcell, ← image_insert, ha]
      exact (image_update_eq_of_end hw he hpair hx t.mem_faces ht).2.2
    · rw [← hcell, ← image_insert, hb]
      exact (image_update_eq_of_end hw he hpair hx t'.mem_faces ht').2.2
    · obtain ⟨h1, h2⟩ := step_lift_of_end hw he hpq hpair hx hcd.1
      exact ⟨h1, h2.1 hcd.2⟩
  · obtain ⟨hwe, hcell⟩ := cell_starParentCell_of_across hpq hd
    have hsheet : ∀ {s : SurfaceCell (A.starEdge p q w)} {c : ℕ}, e.cell ⊆ s.cell →
        insert c e.starParentCell.cell = s.starParentCell.cell → insert c e.cell = s.cell := by
      intro s c hs hc
      obtain ⟨d, hd'⟩ : ∃ d, s.cell \ e.cell = {d} := card_eq_one.1 (by
        rw [card_sdiff_of_subset hs]; have := e.card_eq; have := s.card_eq; omega)
      have hsd : insert d e.cell = s.cell := by rw [insert_eq, ← hd', sdiff_union_of_subset hs]
      rw [(sheet_of_across hw he hpq hd hsd).2, hcell] at hc
      rw [hc, hsd]
    have hmid : ∀ {c d}, IsTurn e.starParentCell c d → ∀ {c₀},
        Relation.ReflTransGen (fun u v => IsTurn e u v ∧
          ∀ s : SurfaceCell (A.starEdge p q w), s.cell ≠ insert v e.cell) c₀ c →
        ∃ u, Relation.ReflTransGen (fun u v => IsTurn e u v ∧
          ∀ s : SurfaceCell (A.starEdge p q w), s.cell ≠ insert v e.cell) c₀ u ∧
            IsTurn e u d := by
      intro c d hcd c₀ hc
      rcases step_lift_of_across hw he hpq hd hcd with h | ⟨h1, h2⟩
      · exact ⟨c, hc, h⟩
      · exact ⟨w, hc.tail ⟨h1, ne_insert_of_across hw he hpq hd⟩, h2⟩
    have hr' : Relation.ReflTransGen (fun u v => IsTurn e u v ∧
        ∀ s : SurfaceCell (A.starEdge p q w), s.cell ≠ insert v e.cell) a r := by
      clear hrb
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        obtain ⟨u, hu, hud⟩ := hmid hcd.1 ih
        refine hu.tail ⟨hud, fun s hs => hcd.2 s.starParentCell ?_⟩
        rw [(sheet_of_across hw he hpq hd hs.symm).2, hcell]
    obtain ⟨u, hu, hub⟩ := hmid hrb hr'
    exact ⟨a, b, u, hsheet ht ha, hsheet ht' hb, hu, hub⟩

/-- A marking passes to a piece of its edge. -/
theorem Marking.exists_starEdge (e : LineCell (A.starEdge p q w)) (m : Marking e.starParentCell) :
    ∃ m' : Marking e, ∀ t, m'.number t = m.number (e.starSheetsEquiv hw he hpq t) := by
  refine ⟨⟨(e.starSheetsEquiv hw he hpq).trans m.number, fun t => ?_, fun t t' h => ?_⟩,
    fun t => rfl⟩
  · rw [← sheetSign_starParentCell hw he hpq e t.1 t.2]
    exact m.sheet_eq (e.starSheetsEquiv hw he hpq t)
  · exact m.next_eq _ _ (h.starParentCell hw he hpq)

/-- A marking of a piece is one of the edge. -/
theorem Marking.exists_of_starEdge (e : LineCell (A.starEdge p q w)) (m' : Marking e) :
    ∃ m : Marking e.starParentCell, ∀ t, m.number (e.starSheetsEquiv hw he hpq t) =
      m'.number t := by
  refine ⟨⟨(e.starSheetsEquiv hw he hpq).symm.trans m'.number, fun s => ?_, fun s s' h => ?_⟩,
    fun t => congrArg m'.number ((e.starSheetsEquiv hw he hpq).symm_apply_apply t)⟩
  · obtain ⟨t, rfl⟩ := (e.starSheetsEquiv hw he hpq).surjective s
    change e.label.sheet (m'.number ((e.starSheetsEquiv hw he hpq).symm _)) = _
    rw [Equiv.symm_apply_apply]
    exact (m'.sheet_eq t).trans
      (by rw [← sheetSign_starParentCell hw he hpq e t.1 t.2]; rfl)
  · obtain ⟨t, rfl⟩ := (e.starSheetsEquiv hw he hpq).surjective s
    obtain ⟨t', rfl⟩ := (e.starSheetsEquiv hw he hpq).surjective s'
    change m'.number ((e.starSheetsEquiv hw he hpq).symm _) =
      finRotate _ (m'.number ((e.starSheetsEquiv hw he hpq).symm _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact m'.next_eq t t' (isNextSheet_of_starParentCell hw he hpq t.2 t'.2 h)

end DefectTQFT
