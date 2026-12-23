/-
Evaluating along nested arcs on the circle.
-/
import Canon.BlobComplex.Circle.Evaluation

/-!
# Evaluation along nested arcs

Evaluating along an arc `S` and then along a larger arc `T` is evaluating along `T`: the
composite of a chain may be computed by composing a part of it first.
-/

open CategoryTheory Function UnitAddCircle

universe u v w

noncomputable section

namespace BlobComplex.Circle

open Classical

namespace Marking

variable {C : Type u} [Category.{v} C] {M M' : Marking C} {x : UnitAddCircle}

/-- The word of the label at a point, one away from the marked points. -/
def wordAt (f : M.Labels) (p : UnitAddCircle) : ArrowWord C :=
  if h : p ∈ M.points then ArrowWord.mk (f ⟨p, h⟩) else 1

/-- The composite along a segment as a product of words. -/
def segmentWord (f : M.Labels) (x : UnitAddCircle) (ℓ : ℝ) : ArrowWord C :=
  ArrowWord.mk (𝟙 (M.after x)) * ((M.inner x ℓ).map fun t : ℝ => wordAt f (x + (t : UnitAddCircle))).prod

theorem mk_segment (f : M.Labels) (x : UnitAddCircle) (ℓ : ℝ) (hx : x ∉ M.points) (h0 : 0 ≤ ℓ)
    (hℓ : ℓ < 1) (hy : x + (ℓ : UnitAddCircle) ∉ M.points) :
    ArrowWord.mk (M.segment x ℓ hx h0 hℓ hy f) = segmentWord f x ℓ := by
  unfold segment segmentWord
  erw [ArrowWord.mk_comp_eqToHom, ArrowWord.mk_chainComp]
  congr 2
  conv_rhs => rw [← List.ofFn_get (M.inner x ℓ), List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  erw [ArrowWord.mk_eqToHom_comp]
  simp only [Function.comp_apply]
  rw [wordAt, dif_pos (M.add_mem_points_of_mem_inner ((M.inner x ℓ).get_mem i))]
  rfl

omit [Category.{v} C] in
theorem inner_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1)
    (hx : x + (a : UnitAddCircle) ∉ M.points) :
    M.inner x (a + b) = M.inner x a ++ (M.inner (x + ↑a) b).map (· + a) := by
  have hne : ∀ p ∈ M.points, offset x p ≠ a := fun p hp e => hx (by rw [← e, add_offset]; exact hp)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
  · refine List.pairwise_append.2 ⟨Finset.pairwise_sort _ _,
      (Finset.pairwise_sort _ _).map _ fun s t h => add_le_add h le_rfl, fun s hs t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨⟨p, -, rfl⟩, hs⟩ := M.mem_inner.1 hs
    obtain ⟨⟨q, -, rfl⟩, -⟩ := M.mem_inner.1 hu
    linarith [offset_nonneg (x + (a : UnitAddCircle)) q]
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun t => ?_
    · refine List.nodup_append.2 ⟨Finset.sort_nodup _ _,
        (Finset.sort_nodup _ _).map (add_left_injective a), fun s hs t ht e => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨⟨p, -, rfl⟩, hs⟩ := M.mem_inner.1 hs
      obtain ⟨⟨q, -, rfl⟩, -⟩ := M.mem_inner.1 hu
      linarith [offset_nonneg (x + (a : UnitAddCircle)) q]
    · simp only [List.mem_append, List.mem_map]
      constructor
      · intro h
        obtain ⟨⟨p, hp, rfl⟩, h⟩ := M.mem_inner.1 h
        rcases lt_or_gt_of_ne (hne p hp) with h' | h'
        · exact Or.inl (M.mem_inner.2 ⟨⟨p, hp, rfl⟩, h'⟩)
        · refine Or.inr ⟨_, M.mem_inner.2 ⟨⟨p, hp, rfl⟩, ?_⟩, ?_⟩ <;>
            rw [offset_add_left h'.le ha] <;> linarith
      · rintro (h | ⟨u, hu, rfl⟩)
        · obtain ⟨e, h⟩ := M.mem_inner.1 h
          exact M.mem_inner.2 ⟨e, by linarith⟩
        · obtain ⟨⟨p, hp, rfl⟩, hu⟩ := M.mem_inner.1 hu
          refine M.mem_inner.2 ⟨⟨p, hp, ?_⟩, by linarith⟩
          refine offset_eq (by linarith [offset_nonneg (x + (a : UnitAddCircle)) p]) (by linarith) ?_
          rw [add_comm _ a, ← add_coe_add, add_offset]

/-- Consecutive segments compose. -/
theorem segmentWord_add (f : M.Labels) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1)
    (hx : x ∉ M.points) (hxa : x + (a : UnitAddCircle) ∉ M.points) :
    segmentWord f x (a + b) = segmentWord f x a * segmentWord f (x + ↑a) b := by
  have h1 := mk_segment f x a hx ha (by linarith) hxa
  have h2 : segmentWord f x a * ArrowWord.mk (𝟙 (M.after (x + ↑a))) = segmentWord f x a := by
    rw [← h1, ArrowWord.mk_mul_mk, Category.comp_id]
  conv_rhs => rw [show segmentWord f (x + ↑a) b = ArrowWord.mk (𝟙 (M.after (x + ↑a))) *
    ((M.inner (x + ↑a) b).map fun t : ℝ => wordAt f (x + ↑a + (t : UnitAddCircle))).prod from rfl,
    ← mul_assoc, h2]
  rw [segmentWord, segmentWord, inner_add ha hb hab hxa, List.map_append, List.prod_append,
    List.map_map, ← mul_assoc]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [add_coe_add, add_comm t a]

/-- Markings and labels that agree on a segment have the same composite along it. -/
theorem segmentWord_congr {f : M.Labels} {f' : M'.Labels} {ℓ : ℝ} (h : M.after x = M'.after x)
    (hi : M.inner x ℓ = M'.inner x ℓ)
    (hw : ∀ t ∈ M.inner x ℓ, wordAt f (x + (t : UnitAddCircle)) = wordAt f' (x + (t : UnitAddCircle))) :
    segmentWord f x ℓ = segmentWord f' x ℓ := by
  rw [segmentWord, segmentWord, h, ← hi, List.map_congr_left hw]

variable {J : Arc} {hJ : M.Avoids J} (f : M.Labels)

omit [Category.{v} C] in
theorem collapse_after_of_eq (h : x = J.start ∨ J.length ≤ offset J.start x) (hx : x ∉ M.points) :
    (M.collapse J hJ).after x = M.after x := by
  have hx' : x ∉ (M.collapse J hJ).points := fun hp => hx ((mem_collapse_points_iff h).1 hp)
  rw [after_of_notMem _ hx', after_of_notMem _ hx, collapse_at' h hx']

theorem mk_collapseLabels_mid :
    wordAt (M.collapseLabels J hJ f) J.mid = segmentWord f J.start J.length := by
  rw [wordAt, dif_pos (show J.mid ∈ (M.collapse J hJ).points from M.mid_mem_collapsePoints J),
    collapseLabels, collapseLabelsWith, dif_pos rfl,
    ArrowWord.mk_eqToHom_comp_comp, mk_segment]

theorem mk_collapseLabels_of_lt (h : J.length < offset J.start x) :
    wordAt (M.collapseLabels J hJ f) x = wordAt f x := by
  have hne : x ≠ J.mid := fun e => by
    rw [e, J.offset_mid] at h
    linarith [J.length_pos]
  unfold wordAt
  by_cases hx : x ∈ M.points
  · rw [dif_pos ((mem_collapse_points_iff (Or.inr h.le)).2 hx), dif_pos hx, collapseLabels, collapseLabelsWith,
      dif_neg hne, ArrowWord.mk_eqToHom_comp_comp]
  · rw [dif_neg fun hp => hx ((mem_collapse_points_iff (Or.inr h.le)).1 hp), dif_neg hx]

/-- A segment outside the arc keeps its composite. -/
theorem segmentWord_collapse_outside {ℓ : ℝ} (hx : x ∉ M.points)
    (hstart : x = J.start ∨ J.length ≤ offset J.start x)
    (hout : ∀ p, offset x p < ℓ → p ≠ x → J.length < offset J.start p) :
    segmentWord (M.collapseLabels J hJ f) x ℓ = segmentWord f x ℓ := by
  have hx' : x ∉ (M.collapse J hJ).points := fun hp => hx ((mem_collapse_points_iff hstart).1 hp)
  have hi : (M.collapse J hJ).inner x ℓ = M.inner x ℓ := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
      (Finset.pairwise_sort _ _) ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (Finset.sort_nodup _ _)).2 fun t => ?_)
    show t ∈ (M.collapse J hJ).inner x ℓ ↔ t ∈ M.inner x ℓ
    simp only [mem_inner]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨⟨p, (mem_collapse_points_iff (Or.inr (hout p h fun e => hx' (e ▸ hp)).le)).1 hp, rfl⟩, h⟩
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨⟨p, (mem_collapse_points_iff (Or.inr (hout p h fun e => hx (e ▸ hp)).le)).2 hp, rfl⟩, h⟩
  refine segmentWord_congr (collapse_after_of_eq hstart hx) hi fun t ht => ?_
  obtain ⟨⟨p, hp, rfl⟩, h⟩ := (M.collapse J hJ).mem_inner.1 ht
  rw [add_offset]
  exact mk_collapseLabels_of_lt f (hout p h fun e => hx' (e ▸ hp))

/-- Along the arc itself the collapsed marking has the same composite. -/
theorem segmentWord_collapse_self :
    segmentWord (M.collapseLabels J hJ f) J.start J.length = segmentWord f J.start J.length := by
  have hi : (M.collapse J hJ).inner J.start J.length = [J.length / 2] := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) (by simp)
      ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by simp)).2 fun t => ?_)
    show t ∈ (M.collapse J hJ).inner J.start J.length ↔ t ∈ [J.length / 2]
    simp only [mem_inner, List.mem_singleton]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      rcases M.mem_collapsePoints.1 hp with rfl | ⟨-, h'⟩
      · exact J.offset_mid
      · linarith
    · rintro rfl
      exact ⟨⟨_, M.mid_mem_collapsePoints J, J.offset_mid⟩, half_lt_self J.length_pos⟩
  rw [segmentWord, hi, List.map_singleton, List.prod_singleton, mk_collapseLabels_mid,
    collapse_after_of_eq (Or.inl rfl) hJ.1]
  rw [segmentWord, ← mul_assoc, ArrowWord.mk_mul_mk, Category.comp_id]

end Marking

section Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

omit [Category.{v} C] [Preadditive C] in
/-- Markings with the same points and objects are equal. -/
theorem Marking.ext' {M M' : Marking C} (h : M.points = M'.points)
    (hl : ∀ x hx hx', M.at' x hx = M'.at' x hx') : M = M' := by
  obtain ⟨P, l⟩ := M
  obtain ⟨P', l'⟩ := M'
  obtain rfl : P = P' := h
  congr 1
  exact LocallyConstant.ext fun x => hl x.1 (fun hm => x.2 hm) (fun hm => x.2 hm)

/-- Labelled markings with the same points, objects and words give equal fields. -/
theorem Marking.field_ext {M M' : Marking C} {f : M.Labels} {f' : M'.Labels}
    (h : M.points = M'.points) (hl : ∀ x hx hx', M.at' x hx = M'.at' x hx')
    (hw : ∀ x ∈ M.points, Marking.wordAt f x = Marking.wordAt f' x) :
    M.field k f = M'.field k f' := by
  obtain rfl := Marking.ext' h hl
  congr 1
  funext p
  have := hw p.1 p.2
  rw [Marking.wordAt, Marking.wordAt, dif_pos p.2, dif_pos p.2] at this
  exact ArrowWord.mk_injective this

/-- Evaluating along a smaller arc first does not change the evaluation along a larger one. -/
theorem evaluateWithin_evaluateWithin_field {S T : Arc} (hST : S.toSet ⊆ T.toSet) {M : Marking C}
    (hS : M.Avoids S) (hT : M.Avoids T) (f : M.Labels) :
    evaluateWithin k T (evaluateWithin k S (M.field k f)) = evaluateWithin k T (M.field k f) := by
  have ha₀ := offset_nonneg T.start S.start
  have hS₀ := S.length_pos
  have hT₀ := T.length_pos
  have hT₁ := T.length_lt_one
  have hle := Arc.offset_add_length_le hST
  set a := offset T.start S.start with ha
  have hsub : ∀ {p : UnitAddCircle}, offset S.start p ≤ S.length → offset T.start p ≤ T.length :=
    fun h => Arc.mem_toSet.1 (hST (Arc.mem_toSet.2 h))
  have hsub' : ∀ {p : UnitAddCircle}, T.length < offset T.start p → S.length < offset S.start p :=
    fun h => not_le.1 fun h' => (not_le.2 h) (hsub h')
  have hs : T.start + (a : UnitAddCircle) = S.start := add_offset _ _
  have houtS : ∀ {p : UnitAddCircle}, offset T.start p = 0 ∨ T.length ≤ offset T.start p →
      p = S.start ∨ S.length ≤ offset S.start p := fun {p} h => by
    rcases h with h | h
    · rcases ha₀.lt_or_eq with h' | h'
      · refine Or.inr ?_
        rw [← hs, offset_add_left_of_lt (h ▸ h') (by linarith), h]
        linarith
      · exact Or.inl ((offset_injective T.start) (h.trans h'))
    · rw [← hs, offset_add_left (x := T.start) (y := p) (by linarith) ha₀]
      exact Or.inr (by linarith)
  have hTs : T.start = S.start ∨ S.length ≤ offset S.start T.start :=
    houtS (Or.inl (offset_self _))
  have hTf : T.finish = S.start ∨ S.length ≤ offset S.start T.finish :=
    houtS (Or.inr T.offset_finish.ge)
  have hT' : (M.collapse S hS).Avoids T :=
    ⟨fun h => hT.1 ((Marking.mem_collapse_points_iff hTs).1 h),
      fun h => hT.2 ((Marking.mem_collapse_points_iff hTf).1 h)⟩
  rw [evaluateWithin_field k hS, evaluateWithin_field k hT', evaluateWithin_field k hT]
  refine Marking.field_ext k ?_ (fun x hx hx' => ?_) fun x hx => ?_
  · ext p
    simp only [Marking.collapse, Marking.mem_collapsePoints]
    refine or_congr_right (and_congr_left fun h => ?_)
    have := Marking.mem_collapse_points_iff (hJ := hS) (Or.inr (hsub' h).le) (x := p)
    simpa only [Marking.collapse, Marking.mem_collapsePoints] using this
  · rcases le_or_gt (offset T.start x) T.length with h | h
    · rcases lt_or_ge (offset T.start x) (T.length / 2) with h' | h'
      · rw [Marking.collapse_at'_left h', Marking.collapse_at'_left h',
          Marking.collapse_after_of_eq hTs hT.1]
      · rw [Marking.collapse_at'_right h' h, Marking.collapse_at'_right h' h,
          Marking.collapse_after_of_eq hTf hT.2]
    · rw [Marking.collapse_at' (Or.inr h.le), Marking.collapse_at' (Or.inr h.le),
        Marking.collapse_at' (Or.inr (hsub' h).le)]
  · rcases (Marking.mem_collapsePoints _).1 hx with rfl | ⟨-, h⟩
    · rw [Marking.mk_collapseLabels_mid, Marking.mk_collapseLabels_mid]
      obtain ⟨b, hb⟩ : ∃ b, b = T.length - a - S.length := ⟨_, rfl⟩
      have hb₀ : 0 ≤ b := by linarith
      have hss : S.start ∉ (M.collapse S hS).points :=
        fun h => hS.1 ((Marking.mem_collapse_points_iff (Or.inl rfl)).1 h)
      have hsf : S.finish ∉ (M.collapse S hS).points :=
        fun h => hS.2 ((Marking.mem_collapse_points_iff (Or.inr S.offset_finish.ge)).1 h)
      have split : ∀ {N : Marking C} (g : N.Labels), N.Avoids T → S.start ∉ N.points →
          S.finish ∉ N.points → Marking.segmentWord g T.start T.length =
          Marking.segmentWord g T.start a * (Marking.segmentWord g S.start S.length *
            Marking.segmentWord g S.finish b) := fun {N} g hN hN₁ hN₂ => by
        rw [show T.length = a + (S.length + b) by rw [hb]; ring,
          Marking.segmentWord_add g ha₀ (by linarith) (by linarith) hN.1 (by rw [hs]; exact hN₁),
          hs, Marking.segmentWord_add g hS₀.le hb₀ (by linarith) hN₁ hN₂]
      rw [split _ hT' hss hsf, split f hT hS.1 hS.2, Marking.segmentWord_collapse_self]
      have hstart : ∀ p, offset T.start p < a → S.length < offset S.start p := fun p hp => by
        rw [← hs, offset_add_left_of_lt hp (by linarith)]
        linarith [offset_nonneg T.start p]
      rw [Marking.segmentWord_collapse_outside f hT.1 hTs fun p hp _ => hstart p hp,
        Marking.segmentWord_collapse_outside f hS.2 (Or.inr S.offset_finish.ge)
          fun p hp hne => ?_]
      have hp₀ := offset_nonneg S.finish p
      rw [offset_eq (t := S.length + offset S.finish p) (by linarith) (by linarith)
        (by rw [← add_coe_add, add_offset])]
      linarith [offset_pos hne]
    · rw [Marking.mk_collapseLabels_of_lt _ h, Marking.mk_collapseLabels_of_lt _ h,
        Marking.mk_collapseLabels_of_lt _ (hsub' h)]

end Linear

end BlobComplex.Circle
