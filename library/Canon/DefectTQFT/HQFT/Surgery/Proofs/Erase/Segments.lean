/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Slots

/-!
# The kept segments of the page of the coupons

The coupons and passing strands of the part of the graph that is kept, read in the labels of the
part, give the page of the coupons of its drawing: its rows are those of the whole drawing without
the dropped labels, and its coupons begin at the ranks of their first slots.

## Main definitions

* `ShortProofs.SurgeryHQFT.keptSegments I segs`: the segments of the part.

## Main results

* `ShortProofs.SurgeryHQFT.layerTop_keptSegments`, `layerBottom_keptSegments`: their rows.
* `ShortProofs.SurgeryHQFT.countP_take_firstSlot`: where their coupons begin.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P Pu : Filling S φ}
  {j : P.bare.W → Pu.bare.W} (I : P.GraphImage Pu j) {l : ℕ}

/-- A label of the part, read in the whole graph. -/
def liftLabel : P.graph.Arc ⊕ Fin l → Pu.graph.Arc ⊕ Fin l :=
  Sum.map (arcImage I) id

/-- A kept coupon or passing strand, in the labels of the part. -/
def keptSegment : Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l)) →
    Option (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l))) :=
  open Classical in
  Sum.elim (fun c => if h : ∃ c', I.index c' = c then some (.inl h.choose) else none) fun b =>
    Sum.elim (fun a => if h : ∃ a', arcImage I a' = a then some (.inr (b.1, .inl h.choose))
      else none) (fun i => some (.inr (b.1, .inr i))) b.2

/-- The segments of the part. -/
def keptSegments (segs : List (Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l)))) :
    List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l))) :=
  segs.filterMap (keptSegment I)

/-- Reading labels of the part in the whole graph is injective. -/
theorem liftLabel_injective : Function.Injective (liftLabel I (l := l)) :=
  (arcImage_injective I).sumMap Function.injective_id

/-- A coupon is kept exactly if it is an image. -/
theorem keptLabel_coupon (c : Fin Pu.graph.coupons) (i : Fin (Pu.graph.size c)) :
    keptLabel I (l := l) (.inl ⟨c, i⟩) = decide (∃ c', I.index c' = c) :=
  rfl

/-- A kept coupon in the segments of the part. -/
theorem keptSegment_index (c : Fin P.graph.coupons) :
    keptSegment I (l := l) (.inl (I.index c)) = some (.inl c) := by
  have h : ∃ c', I.index c' = I.index c := ⟨c, rfl⟩
  simp only [keptSegment, Sum.elim_inl, dif_pos h, I.index_injective h.choose_spec]

/-- Other coupons are dropped. -/
theorem keptSegment_inl_none {c : Fin Pu.graph.coupons} (h : ¬∃ c', I.index c' = c) :
    keptSegment I (l := l) (.inl c) = none :=
  dif_neg h

/-- A kept passing strand in the segments of the part. -/
theorem keptSegment_arcImage (g : G) (a : P.graph.Arc) :
    keptSegment I (l := l) (.inr (g, .inl (arcImage I a))) = some (.inr (g, .inl a)) := by
  have h : ∃ a', arcImage I a' = arcImage I a := ⟨a, rfl⟩
  simp only [keptSegment, Sum.elim_inl, Sum.elim_inr, dif_pos h,
    arcImage_injective I h.choose_spec]

/-- Other passing strands are dropped. -/
theorem keptSegment_inr_none (g : G) {a : Pu.graph.Arc} (h : ¬∃ a', arcImage I a' = a) :
    keptSegment I (l := l) (.inr (g, .inl a)) = none :=
  dif_neg h

/-- The coupons of the part in its segments are the kept ones. -/
theorem mem_coupons_keptSegments (segs : List (Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l))))
    (c : Fin P.graph.coupons) :
    c ∈ (keptSegments I segs).filterMap Sum.getLeft? ↔
      I.index c ∈ segs.filterMap Sum.getLeft? := by
  simp only [keptSegments, List.mem_filterMap, Sum.getLeft?_eq_some_iff]
  constructor
  · rintro ⟨-, ⟨o, ho, e⟩, rfl⟩
    rcases o with c' | ⟨g, b⟩
    · simp only [keptSegment, Sum.elim_inl] at e
      split at e
      · rename_i h
        exact ⟨_, ho, by rw [← Sum.inl_injective (Option.some_injective _ e), h.choose_spec]⟩
      · simp at e
    · rcases b with a | i <;> simp [keptSegment] at e
  · rintro ⟨o, ho, rfl⟩
    exact ⟨_, ⟨_, ho, keptSegment_index I c⟩, rfl⟩

/-- **Every coupon of the part is drawn once.** -/
theorem keptSegments_perm {segs : List (Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l)))}
    (h : (segs.filterMap Sum.getLeft?).Perm (List.finRange Pu.graph.coupons)) :
    ((keptSegments I segs).filterMap Sum.getLeft?).Perm (List.finRange P.graph.coupons) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun c => ?_
  · have hnd := h.nodup_iff.2 (List.nodup_finRange _)
    rw [keptSegments, List.filterMap_filterMap]
    have e : ∀ o : Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l)),
        ((keptSegment I o).bind Sum.getLeft?) =
          (o.getLeft?).bind fun c => (keptSegment I (l := l) (.inl c)).bind Sum.getLeft? := by
      rintro (c | ⟨g, a | i⟩)
      · rfl
      · simp only [keptSegment, Sum.elim_inr, Sum.elim_inl, Sum.getLeft?_inr, Option.bind_none]
        split <;> rfl
      · rfl
    rw [List.filterMap_congr fun o _ => e o, ← List.filterMap_filterMap]
    refine hnd.filterMap fun c c' d hd hd' => ?_
    simp only [keptSegment, Sum.elim_inl, Option.mem_def] at hd hd'
    split at hd
    · split at hd'
      · rename_i h h'
        simp only [Option.bind_some, Sum.getLeft?_inl, Option.some.injEq] at hd hd'
        rw [← h.choose_spec, ← h'.choose_spec, hd, hd']
      · simp at hd'
    · simp at hd
  · exact iff_of_true ((mem_coupons_keptSegments I segs c).2 (h.mem_iff.2 (List.mem_finRange _)))
      (List.mem_finRange c)

variable (shift : Fin Pu.graph.coupons → G)

/-- The labels of a kept coupon are those of the part, all kept; those of another are dropped. -/
theorem filter_coupon_labels {m : Fin P.graph.coupons → List (G × P.graph.Arc)}
    {mu : Fin Pu.graph.coupons → List (G × Pu.graph.Arc)}
    (himage : ∀ c, mu (I.index c) = (m c).map (Prod.map id (arcImage I)))
    (hkept : ∀ c, ∀ b ∈ mu c, keptLabel I (l := l) (.inl b.2) = decide (∃ c', I.index c' = c))
    (c : Fin Pu.graph.coupons) :
    (((mu c).map (Prod.map id Sum.inl)).map (moveLabel (shift c))).filter
        (fun b => keptLabel I (l := l) b.2) =
      match keptSegment I (l := l) (.inl c) with
      | some (.inl c') => (((m c').map (Prod.map id Sum.inl)).map
          (moveLabel (shift (I.index c')))).map (Prod.map id (liftLabel I))
      | _ => [] := by
  by_cases h : ∃ c', I.index c' = c
  · obtain ⟨c', rfl⟩ := h
    rw [keptSegment_index, List.filter_eq_self.2]
    · simp [himage, List.map_map, Function.comp_def, moveLabel, liftLabel]
    · simp only [List.mem_map]
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      simpa [moveLabel] using hkept _ b hb
  · rw [keptSegment_inl_none I h]
    refine List.filter_eq_nil_iff.2 ?_
    simp only [List.mem_map]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    simp [moveLabel, hkept _ b hb, h]

/-- A passing strand is kept with its label. -/
theorem filter_passing_label (b : G × (Pu.graph.Arc ⊕ Fin l)) :
    [b].filter (fun b => keptLabel I (l := l) b.2) =
      match keptSegment I (.inr b) with
      | some (.inr b') => [Prod.map id (liftLabel I) b']
      | _ => [] := by
  obtain ⟨g, a | i⟩ := b
  · by_cases h : ∃ a', arcImage I a' = a
    · obtain ⟨a', rfl⟩ := h
      have hk := (keptLabel_inl_iff I (l := l) _).2 ⟨a', rfl⟩
      rw [keptSegment_arcImage]
      simp [hk, liftLabel]
    · have hk : keptLabel I (l := l) (.inl a) = false :=
        Bool.eq_false_iff.2 fun e => h ((keptLabel_inl_iff I a).1 e)
      rw [keptSegment_inr_none I g h]
      simp [hk]
  · simp [keptSegment, keptLabel, liftLabel]

/-- **The rows of the part**, for the inputs or the outputs, are the rows without the dropped
labels. -/
theorem layer_keptSegments {m : Fin P.graph.coupons → List (G × P.graph.Arc)}
    {mu : Fin Pu.graph.coupons → List (G × Pu.graph.Arc)}
    (himage : ∀ c, mu (I.index c) = (m c).map (Prod.map id (arcImage I)))
    (hkept : ∀ c, ∀ b ∈ mu c, keptLabel I (l := l) (.inl b.2) = decide (∃ c', I.index c' = c)) :
    ∀ segs : List (Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l))),
      (layerTop (fun c => (m c).map (Prod.map id Sum.inl)) (shift ∘ I.index)
          (keptSegments I segs)).map (Prod.map id (liftLabel I)) =
        (layerTop (fun c => (mu c).map (Prod.map id Sum.inl)) shift segs).filter
          fun b => keptLabel I b.2
  | [] => rfl
  | .inl c :: r => by
    have ih := layer_keptSegments himage hkept r
    rw [layerTop, List.filter_append, filter_coupon_labels I shift himage hkept c, ← ih,
      keptSegments, List.filterMap_cons]
    by_cases h : ∃ c', I.index c' = c
    · obtain ⟨c', rfl⟩ := h
      rw [keptSegment_index]
      simp [layerTop, keptSegments]
    · rw [keptSegment_inl_none I h]
      simp [keptSegments]
  | .inr b :: r => by
    have ih := layer_keptSegments himage hkept r
    rw [layerTop, List.filter_append, filter_passing_label I b, ← ih, keptSegments,
      List.filterMap_cons]
    obtain ⟨g, a | i⟩ := b
    · by_cases h : ∃ a', arcImage I a' = a
      · obtain ⟨a', rfl⟩ := h
        rw [keptSegment_arcImage]
        simp [layerTop, keptSegments]
      · rw [keptSegment_inr_none I g h]
        simp [keptSegments]
    · simp [keptSegment, layerTop, keptSegments]

/-- The outputs of a row are read as the inputs of the other side. -/
theorem layerBottom_eq_layerTop {ι : Type} {n : ℕ} (outputs : Fin n → List (G × ι))
    (shift : Fin n → G) : ∀ segs : List (Fin n ⊕ (G × ι)),
      layerBottom outputs shift segs = layerTop outputs shift segs
  | [] => rfl
  | .inl _ :: r => congrArg (_ ++ ·) (layerBottom_eq_layerTop outputs shift r)
  | .inr _ :: r => congrArg (_ ++ ·) (layerBottom_eq_layerTop outputs shift r)

/-- **The row above the word of the part.** -/
theorem layerTop_keptSegments
    (segs : List (Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l)))) :
    (layerTop P.drawnInputs (shift ∘ I.index) (keptSegments I segs)).map
        (Prod.map id (liftLabel I)) =
      (layerTop Pu.drawnInputs shift segs).filter fun b => keptLabel I b.2 :=
  layer_keptSegments I shift (m := P.colouring.inputs) (mu := Pu.colouring.inputs)
    (inputs_image I) (fun c b hb => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      exact keptLabel_coupon I c i) segs

/-- **The row below the word of the part.** -/
theorem layerBottom_keptSegments
    (segs : List (Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l)))) :
    (layerBottom P.drawnOutputs (shift ∘ I.index) (keptSegments I segs)).map
        (Prod.map id (liftLabel I)) =
      (layerBottom Pu.drawnOutputs shift segs).filter fun b => keptLabel I b.2 := by
  rw [layerBottom_eq_layerTop, layerBottom_eq_layerTop]
  exact layer_keptSegments I shift (m := P.colouring.outputs) (mu := Pu.colouring.outputs)
    (outputs_image I) (fun c b hb => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      rw [← keptLabel_perm I (Pu.graph.perm.symm ⟨c, i⟩), Equiv.apply_symm_apply]
      exact keptLabel_coupon I c i) segs

/-- **A coupon of the part begins after as many slots as kept ones precede it.** -/
theorem countP_take_firstSlot (c : Fin P.graph.coupons) :
    ∀ segs : List (Fin Pu.graph.coupons ⊕ (G × (Pu.graph.Arc ⊕ Fin l))),
      .inl (I.index c) ∈ segs →
        ((layerTop Pu.drawnInputs shift segs).take (Pu.firstSlot segs (I.index c))).countP
            (fun b => keptLabel I b.2) = P.firstSlot (keptSegments I segs) c
  | [], h => by simp at h
  | .inl c₀ :: r, h => by
    have hlab := filter_coupon_labels I (l := l) shift (m := P.colouring.inputs)
      (mu := Pu.colouring.inputs) (inputs_image I) (fun c b hb => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
        exact keptLabel_coupon I c i) c₀
    by_cases hc : c₀ = I.index c
    · subst hc
      rw [Filling.firstSlot, if_pos rfl, List.take_zero, keptSegments, List.filterMap_cons,
        keptSegment_index, Filling.firstSlot, if_pos rfl]
      rfl
    · have h' : Sum.inl (I.index c) ∈ r := by simpa [Ne.symm hc] using h
      have ih := countP_take_firstSlot c r h'
      rw [Filling.firstSlot, if_neg hc, layerTop, List.take_append,
        List.take_of_length_le (by simp [Filling.length_drawnInputs]), List.countP_append,
        List.countP_eq_length_filter,
        show Pu.drawnInputs c₀ = (Pu.colouring.inputs c₀).map (Prod.map id Sum.inl) from rfl, hlab]
      simp only [List.length_map, Colouring.inputs, List.length_ofFn, Nat.add_sub_cancel_left, ih,
        keptSegments, List.filterMap_cons]
      by_cases h₀ : ∃ c', I.index c' = c₀
      · obtain ⟨c', rfl⟩ := h₀
        rw [keptSegment_index]
        simp only [Filling.firstSlot, if_neg fun e => hc (congrArg I.index e)]
        simp
      · rw [keptSegment_inl_none I h₀]
        simp
  | .inr b :: r, h => by
    have ih := countP_take_firstSlot c r (by simpa using h)
    rw [Filling.firstSlot, layerTop, List.take_append,
      List.take_of_length_le (by simp), List.countP_append, List.countP_eq_length_filter,
      filter_passing_label I b]
    simp only [List.length_singleton, Nat.add_sub_cancel_left, ih, keptSegments,
      List.filterMap_cons]
    obtain ⟨g, a | i⟩ := b
    · by_cases h₀ : ∃ a', arcImage I a' = a
      · obtain ⟨a', rfl⟩ := h₀
        rw [keptSegment_arcImage]
        simp [Filling.firstSlot]
      · rw [keptSegment_inr_none I g h₀]
        simp
    · simp [keptSegment, Filling.firstSlot]

/-- The rank of a slot counts the kept ones before it. -/
theorem slotRank_eq_countP {ι : Type*} (f : ι → Bool) (T : List ι) {n : ℕ} (hT : T.length = n) :
    ∀ p ≤ n, slotRank (fun i : Fin n => f (T[i.val]'(hT.symm ▸ i.isLt))) p = (T.take p).countP f
  | 0, _ => by simp [slotRank_zero]
  | p + 1, hp => by
    rw [slotRank_succ _ ⟨p, hp⟩, slotRank_eq_countP f T hT p (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega), Option.toList_some, List.countP_append,
      List.countP_singleton]

end ShortProofs.SurgeryHQFT
