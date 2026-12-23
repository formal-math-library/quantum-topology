/-
The cells of a child that have a new face, as they are seen on the surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Lemmas.Manifold3.Pattern.CutRegionSquares

/-!
# Cells with a new face

Seen on the surface a cell of a child with a new face lies inside the fine pattern, or is the
junction of two consecutive boundary faces with the label between them, or the corner of a
boundary face with the two adjacent labels at a change, or the square where the rim crosses a
cusp.

## Main results

* `Manifold3.Pattern.CutRegion.IsCellular.cell_new_cases`: **the four kinds**.
* `Manifold3.Pattern.CutRegion.junction_injective`,
  `Manifold3.Pattern.CutRegion.corner_injective`: a junction and a corner know their position.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} {S : CutRegion σ L} {v : V}

/-- At one vertex the faces are told apart by what they are seen as. -/
theorem faceAt_ext {a b : S.FaceAt v} (h : S.base a.1 = S.base b.1) : a = b :=
  Subtype.ext (S.base_injective (a.2.trans b.2.symm) h)

/-- Faces at one vertex that are neighbours on the surfaces are neighbours. -/
theorem graphAt_adj_iff {a b : S.FaceAt v} :
    (S.graphAt v).Adj a b ↔ S.model.Adj (S.base a.1) (S.base b.1) :=
  S.childAdj_iff_model.trans (and_iff_right (a.2.trans b.2.symm))

/-- **A cell with a new face** is inside the pattern, a junction, a corner or a crossing. -/
theorem IsCellular.cell_new_cases (hS : S.IsCellular) {s : Set (S.FaceAt v)}
    (hs : IsCell (S.graphAt v) s) (hr : ∃ a ∈ s, a.1.isRight) :
    (∀ a ∈ s, ∃ q, S.base a.1 = .inr q) ∨
      (∃ x, S.base '' (Subtype.val '' s) =
        {.inl (S.region.faceLabel S.label x), .inr (S.region.faceBoundary x),
          .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))}) ∨
      (∃ x, S.region.faceLabel S.label x ≠
          S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) ∧
        ∃ u u', S.region.faceLabel S.label x = .inl u ∧
          S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) = .inl u' ∧
          D.Adj u u' ∧ S.base '' (Subtype.val '' s) =
            {.inl (S.region.faceLabel S.label x),
              .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)),
              .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))}) ∨
      ∃ x, S.region.faceLabel S.label x ≠
          S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) ∧
        ∃ u u', S.region.faceLabel S.label x = .inl u ∧
          S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) = .inl u' ∧
          ¬ D.Adj u u' ∧
          {.inl (S.region.faceLabel S.label x),
            .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)),
            .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))} ⊆
            S.base '' (Subtype.val '' s) := by
  have hH := S.isConvexBoundary_faceGraph.toIsInducedBoundary
  have hl := S.isLabelling_label
  rcases hs with ⟨a, b, d, hab, hbd, hda, rfl⟩ | ⟨a, b, c, d, hsq, rfl⟩
  · have hB : S.base '' (Subtype.val '' ({a, b, d} : Set (S.FaceAt v))) =
        {S.base a.1, S.base b.1, S.base d.1} := by simp [image_insert_eq]
    rw [graphAt_adj_iff] at hab hbd hda
    have one : ∀ {x y z : (F ⊕ L) ⊕ S.region.Face} {t : F ⊕ L} {p q : S.region.Face},
        ({x, y, z} : Set _) = {S.base a.1, S.base b.1, S.base d.1} →
        x = .inl t → y = .inr p → z = .inr q →
        S.model.Adj x y → S.model.Adj y z → S.model.Adj z x →
        ∃ i, S.base '' (Subtype.val '' ({a, b, d} : Set (S.FaceAt v))) =
          {.inl (S.region.faceLabel S.label i), .inr (S.region.faceBoundary i),
            .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next i))} := by
      rintro _ _ _ t p q he rfl rfl rfl hxy hyz hzx
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ := attach_junction hH hl hyz hxy hzx
      · exact ⟨i, hB.trans he.symm⟩
      · exact ⟨i, (hB.trans he.symm).trans (by rw [pair_comm])⟩
    have two : ∀ {x y z : (F ⊕ L) ⊕ S.region.Face} {t t' : F ⊕ L} {p : S.region.Face},
        ({x, y, z} : Set _) = {S.base a.1, S.base b.1, S.base d.1} →
        x = .inl t → y = .inl t' → z = .inr p →
        S.model.Adj x y → S.model.Adj y z → S.model.Adj z x →
        ∃ i, S.region.faceLabel S.label i ≠
            S.region.faceLabel S.label (doublePerm S.region.fineRegion.next i) ∧
          ∃ u u', S.region.faceLabel S.label i = .inl u ∧
            S.region.faceLabel S.label (doublePerm S.region.fineRegion.next i) = .inl u' ∧
            D.Adj u u' ∧ S.base '' (Subtype.val '' ({a, b, d} : Set (S.FaceAt v))) =
              {.inl (S.region.faceLabel S.label i),
                .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next i)),
                .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next i))} := by
      rintro _ _ _ t t' p he rfl rfl rfl hxy hyz hzx
      obtain ⟨u, u', rfl, rfl, huu⟩ := S.exists_inl_of_labelGraph hxy
      obtain ⟨i, rfl, hne, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ :=
        attach_corner hH (fun e => huu.ne (Sum.inl_injective e)) hzx hyz
      · exact ⟨i, hne, u, u', e₁.symm, e₂.symm, huu, by rw [hB, ← he, e₁, e₂]⟩
      · exact ⟨i, hne, u', u, e₁.symm, e₂.symm, huu.symm,
          by rw [hB, ← he, e₁, e₂, insert_comm]⟩
    rcases ha : S.base a.1 with t | p <;> rcases hb : S.base b.1 with t' | p' <;>
      rcases hd : S.base d.1 with t'' | p''
    · exfalso
      have hm : ∀ {x : S.FaceAt v} {s t : F ⊕ L}, S.base x.1 = .inl s →
          S.labelGraph.Adj s t → ¬ x.1.isRight := by
        intro x s t hx hst hxr
        obtain ⟨u, _, rfl, -, -⟩ := S.exists_inl_of_labelGraph hst
        obtain ⟨k, hk, -⟩ := S.exists_kept_of_base hx
        rw [hk] at hxr
        simp at hxr
      rw [ha, hb] at hab
      rw [hb, hd] at hbd
      rw [hd, ha] at hda
      obtain ⟨x, hx, hxr⟩ := hr
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hm ha hab hxr, hm hb hbd hxr, hm hd hda hxr]
    · exact .inr (.inr (.inl (two rfl ha hb hd hab hbd hda)))
    · exact .inr (.inr (.inl (two (by ext; simp; tauto) hd ha hb hda hab hbd)))
    · exact .inr (.inl (one rfl ha hb hd hab hbd hda))
    · exact .inr (.inr (.inl (two (by ext; simp; tauto) hb hd ha hbd hda hab)))
    · exact .inr (.inl (one (by ext; simp; tauto) hb hd ha hbd hda hab))
    · exact .inr (.inl (one (by ext; simp; tauto) hd ha hb hda hab hbd))
    · refine .inl fun x hx => ?_
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hd⟩]
  · have hsq' : IsSquare S.newFaces.childAdj a.1 b.1 c.1 d.1 :=
      ⟨hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, fun e => hsq.2.2.2.2.1 (Subtype.ext e),
        fun e => hsq.2.2.2.2.2.1 (Subtype.ext e), hsq.2.2.2.2.2.2.1, hsq.2.2.2.2.2.2.2⟩
    have hr' : a.1.isRight ∨ b.1.isRight ∨ c.1.isRight ∨ d.1.isRight := by
      obtain ⟨x, hx, hxr⟩ := hr
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> tauto
    have crossing : ∀ {a₁ b₁ c₁ d₁ : S.FaceAt v},
        S.IsCrossingPair a₁.1 b₁.1 c₁.1 d₁.1 →
        ({a₁, b₁, c₁, d₁} : Set (S.FaceAt v)) = {a, b, c, d} →
        ∃ x, S.region.faceLabel S.label x ≠
            S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) ∧
          ∃ u u', S.region.faceLabel S.label x = .inl u ∧
            S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) = .inl u' ∧
            ¬ D.Adj u u' ∧
            {.inl (S.region.faceLabel S.label x),
              .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)),
              .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))} ⊆
              S.base '' (Subtype.val '' ({a, b, c, d} : Set (S.FaceAt v))) := by
      intro a₁ b₁ c₁ d₁ h he
      obtain ⟨k, k', ha, hc, hkk, hn, ⟨n₁, side⟩, hbd, h₁, h₂⟩ := h
      obtain ⟨hv, m₁⟩ := S.childAdj_iff_model.1 h₁
      obtain ⟨hv', m₂⟩ := S.childAdj_iff_model.1 h₂
      rcases n₁ with l | p
      · exact absurd (show false = true from m₁) Bool.false_ne_true
      have hne : (Sum.inl k.1.2 : F ⊕ L) ≠ .inl k'.1.2 := fun e =>
        hkk (Subtype.ext (Prod.ext (hv.trans hv'.symm) (Sum.inl_injective e)))
      have hmem : ∀ {y : S.FaceAt v} {w}, y ∈ ({a₁, b₁, c₁, d₁} : Set (S.FaceAt v)) →
          S.base y.1 = w → w ∈ S.base '' (Subtype.val '' ({a, b, c, d} : Set (S.FaceAt v))) :=
        fun {y w} hy hw => hw ▸ mem_image_of_mem _ (mem_image_of_mem _ (he ▸ hy))
      have mk : (Sum.inl (.inl k.1.2) : (F ⊕ L) ⊕ S.region.Face) ∈
          S.base '' (Subtype.val '' ({a, b, c, d} : Set (S.FaceAt v))) :=
        hmem (mem_insert _ _) (congrArg S.base ha)
      have mk' : (Sum.inl (.inl k'.1.2) : (F ⊕ L) ⊕ S.region.Face) ∈
          S.base '' (Subtype.val '' ({a, b, c, d} : Set (S.FaceAt v))) :=
        hmem (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))) (congrArg S.base hc)
      have mp : (Sum.inr p : (F ⊕ L) ⊕ S.region.Face) ∈
          S.base '' (Subtype.val '' ({a, b, c, d} : Set (S.FaceAt v))) := by
        rcases hbd with hb | hd
        · exact hmem (mem_insert_of_mem _ (mem_insert _ _)) (congrArg S.base hb)
        · exact hmem (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
            (mem_singleton _)))) (congrArg S.base hd)
      obtain ⟨i, rfl, hi, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := attach_corner hH hne m₁ m₂
      · refine ⟨i, hi, _, _, e₁.symm, e₂.symm, hn, ?_⟩
        rw [← e₁, ← e₂]
        exact insert_subset mk (insert_subset mk' (singleton_subset_iff.2 mp))
      · refine ⟨i, hi, _, _, e₁.symm, e₂.symm, fun e => hn e.symm, ?_⟩
        rw [← e₁, ← e₂]
        exact insert_subset mk' (insert_subset mk (singleton_subset_iff.2 mp))
    rcases hS.square_new_cases hsq' hr' with h | h | ⟨p, q, r, r', -, hbases⟩
    · exact .inr (.inr (.inr (crossing h rfl)))
    · exact .inr (.inr (.inr (crossing h (by ext; simp; tauto))))
    · refine .inl fun x hx => ?_
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hbases with ⟨ha, hc, hb, hd⟩ | ⟨hb, hd, ha, hc⟩ <;>
        rcases hx with rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨_, ha⟩
        | exact ⟨_, hb⟩
        | exact ⟨_, hc⟩
        | exact ⟨_, hd⟩

/-- A junction determines its position. -/
theorem junction_injective {x y : S.region.fineRegion.Pos × Bool}
    (h : ({.inl (S.region.faceLabel S.label x), .inr (S.region.faceBoundary x),
        .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))} :
          Set ((F ⊕ L) ⊕ S.region.Face)) =
      {.inl (S.region.faceLabel S.label y), .inr (S.region.faceBoundary y),
        .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next y))}) : x = y := by
  have hH := S.isConvexBoundary_faceGraph.toIsInducedBoundary
  have h₁ : x = y ∨ x = doublePerm S.region.fineRegion.next y := by
    have := h.subset (mem_insert_of_mem _ (mem_insert _ _))
    simpa [hH.injective.eq_iff] using this
  have h₂ : doublePerm S.region.fineRegion.next x = y ∨ x = y := by
    have := h.subset (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    simpa [hH.injective.eq_iff] using this
  rcases h₁ with h₁ | h₁
  · exact h₁
  rcases h₂ with h₂ | h₂
  · exact absurd (show doublePerm S.region.fineRegion.next
      (doublePerm S.region.fineRegion.next y) = y by rw [← h₁, h₂]) (hH.apply_apply_ne y)
  · exact h₂

/-- A corner determines its position. -/
theorem corner_injective {x y : S.region.fineRegion.Pos × Bool}
    (h : ({.inl (S.region.faceLabel S.label x),
        .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)),
        .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))} :
          Set ((F ⊕ L) ⊕ S.region.Face)) =
      {.inl (S.region.faceLabel S.label y),
        .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next y)),
        .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next y))}) : x = y := by
  have := h.subset (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  simpa [S.isConvexBoundary_faceGraph.injective.eq_iff] using this

/-- A junction is no corner. -/
theorem junction_ne_corner {x y : S.region.fineRegion.Pos × Bool}
    (hy : S.region.faceLabel S.label y ≠
      S.region.faceLabel S.label (doublePerm S.region.fineRegion.next y)) :
    ({.inl (S.region.faceLabel S.label x), .inr (S.region.faceBoundary x),
        .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))} :
          Set ((F ⊕ L) ⊕ S.region.Face)) ≠
      {.inl (S.region.faceLabel S.label y),
        .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next y)),
        .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next y))} := fun h => by
  have h₁ := h.superset (mem_insert _ _)
  have h₂ := h.superset (mem_insert_of_mem _ (mem_insert _ _))
  simp only [mem_insert_iff, mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false] at h₁ h₂
  exact hy (h₁.trans h₂.symm)

end CutRegion

end Manifold3.Pattern

end
