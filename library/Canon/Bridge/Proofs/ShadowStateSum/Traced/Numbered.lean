import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles
import Canon.Trisection.Proofs.ChainMail.Algebra.TracedLabels

/-!
# A traced word labelled by components

When the labels at the crossings of a word traced along a link name the components of the points
of the trace, the word is a numbered diagram of the link with the blackboard framing. Without
minima the labels do so as soon as those of the lowest line do; at a meridian they are known.

## Main results

* `Canon.ShadowRow.isNumberedDiagram_of_labelledTrace`;
* `Canon.ShadowRow.labelsCrossing_of_traced`, `Canon.ShadowRow.crossingLabels_meridian`.
-/

noncomputable section

namespace Canon.ShadowRow

open Set SlicedTangle
open HandleCalculus.ChainMail (mem_range_of_dirLeads)

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link}

/-- The two labels of a crossing name the components of its two points. -/
abbrev LabelsCrossing (L : Link) (l : Fin L.numComponents × Fin L.numComponents) (x : E × E) :
    Prop :=
  x.1 ∈ range (L.curve l.1) ∧ x.2 ∈ range (L.curve l.2)

/-- The labels of a line name the components of its points. -/
abbrev LabelsLine (L : Link) (t : List (TangleEnd (Fin L.numComponents))) (P : List E) : Prop :=
  List.Forall₂ (fun a p => p ∈ range (L.curve a.1)) t P

/-- **A closed traced word whose crossing labels name the components of its trace** is a numbered
diagram of the link with the blackboard framing. -/
theorem isNumberedDiagram_of_labelledTrace
    {d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    {X : List (E × E)} (hT : Traced L d.slices [] [] X) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hnodup : (X.map fun x => groundPoint x.1).Nodup)
    (hcover : ∀ i u, L.IsDoublePoint (i, u) → ∃ x ∈ X, L.curve i u = x.1 ∨ L.curve i u = x.2)
    (hex : ∀ i, ∃ u, L.IsDoublePoint (i, u))
    (hlab : List.Forall₂ (LabelsCrossing L) d.crossingLabels X) :
    IsNumberedDiagram (F := L.blackboard himm) d := by
  obtain ⟨hgen, strand, hvia, hpt⟩ :=
    Traced.exists_isProjectionVia d hT himm hnodup hcover (.inl hex)
  refine ⟨L, hgen, strand, Equiv.refl _, hvia, SpatialFramedLink.isIsotopicVia_refl _,
    fun c => ?_, fun i => ?_⟩
  · have hc : c.1 < d.crossingLabels.length := by
      rw [SlicedTangle.length_crossingLabels]; exact c.2
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := (List.forall₂_iff_get.1 hlab).2 c.1 hc (hlab.length_eq ▸ hc)
    have eT := hpt c true
    have eF := hpt c false
    rw [if_pos rfl, List.getD_eq_getElem X 0 (hlab.length_eq ▸ hc)] at eT
    rw [if_neg Bool.false_ne_true, List.getD_eq_getElem X 0 (hlab.length_eq ▸ hc)] at eF
    refine (List.getElem?_eq_getElem hc).trans ?_
    exact congrArg some (Prod.ext (L.eq_imp _ _ _ _ (hw₁.trans eT.symm)).1
      (L.eq_imp _ _ _ _ (hw₂.trans eF.symm)).1)
  · obtain ⟨u, hu⟩ := hex i
    obtain ⟨x, hx, hxu⟩ := hcover i u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < d.crossingLabels.length := hlab.length_eq ▸ hk
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := (List.forall₂_iff_get.1 hlab).2 k hk' hk
    obtain ⟨⟨l, g, r⟩, hy, hyl⟩ := List.mem_filterMap.1 (List.getElem_mem hk' :
      d.crossingLabels[k] ∈ d.slices.filterMap Slice.crossingLabels)
    cases g with
    | coupon box => exact nomatch box
    | cup a | cap a => cases hyl
    | crossing a b o =>
      simp only [Slice.crossingLabels, Option.some.injEq] at hyl
      have key : i = a.1 ∨ i = b.1 := by
        rcases hxu with e | e
        · have := (L.eq_imp _ _ _ _ (hw₁.trans e.symm)).1
          simp only [List.get_eq_getElem] at this
          rw [← this, ← hyl]
          cases o
          exacts [.inr rfl, .inl rfl]
        · have := (L.eq_imp _ _ _ _ (hw₂.trans e.symm)).1
          simp only [List.get_eq_getElem] at this
          rw [← this, ← hyl]
          cases o
          exacts [.inl rfl, .inr rfl]
      rcases key with rfl | rfl
      · exact ⟨_, hy, a, List.mem_append_left _ (List.mem_append_right l (List.mem_cons_self ..)), rfl⟩
      · exact ⟨_, hy, b, List.mem_append_left _ (List.mem_append_right l
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))), rfl⟩

/-- Labels that name the components go along traced strands. -/
theorem LabelsLine.of_tracedStrands {t : List (TangleEnd (Fin L.numComponents))} {P Q : List E}
    (h : TracedStrands L t P Q) (hP : LabelsLine L t P) : LabelsLine L t Q := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih =>
    cases hP with
    | cons ha hS =>
      refine .cons ?_ (ih hS)
      rcases hm with rfl | hm
      exacts [ha, mem_range_of_dirLeads hm ha]

theorem LabelsLine.append {t t' : List (TangleEnd (Fin L.numComponents))} {P P' : List E}
    (h : LabelsLine L t P) (h' : LabelsLine L t' P') : LabelsLine L (t ++ t') (P ++ P') := by
  induction h with
  | nil => exact h'
  | cons ha _ ih => exact .cons ha ih

theorem LabelsLine.split {t t' : List (TangleEnd (Fin L.numComponents))} {P P' : List E}
    (hl : P.length = t.length) (h : LabelsLine L (t ++ t') (P ++ P')) :
    LabelsLine L t P ∧ LabelsLine L t' P' := by
  refine ⟨?_, ?_⟩
  · have := List.forall₂_take P.length h
    rwa [List.take_left, hl, List.take_left] at this
  · have := List.forall₂_drop P.length h
    rwa [List.drop_left, hl, List.drop_left] at this

/-- **Without minima** the labels name the components all along when they do on the lowest
line. -/
theorem labelsCrossing_of_traced :
    ∀ {w : List (Slice (Fin L.numComponents) (NoCoupon (Fin L.numComponents)))}
      {s t : List (TangleEnd (Fin L.numComponents))} {P Q : List E} {X : List (E × E)},
      Traced L w P Q X → IsPath s w t → (∀ x ∈ w, ∀ a, x.gen ≠ .cup a) → LabelsLine L s P →
      List.Forall₂ (LabelsCrossing L) (w.filterMap Slice.crossingLabels) X ∧ LabelsLine L t Q
  | [], s, t, P, Q, X, h, hp, _, hP => by
    cases h
    cases hp
    exact ⟨.nil, hP⟩
  | ⟨l, g, r⟩ :: w, s, t, P, R, _, h, hp, hcup, hP => by
    obtain ⟨hs, hw⟩ := hp
    cases h with
    | @cons _ _ _ Q _ X Y hx hY =>
    obtain ⟨-, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr, hg⟩ := hx
    subst hs
    obtain ⟨hPl, hP'⟩ := LabelsLine.split hl.length.1 hP
    have hnext : List.Forall₂ (LabelsCrossing L)
          (List.filterMap Slice.crossingLabels [(⟨l, g, r⟩ : Slice _ (NoCoupon _))]) X ∧
        LabelsLine L (Slice.tgt (⟨l, g, r⟩ : Slice _ (NoCoupon _))) (Ql ++ (Qm ++ Qr)) := by
      cases g with
      | coupon box => exact nomatch box
      | cup a => exact absurd rfl (hcup _ List.mem_cons_self a)
      | crossing a b o =>
        obtain ⟨pa, pb, qa, qb, xa, xb, rfl, rfl, rfl, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, -⟩ := hg
        obtain ⟨hm, hPr⟩ := LabelsLine.split (t := [a, b]) rfl hP'
        obtain ⟨ha, hb⟩ : pa ∈ range (L.curve a.1) ∧ pb ∈ range (L.curve b.1) := by
          simpa [LabelsLine] using hm
        have hxa := mem_range_of_dirLeads ha₁ ha
        have hxb := mem_range_of_dirLeads hb₁ hb
        refine ⟨?_, LabelsLine.append (hPl.of_tracedStrands hl) (LabelsLine.append
          (.cons (mem_range_of_dirLeads hb₂ hxb) (.cons (mem_range_of_dirLeads ha₂ hxa) .nil))
          (hPr.of_tracedStrands hr))⟩
        cases o <;> simp [Slice.crossingLabels, LabelsCrossing, hxa, hxb]
      | cap a =>
        obtain ⟨pa, pb, rfl, rfl, rfl, -⟩ := hg
        obtain ⟨-, hPr⟩ := LabelsLine.split (t := [a, a.flip]) rfl hP'
        exact ⟨.nil, LabelsLine.append (hPl.of_tracedStrands hl)
          (LabelsLine.append .nil (hPr.of_tracedStrands hr))⟩
    obtain ⟨h₁, h₂⟩ := hnext
    obtain ⟨h₃, h₄⟩ := labelsCrossing_of_traced hY hw
      (fun x hx => hcup x (List.mem_cons_of_mem _ hx)) h₂
    refine ⟨?_, h₄⟩
    rw [← List.singleton_append, List.filterMap_append]
    exact List.rel_append h₁ h₃

variable {κ : Type u}

/-- Whiskers do not change the labels at crossings. -/
theorem crossingLabels_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (w.map (Slice.whisker · l r)).filterMap Slice.crossingLabels =
      w.filterMap Slice.crossingLabels := by
  rw [List.filterMap_map]
  rfl

/-- The labels at the crossings of a strand passing a bundle on top. -/
theorem crossingLabels_passRight (a : TangleEnd κ) :
    ∀ t : List (TangleEnd κ),
      (passRight (Coupon := NoCoupon κ) a true t).filterMap Slice.crossingLabels =
        t.map fun b => (a.1, b.1)
  | [] => rfl
  | b :: t => by
    have h := crossingLabels_passRight a t
    simp only [passRight, List.filterMap_cons, crossingLabels_whisker, h]
    rfl

/-- The labels at the crossings of two bundles. -/
theorem crossingLabels_braidWord :
    ∀ s t : List (TangleEnd κ),
      (braidWord (Coupon := NoCoupon κ) true s t).filterMap Slice.crossingLabels =
        s.reverse.flatMap fun a => t.map fun b => (a.1, b.1)
  | [], _ => rfl
  | a :: s, t => by
    rw [braidWord, List.filterMap_append, crossingLabels_whisker, crossingLabels_whisker,
      crossingLabels_braidWord s t, crossingLabels_passRight]
    simp

/-- The labels at the crossings of a meridian round a bundle. -/
theorem crossingLabels_meridian (s : List (TangleEnd κ)) (δ : κ) :
    (ChainMail.meridian (Coupon := NoCoupon κ) s δ).slices.filterMap Slice.crossingLabels =
      (s.reverse.map fun a => (a.1, δ)) ++ s.map fun a => (δ, a.1) := by
  simp only [ChainMail.meridian, slices_comp, slices_copy, slices_whiskerLeft, slices_whiskerRight,
    List.filterMap_append, crossingLabels_whisker, ofGenerator, ChainMail.crossBundles,
    crossingLabels_braidWord]
  have hcup : Slice.crossingLabels (⟨[], .cup (δ, true), []⟩ : Slice κ (NoCoupon κ)) = none := rfl
  have hcap : Slice.crossingLabels (⟨[], .cap (δ, true), []⟩ : Slice κ (NoCoupon κ)) = none := rfl
  simp only [List.filterMap_cons, List.filterMap_nil, hcup, hcap, List.nil_append, List.append_nil,
    List.map_cons, List.map_nil, List.reverse_singleton, List.flatMap_cons, List.flatMap_nil]
  simp only [← List.map_eq_flatMap]

end Canon.ShadowRow

end
