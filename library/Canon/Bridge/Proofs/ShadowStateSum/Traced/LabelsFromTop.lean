import Canon.Bridge.Proofs.ShadowStateSum.Traced.Numbered

/-!
# Labels carried down a traced word

Without maxima the labels at the crossings of a traced word name the components of the trace as
soon as those of its highest line do, for every strand reaches that line.

## Main result

* `Canon.ShadowRow.labelsCrossing_of_traced_top`.
-/

noncomputable section

namespace Canon.ShadowRow

open Set SlicedTangle
open HandleCalculus.ChainMail (mem_range_of_dirLeads)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link}

/-- Labels that name the components go down along traced strands. -/
theorem LabelsLine.of_tracedStrands_top {t : List (TangleEnd (Fin L.numComponents))}
    {P Q : List E} (h : TracedStrands L t P Q) (hQ : LabelsLine L t Q) : LabelsLine L t P := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih =>
    cases hQ with
    | cons ha hS =>
      refine .cons ?_ (ih hS)
      rcases hm with rfl | hm
      exacts [ha, mem_range_of_dirLeads hm.symm ha]

/-- **Without maxima** the labels name the components all along when they do on the highest
line. -/
theorem labelsCrossing_of_traced_top :
    ∀ {w : List (Slice (Fin L.numComponents) (NoCoupon (Fin L.numComponents)))}
      {s t : List (TangleEnd (Fin L.numComponents))} {P Q : List E} {X : List (E × E)},
      Traced L w P Q X → IsPath s w t → (∀ x ∈ w, ∀ a, x.gen ≠ .cap a) → LabelsLine L t Q →
      List.Forall₂ (LabelsCrossing L) (w.filterMap Slice.crossingLabels) X ∧ LabelsLine L s P
  | [], s, t, P, Q, X, h, hp, _, hQ => by
    cases h
    cases hp
    exact ⟨.nil, hQ⟩
  | ⟨l, g, r⟩ :: w, s, t, P, R, _, h, hp, hcap, hQ => by
    obtain ⟨hs, hw⟩ := hp
    cases h with
    | @cons _ _ _ Q _ X Y hx hY =>
    obtain ⟨h₁, h₂⟩ := labelsCrossing_of_traced_top hY hw
      (fun x hx => hcap x (List.mem_cons_of_mem _ hx)) hQ
    obtain ⟨-, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr, hg⟩ := hx
    subst hs
    obtain ⟨hQl, hQ'⟩ := LabelsLine.split hl.length.2 h₂
    have hnext : List.Forall₂ (LabelsCrossing L)
          (List.filterMap Slice.crossingLabels [(⟨l, g, r⟩ : Slice _ (NoCoupon _))]) X ∧
        LabelsLine L (Slice.src (⟨l, g, r⟩ : Slice _ (NoCoupon _))) (Pl ++ (Pm ++ Pr)) := by
      cases g with
      | coupon box => exact nomatch box
      | cap a => exact absurd rfl (hcap _ List.mem_cons_self a)
      | crossing a b o =>
        obtain ⟨pa, pb, qa, qb, xa, xb, rfl, rfl, rfl, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, -⟩ := hg
        obtain ⟨hm, hQr⟩ := LabelsLine.split (t := [b, a]) rfl hQ'
        obtain ⟨hb, ha⟩ : qb ∈ range (L.curve b.1) ∧ qa ∈ range (L.curve a.1) := by
          simpa [LabelsLine] using hm
        have hxa := mem_range_of_dirLeads ha₂.symm ha
        have hxb := mem_range_of_dirLeads hb₂.symm hb
        refine ⟨?_, LabelsLine.append (hQl.of_tracedStrands_top hl) (LabelsLine.append
          (.cons (mem_range_of_dirLeads ha₁.symm hxa)
            (.cons (mem_range_of_dirLeads hb₁.symm hxb) .nil))
          (hQr.of_tracedStrands_top hr))⟩
        cases o <;> simp [Slice.crossingLabels, LabelsCrossing, hxa, hxb]
      | cup a =>
        obtain ⟨qa, qb, rfl, rfl, rfl, -⟩ := hg
        obtain ⟨-, hQr⟩ := LabelsLine.split (t := [a, a.flip]) rfl hQ'
        exact ⟨.nil, LabelsLine.append (hQl.of_tracedStrands_top hl)
          (LabelsLine.append .nil (hQr.of_tracedStrands_top hr))⟩
    obtain ⟨h₃, h₄⟩ := hnext
    refine ⟨?_, h₄⟩
    rw [← List.singleton_append, List.filterMap_append]
    exact List.rel_append h₃ h₁

end Canon.ShadowRow

end
