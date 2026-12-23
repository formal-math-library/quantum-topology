/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarAgree
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarLines

/-!
# Edges of lines and points away from the cut edge

An edge of a line has, in corresponding choices on a starred complex, its map in a rotated
numbering.  If the edge is not cut, its factor is the same; so are the factors of points.

## Main definitions

* `DefectTQFT.IsCutSlot`: the places at the cut edge and at the new vertex.

## Main results

* `DefectTQFT.label_flagMove`: the piece that takes over a flag is in the same stratum;
* `DefectTQFT.GraphChoices.IsStarred.exists_edgeMap_eq`: the map of an edge or of a half;
* `DefectTQFT.GraphChoices.IsStarred.finprod_lineAt_eq`: the edges that are not cut;
* `DefectTQFT.finprod_pointAt_eq`: the points;
* `DefectTQFT.GraphChoices.faceAt_congr_cut`, `DefectTQFT.GraphChoices.lineAt_congr_cut`,
  `DefectTQFT.pointAt_congr_cut`: such factors ignore the places at the cut edge.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

/-- A place at the cut edge, or at an edge with the new vertex or at that vertex. -/
def IsCutSlot (p q w : ℕ) : Slot → Prop
  | .inl (_, f) => f = {p, q} ∨ w ∈ f
  | .inr (_, v) => v = w

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {E E' : NetEnds k} (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
  (hE : NetEnds.IsStarred A p q w E E')

include hpq hw

/-- The piece that takes over a flag has the label of the cut triangle. -/
theorem label_flagMove {T f : Finset ℕ} (hT : T ∈ A.faces) (hfT : f ⊆ T) (hc : T.card = 3)
    (hf : f.card = 2) (hne : f ≠ {p, q}) :
    (A.starEdge p q w).label (flagMove p q w f T) = A.label T := by
  have hwT := notMem_of_mem_faces hw hT
  by_cases hsub : {p, q} ⊆ T
  · have hwf : w ∉ f := fun h => hwT (hfT h)
    have hnf : ¬ {p, q} ⊆ f := fun h =>
      hne (eq_of_subset_of_card_le h (by rw [hf, card_pair hpq])).symm
    have hns : ¬ {p, q} ⊆ insert w f := fun h => hnf fun a ha =>
      (mem_insert.1 (h ha)).resolve_left fun haw => hwT (haw ▸ hsub ha)
    rw [flagMove_of_subset hfT hwT hf hc hsub hpq hne, label_starEdge_eq hns, starParent,
      if_pos (mem_insert_self _ _), erase_insert hwf]
    refine congrArg A.label (eq_of_subset_of_card_le (union_subset hfT hsub) ?_)
    have : f.card < (f ∪ {p, q}).card :=
      card_lt_card ⟨subset_union_left, fun h => hnf (subset_union_right.trans h)⟩
    omega
  · rw [flagMove_of_not_subset hwT hsub, label_starEdge_eq hsub, starParent_of_notMem hwT]

/-- An edge that is not cut keeps its label. -/
theorem label_starEdge_of_pair {F : Finset ℕ} (hF : F ∈ A.faces) (hc : F.card = 2)
    (hne : F ≠ {p, q}) : (A.starEdge p q w).label F = A.label F := by
  rw [label_starEdge_eq fun h => hne (eq_of_subset_of_card_le h (by rw [hc, card_pair hpq])).symm,
    starParent_of_notMem (notMem_of_mem_faces hw hF)]

variable {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)} (hc : c.IsFitting E)
  (hc' : c'.IsFitting E') (h : c.IsStarred c')

omit hpq hw in
include h hc' in
/-- **The map of an edge in the numbering of its parent**: the sheets keep their indices, and at an
old end the rotation is that of the parent. -/
theorem GraphChoices.IsStarred.exists_edgeMap_eq {F F' : Finset ℕ} {x : LineMultimodule k}
    (hF : A.label F = some ⟨1, x⟩) (hc2 : F.card + 0 = 2)
    (hF' : (A.starEdge p q w).label F' = some ⟨1, x⟩) (hc2' : F'.card + 0 = 2)
    (hpar : F = starParent p q w F') :
    ∃ r, x.IsSymmetry r ∧
      (∀ v ∈ F', v ≠ w → finRotate x.size ^ (c'.turn (LineCell.mk F' x hF' hc2') v + r) =
        finRotate x.size ^ c.turn (LineCell.mk F x hF hc2) v) ∧
      (∀ (t : {t : SurfaceCell A // (LineCell.mk F x hF hc2).cell ⊆ t.cell})
        (t' : {t : SurfaceCell (A.starEdge p q w) // (LineCell.mk F' x hF' hc2').cell ⊆ t.cell}),
        t.1.cell = starParent p q w t'.1.cell →
        (c'.marking (LineCell.mk F' x hF' hc2')).number t' =
          (finRotate x.size ^ r) ((c.marking (LineCell.mk F x hF hc2)).number t)) ∧
      ∀ (α : Slot → ℕ) {g : Finset ℕ → Finset ℕ}, (∀ T ∈ edgeTriangles A F,
        g T ∈ edgeTriangles (A.starEdge p q w) F' ∧ starParent p q w (g T) = T) →
      c'.edgeMap α (LineCell.mk F' x hF' hc2') =
        rotationMap x (c'.turn (LineCell.mk F' x hF' hc2')
            (head (LineCell.mk F' x hF' hc2')) + r) *
          sheetWord x (fun i => α (.inl
            (g ((c.marking (LineCell.mk F x hF hc2)).number.symm i).1.cell, F'))) *
          rotationMap x ((x.size - 1) * (c'.turn (LineCell.mk F' x hF' hc2')
            (tail (LineCell.mk F' x hF' hc2')) + r)) := by
  obtain ⟨r, hr, hnum, hturn⟩ :=
    h.exists_rotation (LineCell.mk F x hF hc2) (LineCell.mk F' x hF' hc2') hpar
  refine ⟨r, hr, hturn, fun t t' ht => Fin.ext (hnum t t' ht), fun α g hg => ?_⟩
  rw [edgeMap_mk]
  refine rotationMap_word_eq (x := x) hr
    (hc'.isSymmetry (LineCell.mk F' x hF' hc2') _ (head_mem _))
    (hc'.isSymmetry (LineCell.mk F' x hF' hc2') _ (tail_mem _)) fun i => ?_
  set t := (c.marking (LineCell.mk F x hF hc2)).number.symm i with ht
  have hT : t.1.cell ∈ edgeTriangles A F :=
    mem_edgeTriangles.2 ⟨t.2, t.1.card_eq, _, t.1.label_eq⟩
  obtain ⟨hg1, hg2⟩ := hg _ hT
  obtain ⟨hsub, hcard, σ, hσ⟩ := mem_edgeTriangles.1 hg1
  let t' : {t : SurfaceCell (A.starEdge p q w) // (LineCell.mk F' x hF' hc2').cell ⊆ t.cell} :=
    ⟨SurfaceCell.mk (g t.1.cell) σ hσ hcard, hsub⟩
  have e0 : (c.marking (LineCell.mk F x hF hc2)).number t = i := Equiv.apply_symm_apply _ i
  have e1 := hnum t t' hg2.symm
  rw [e0] at e1
  rw [show (c'.marking (LineCell.mk F' x hF' hc2')).number.symm ((finRotate x.size ^ r) i) = t' from
    (Equiv.symm_apply_eq _).2 (Fin.ext e1.symm)]
  rfl

include hpq hw he hE hc hc' h

omit hpq hw he hc hc' in
/-- The index at an old end of an edge. -/
theorem GraphChoices.IsStarred.siteIndexAt_eq (e : LineCell A)
    (e' : LineCell (A.starEdge p q w)) (hpar : e.cell = starParent p q w e'.cell) (α : Slot → ℕ)
    {v : ℕ} (hv : v ∈ e'.cell) (hvw : v ≠ w) :
    c'.siteIndexAt E' α e' v = c.siteIndexAt E (α ∘ starSlot p q w) e v := by
  have hlab : {v} ∈ E'.faces ↔ {v} ∈ E.faces := by
    rw [hE.mem_faces, starParent_of_notMem (by simpa using hvw.symm), and_iff_right]
    exact (A.starEdge p q w).isSome_of_subset (by simp [e'.label_eq]) (singleton_subset_iff.2 hv)
      (singleton_nonempty v)
  unfold siteIndexAt
  rw [if_congr hlab rfl rfl, hE.point_eq v hvw, h.siteKey_eq e e' hpar v hv hvw,
    Function.comp_apply, starSlot_inr]

/-- An edge that is not cut keeps its factor. -/
theorem GraphChoices.IsStarred.lineAt_eq (e : LineCell A) (e' : LineCell (A.starEdge p q w))
    (hcell : e'.cell = e.cell) (hne : e.cell ≠ {p, q}) (α : Slot → ℕ) :
    c'.lineAt E' α e' = c.lineAt E (α ∘ starSlot p q w) e := by
  have hwe : w ∉ e.cell := notMem_of_mem_faces hw (mem_faces.2 (by simp [e.label_eq]))
  obtain ⟨F, x, hF, hc2, rfl⟩ := e.exists_eq_mk
  simp only [LineCell.cell_mk] at hcell hne hwe
  have hF' : (A.starEdge p q w).label F = some ⟨1, x⟩ := by
    rw [label_starEdge_of_pair hpq hw (mem_faces.2 (by rw [hF]; rfl)) (by omega) hne, hF]
  obtain rfl : e' = LineCell.mk F x hF' hc2 := LineCell.ext_cell hcell
  have hpar : F = starParent p q w F := (starParent_of_notMem hwe).symm
  obtain ⟨r, hr, hturn, -, hmap'⟩ := h.exists_edgeMap_eq hc' hF hc2 hF' hc2 hpar
  have hmap := hmap' α (g := flagMove p q w F) fun T hT => by
      rw [edgeTriangles_starEdge hw he hpq (by omega) hwe hne]
      refine ⟨mem_image_of_mem _ hT, ?_⟩
      obtain ⟨hFT, hcT, σ, hσ⟩ := mem_edgeTriangles.1 hT
      have hwT := notMem_of_mem_edgeTriangles hw hT
      by_cases hsub : {p, q} ⊆ T
      · rw [flagMove_of_subset hFT hwT (by omega) hcT hsub hpq hne, starParent,
          if_pos (mem_insert_self _ _), erase_insert hwe]
        refine eq_of_subset_of_card_le (union_subset hFT hsub) ?_
        have : F.card < (F ∪ {p, q}).card := card_lt_card ⟨subset_union_left, fun h =>
          hne (eq_of_subset_of_card_le (subset_union_right.trans h)
            (by rw [card_pair hpq]; omega)).symm⟩
        omega
      · rw [flagMove_of_not_subset hwT hsub, starParent_of_notMem hwT]
  have htop : (A.starEdge p q w).IsTop F := ⟨_, hF', by simpa using hc2⟩
  have hhead : ∀ v, IsHead (LineCell.mk F x hF' hc2) v ↔ IsHead (LineCell.mk F x hF hc2) v :=
    fun v => by simp only [IsHead, LineCell.cell_mk, orient_starEdge_of_notMem htop hwe]
  have hh : head (LineCell.mk F x hF' hc2) = head (LineCell.mk F x hF hc2) :=
    IsHead.eq_head ((hhead _).1 (isHead_head _))
  have ht : tail (LineCell.mk F x hF' hc2) = tail (LineCell.mk F x hF hc2) :=
    (eq_head_or_tail (LineCell.mk F x hF hc2) (tail_mem (LineCell.mk F x hF' hc2))).resolve_left
      fun hh' => not_isHead_tail _ ((hhead _).2 (hh' ▸ isHead_head _))
  have hvw : ∀ v ∈ F, v ≠ w := fun v hv hvw => hwe (hvw ▸ hv)
  have hH := tail_mem (LineCell.mk F x hF hc2)
  have hT := head_mem (LineCell.mk F x hF hc2)
  unfold lineAt
  rw [h.siteIndexAt_eq hE (LineCell.mk F x hF hc2) (LineCell.mk F x hF' hc2) hpar α
      (head_mem _) (hvw _ (head_mem _)),
    h.siteIndexAt_eq hE (LineCell.mk F x hF hc2) (LineCell.mk F x hF' hc2) hpar α
      (tail_mem _) (hvw _ (tail_mem _)), hmap, hh, ht, edgeMap_mk]
  have e1 := hturn _ hT (hvw _ hT)
  have e2 := hturn _ hH (hvw _ hH)
  have t1 : x.IsSymmetry _ := hc.isSymmetry (LineCell.mk F x hF hc2) _ hT
  have t2 : x.IsSymmetry _ := hc.isSymmetry (LineCell.mk F x hF hc2) _ hH
  have s1 : x.IsSymmetry _ := (hc'.isSymmetry (LineCell.mk F x hF' hc2) _ hT).add hr
  have s2 : x.IsSymmetry _ := (hc'.isSymmetry (LineCell.mk F x hF' hc2) _ hH).add hr
  rw [rotationMap_eq_of_pow_eq (x := x) s1 t1 e1,
    rotationMap_eq_of_pow_eq (x := x) (s2.mul_left (x.size - 1)) (t2.mul_left (x.size - 1))
      (by rw [mul_comm (x.size - 1), pow_mul, e2, ← pow_mul, mul_comm])]
  simp only [Function.comp_apply, starSlot_inl, LineCell.label_mk]
  rfl

/-- **The edges of lines that are not cut** keep their factors. -/
theorem GraphChoices.IsStarred.finprod_lineAt_eq (α : Slot → ℕ) :
    (∏ᶠ e' : LineCell (A.starEdge p q w), if w ∈ e'.cell then 1 else c'.lineAt E' α e') =
      ∏ᶠ e : LineCell A,
        if e.cell = {p, q} then 1 else c.lineAt E (α ∘ starSlot p q w) e := by
  classical
  have := Fintype.ofFinite (LineCell A)
  have := Fintype.ofFinite (LineCell (A.starEdge p q w))
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, prod_ite, prod_ite]
  simp only [prod_const_one, _root_.one_mul]
  have hlab : ∀ e : LineCell A, e.cell ≠ {p, q} →
      (A.starEdge p q w).label e.cell = some ⟨1, e.label⟩ := fun e hne => by
    rw [label_starEdge_of_pair hpq hw (mem_faces.2 (by simp [e.label_eq]))
      (by simpa using e.card_eq) hne, e.label_eq]
  refine (prod_bij (fun e hf => LineCell.mk e.cell e.label
      (hlab e (by simpa using hf)) e.card_eq) (fun e _ => ?_) (fun e _ e₁ _ h => ?_)
      (fun e' he' => ?_) fun e hf => ?_).symm
  · simpa using notMem_of_mem_faces hw (mem_faces.2 (by simp [e.label_eq]))
  · exact LineCell.ext_cell (congrArg LineCell.cell h :)
  · have hwe : w ∉ e'.cell := by simpa using he'
    have hl := e'.label_eq
    have hns : ¬ {p, q} ⊆ e'.cell :=
      (mem_faces_starEdge.1 (mem_faces.2 (by rw [hl]; rfl))).1
    rw [label_starEdge_eq hns, starParent_of_notMem hwe] at hl
    exact ⟨LineCell.mk _ _ hl e'.card_eq, by simpa using fun h => hns h.ge,
      LineCell.ext_cell rfl⟩
  · exact (h.lineAt_eq hpq hw he hE hc hc' e _ rfl (by simpa using hf) α).symm

omit he hE hc hc' h

/-- **The points keep their factors.** -/
theorem finprod_pointAt_eq (α : Slot → ℕ) :
    (∏ᶠ z : PointVertex (A.starEdge p q w), pointAt α z) =
      ∏ᶠ z : PointVertex A, pointAt (α ∘ starSlot p q w) z := by
  have hvw : ∀ z : PointVertex A, z.1.1 ≠ w := fun z hz =>
    hw (hz ▸ mem_faces.2 (by rw [z.2]; rfl))
  refine (finprod_eq_of_bijective (fun z => (⟨z.1,
    (label_starEdge_singleton hpq (hvw z)).trans z.2⟩ : PointVertex (A.starEdge p q w)))
    ⟨fun z z' hzz => Subtype.ext (congrArg Subtype.val hzz :), fun z => ?_⟩ fun z => ?_).symm
  · have hzw : z.1.1 ≠ w := by
      rintro hz
      have hl := z.2
      rw [hz, label_starEdge_eq (not_pair_subset_singleton hpq w), starParent,
        if_pos (mem_singleton_self w)] at hl
      have := A.card_le hl
      simp [card_pair hpq] at this
    exact ⟨⟨z.1, (label_starEdge_singleton hpq hzw).symm.trans z.2⟩, rfl⟩
  · have ho : (A.starEdge p q w).orient {z.1.1} = A.orient {z.1.1} :=
      orient_starEdge_of_notMem ⟨_, (label_starEdge_singleton hpq (hvw z)).trans z.2, by simp⟩
        (by simpa using (hvw z).symm)
    simp only [pointAt, ho, Function.comp_apply, starSlot_inr]
    congr

omit hpq

/-- The factors of a simplex that is not cut ignore the places at the cut edge. -/
theorem GraphChoices.faceAt_congr_cut (c : GraphChoices A) {F : Finset ℕ} (hF : F ∈ A.faces)
    (hsub : ¬ {p, q} ⊆ F) {γ γ' : Slot → ℕ} (hγ : ∀ i, ¬ IsCutSlot p q w i → γ i = γ' i) :
    c.faceAt E (γ ∘ starSlot p q w) F = c.faceAt E (γ' ∘ starSlot p q w) F := by
  have key : ∀ T f : Finset ℕ, f ⊆ F → (γ ∘ starSlot p q w) (.inl (T, f)) =
      (γ' ∘ starSlot p q w) (.inl (T, f)) := fun T f hf => by
    refine hγ _ fun hcut => ?_
    rcases (show f = {p, q} ∨ w ∈ f from hcut) with rfl | hh
    · exact hsub hf
    · exact notMem_of_mem_faces hw hF (hf hh)
  unfold faceAt triangleAt edgeAt
  refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
  · simp only [key _ _ (erase_subset _ _)]
  · simp only [key _ _ (Subset.refl F)]

/-- The factor of an edge of a line that is not cut ignores the places at the cut edge. -/
theorem GraphChoices.lineAt_congr_cut (c : GraphChoices A) (e : LineCell A)
    (hne : e.cell ≠ {p, q}) {γ γ' : Slot → ℕ} (hγ : ∀ i, ¬ IsCutSlot p q w i → γ i = γ' i) :
    c.lineAt E (γ ∘ starSlot p q w) e = c.lineAt E (γ' ∘ starSlot p q w) e := by
  have hwe : w ∉ e.cell := notMem_of_mem_faces hw (mem_faces.2 (by simp [e.label_eq]))
  have k1 : ∀ T, (γ ∘ starSlot p q w) (.inl (T, e.cell)) =
      (γ' ∘ starSlot p q w) (.inl (T, e.cell)) := fun T =>
    hγ _ fun hcut => (show e.cell = {p, q} ∨ w ∈ e.cell from hcut).elim hne hwe
  have k2 : ∀ r, ∀ v ∈ e.cell, (γ ∘ starSlot p q w) (.inr (r, v)) =
      (γ' ∘ starSlot p q w) (.inr (r, v)) := fun r v hv =>
    hγ _ fun hcut => hwe ((show v = w from hcut) ▸ hv)
  simp only [lineAt, edgeMap, siteIndexAt, k1, k2 _ _ (head_mem e), k2 _ _ (tail_mem e)]

/-- The factor of a point ignores the places at the cut edge. -/
theorem pointAt_congr_cut (z : PointVertex A) {γ γ' : Slot → ℕ}
    (hγ : ∀ i, ¬ IsCutSlot p q w i → γ i = γ' i) :
    pointAt (γ ∘ starSlot p q w) z = pointAt (γ' ∘ starSlot p q w) z := by
  have : ∀ r, (γ ∘ starSlot p q w) (.inr (r, z.1.1)) = (γ' ∘ starSlot p q w) (.inr (r, z.1.1)) :=
    fun r => hγ _ fun hz => hw ((show z.1.1 = w from hz) ▸ mem_faces.2 (by rw [z.2]; rfl))
  classical
  let g : (Finset ℕ → ℕ) → k := fun δ =>
    if h : ∀ r : LineCell z.1.2.sphere, δ r.cell < r.label.rank then
      z.1.2.element (A.orient {z.1.1}) fun r => ⟨δ r.cell, h r⟩
    else 0
  show g (fun r => (γ ∘ starSlot p q w) (.inr (r, z.1.1))) =
    g fun r => (γ' ∘ starSlot p q w) (.inr (r, z.1.1))
  exact congrArg g (funext this)

end DefectTQFT
