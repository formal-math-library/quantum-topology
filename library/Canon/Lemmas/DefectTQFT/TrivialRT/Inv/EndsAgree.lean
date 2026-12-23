/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Agreement
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.BaseEnds
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.NetCongr

/-!
# Ends of isomorphic bordisms on a common carried complex

An isomorphism that fixes the ends matches the carriers of the simplices at the ends, so the data
of the ends of the two bordisms agree on a complex carried by both.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.IsPlaced.biUnion_image_iff`;
* `DefectTQFT.exists_pullback_agree`.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

namespace StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u} {W W' K : StratifiedComplex L 0}
  {car car' : ℕ → Finset ℕ} {q r : ℕ → ℕ → ℝ}

/-- The weights of a point on a marked simplex that carries it give it back. -/
theorem markPoint_support_eq (z : W.Space) {f : ℕ → ℕ} {σ : Finset ℕ} (hf : Set.InjOn f σ)
    (hz : W.support z.1 = σ.image f) :
    markPoint f σ (fun v => if v ∈ σ then z.1 (f v) else 0) = z.1 := by
  funext u
  rw [markPoint]
  by_cases hu : u ∈ σ.image f
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    rw [show σ.filter (f · = f v) = {v} from ext fun c => by
      simp only [mem_filter, mem_singleton]
      exact ⟨fun hc => hf hc.1 hv hc.2, by rintro rfl; exact ⟨hv, rfl⟩⟩, sum_singleton, if_pos hv]
  · rw [sum_eq_zero fun v hv => absurd (mem_image.2 ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩)
      hu, eq_zero_of_support_subset z hz.subset hu]

/-- A marked point with positive weights is carried by the whole marked simplex. -/
theorem support_of_markPoint (z : W.Space) {f : ℕ → ℕ} {σ : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ v ∈ σ, 0 < w v) (hz : z.1 = markPoint f σ w) : W.support z.1 = σ.image f := by
  ext u
  rw [← ne_zero_iff_mem_support, hz, markPoint, mem_image]
  constructor
  · intro hne
    obtain ⟨v, hv, -⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩
  · rintro ⟨v, hv, rfl⟩
    have hne : (σ.filter (f · = f v)).Nonempty := ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩
    exact (sum_pos (fun c hc => hw c (mem_filter.1 hc).1) hne).ne'

/-- An isomorphism that fixes a marked simplex matches its carried simplices. -/
theorem Iso.IsPlaced.biUnion_image_iff {e : W.Iso W'} (h : e.IsPlaced K car car' q r)
    {B : Set (Finset ℕ)} {f f' : ℕ → ℕ} (hfix : e.Fixes B f f') {σ : Finset ℕ} (hσ : σ ∈ B)
    (hf : Set.InjOn f σ) (hf' : Set.InjOn f' σ) {s : Finset ℕ} (hs : s ∈ K.faces) :
    s.biUnion car = σ.image f ↔ s.biUnion car' = σ.image f' := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 (card_pos.2 (nonempty_of_mem_faces hs))
  obtain ⟨y, -, -, h1, h2⟩ := h.exists_inner hs (a := fun _ => (s.card : ℝ)⁻¹)
    (fun _ _ => inv_pos.2 hc) (by simp [hc.ne'])
  have key : ∀ {X : StratifiedComplex L 0} {g : ℕ → ℕ} (z : X.Space), Set.InjOn g σ →
      X.support z.1 = σ.image g →
      ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v ∈ σ, 0 < w v) ∧ ∑ v ∈ σ, w v = 1 ∧
        markPoint g σ w = z.1 := fun {X g} z hg hz => by
    refine ⟨fun v => if v ∈ σ then z.1 (g v) else 0, fun v => ?_, fun v hv => ?_, ?_,
      markPoint_support_eq z hg hz⟩
    · dsimp only
      split_ifs
      exacts [z.2.1 _, le_rfl]
    · dsimp only
      rw [if_pos hv]
      exact (z.2.1 _).lt_of_ne'
        ((ne_zero_iff_mem_support z _).2 (hz ▸ mem_image_of_mem g hv))
    · rw [← (Space.sum_support z hz).1, sum_image hg]
      exact sum_congr rfl fun v hv => if_pos hv
  constructor
  · intro hs'
    obtain ⟨w, hw, hw0, hsum, hwy⟩ := key y hf (h1.trans hs')
    obtain ⟨x, hx, hx'⟩ := hfix σ hσ w hw hsum
    obtain rfl : x = y := Subtype.ext (hx.trans hwy)
    exact h2.symm.trans (support_of_markPoint _ hw0 hx')
  · intro hs'
    obtain ⟨w, hw, hw0, hsum, hwy⟩ := key (e.toHomeomorph y) hf' (h2.trans hs')
    obtain ⟨x, hx, hx'⟩ := hfix σ hσ w hw hsum
    obtain rfl : x = y := e.toHomeomorph.injective (Subtype.ext (hx'.trans hwy))
    exact h1.symm.trans (support_of_markPoint _ hw0 hx)

end StratifiedComplex

open StratifiedComplex

variable {k : Type u} [Field k] {M N : DefectObj (trivialRTData k)} {W W' : Prebordism M N}
  {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
  {a : ObjectColouring M.complex} {b : ObjectColouring N.complex}

section

variable (hW : W.IsDecorated) (hW' : W'.IsDecorated)
include hW hW'

/-- Incoming ends give corresponding edges one element. -/
theorem bordismEnds_letter_in_eq (τ : SurfaceLabel k) {σ : Finset ℕ}
    (hσ : σ ∈ M.complex.faces) :
    (bordismEnds W' μ ν a b).letter τ (σ.image W'.inMap) =
      (bordismEnds W μ ν a b).letter τ (σ.image W.inMap) := by
  by_cases h : ∃ p : SurfaceCell M.complex, p.cell = σ ∧ p.label = τ
  · obtain ⟨p, rfl, rfl⟩ := h
    rw [bordismEnds_letter_in μ ν hW, bordismEnds_letter_in μ ν hW']
  · have key : ∀ {X : Prebordism M N}, X.IsDecorated →
        (bordismEnds X μ ν a b).letter τ (σ.image X.inMap) = 1 := fun {X} hX => by
      simp only [bordismEnds]
      rw [dif_neg fun ⟨p, hp, hl⟩ =>
        h ⟨p, eq_of_image_eq_of_injOn hX.injOn_in p.mem_faces hσ hp, hl⟩,
        dif_neg fun ⟨p, hp, _⟩ => image_inMap_ne_image_outMap hX hσ p.mem_faces hp.symm]
    rw [key hW, key hW']

/-- Outgoing ends give corresponding edges one element. -/
theorem bordismEnds_letter_out_eq (τ : SurfaceLabel k) {σ : Finset ℕ}
    (hσ : σ ∈ N.complex.faces) :
    (bordismEnds W' μ ν a b).letter τ (σ.image W'.outMap) =
      (bordismEnds W μ ν a b).letter τ (σ.image W.outMap) := by
  by_cases h : ∃ p : SurfaceCell N.complex, p.cell = σ ∧ p.label = τ
  · obtain ⟨p, rfl, rfl⟩ := h
    rw [bordismEnds_letter_out μ ν hW, bordismEnds_letter_out μ ν hW']
  · have key : ∀ {X : Prebordism M N}, X.IsDecorated →
        (bordismEnds X μ ν a b).letter τ (σ.image X.outMap) = 1 := fun {X} hX => by
      simp only [bordismEnds]
      rw [dif_neg fun ⟨p, hp, _⟩ => image_inMap_ne_image_outMap hX p.mem_faces hσ hp,
        dif_neg fun ⟨p, hp, hl⟩ =>
          h ⟨p, eq_of_image_eq_of_injOn hX.injOn_out p.mem_faces hσ hp, hl⟩]
    rw [key hW, key hW']

/-- Incoming ends give corresponding edges at a point one number. -/
theorem bordismEnds_number_in_eq (p : LineCell M.complex) {v v' : ℕ}
    (hv : p.cell.image W.inMap = {v}) (hv' : p.cell.image W'.inMap = {v'}) {σ : Finset ℕ}
    (hσ : σ ∈ M.complex.faces) :
    (bordismEnds W' μ ν a b).number v' (σ.image W'.inMap) =
      (bordismEnds W μ ν a b).number v (σ.image W.inMap) := by
  by_cases h : ∃ t : {t : SurfaceCell M.complex // p.cell ⊆ t.cell}, t.1.cell = σ
  · obtain ⟨t, rfl⟩ := h
    rw [bordismEnds_number_in μ ν hW p t hv, bordismEnds_number_in μ ν hW' p t hv']
  · have key : ∀ {X : Prebordism M N}, X.IsDecorated → ∀ {x}, p.cell.image X.inMap = {x} →
        (bordismEnds X μ ν a b).number x (σ.image X.inMap) = 0 := fun {X} hX {x} hx => by
      simp only [bordismEnds]
      rw [dif_neg, dif_neg fun ⟨q, _, hq⟩ =>
        image_inMap_ne_image_outMap hX hσ q.2.1.mem_faces hq.symm]
      rintro ⟨⟨q, t⟩, hq, ht⟩
      obtain rfl : q = p := LineCell.ext_cell (eq_of_image_eq_of_injOn hX.injOn_in q.mem_faces
        p.mem_faces (hq.trans hx.symm))
      exact h ⟨t, eq_of_image_eq_of_injOn hX.injOn_in t.1.mem_faces hσ ht⟩
    rw [key hW hv, key hW' hv']

/-- Outgoing ends give corresponding edges at a point one number. -/
theorem bordismEnds_number_out_eq (p : LineCell N.complex) {v v' : ℕ}
    (hv : p.cell.image W.outMap = {v}) (hv' : p.cell.image W'.outMap = {v'}) {σ : Finset ℕ}
    (hσ : σ ∈ N.complex.faces) :
    (bordismEnds W' μ ν a b).number v' (σ.image W'.outMap) =
      (bordismEnds W μ ν a b).number v (σ.image W.outMap) := by
  by_cases h : ∃ t : {t : SurfaceCell N.complex // p.cell ⊆ t.cell}, t.1.cell = σ
  · obtain ⟨t, rfl⟩ := h
    rw [bordismEnds_number_out μ ν hW p t hv, bordismEnds_number_out μ ν hW' p t hv']
  · have key : ∀ {X : Prebordism M N}, X.IsDecorated → ∀ {x}, p.cell.image X.outMap = {x} →
        (bordismEnds X μ ν a b).number x (σ.image X.outMap) = 0 := fun {X} hX {x} hx => by
      simp only [bordismEnds]
      rw [dif_neg fun ⟨q, _, hq⟩ => image_inMap_ne_image_outMap hX q.2.1.mem_faces hσ hq, dif_neg]
      rintro ⟨⟨q, t⟩, hq, ht⟩
      obtain rfl : q = p := LineCell.ext_cell (eq_of_image_eq_of_injOn hX.injOn_out q.mem_faces
        p.mem_faces (hq.trans hx.symm))
      exact h ⟨t, eq_of_image_eq_of_injOn hX.injOn_out t.1.mem_faces hσ ht⟩
    rw [key hW hv, key hW' hv']

end

/-- A simplex of an end with the label of a line is a point. -/
theorem exists_lineCell_of_label {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ}
    {X : StratifiedComplex (trivialRTLabel k) 0}
    (hlab : ∀ s ∈ O.complex.faces, X.label (s.image f) = O.complex.label s)
    {σ : Finset ℕ} (hσ : σ ∈ O.complex.faces) {x : LineMultimodule k}
    (hx : X.label (σ.image f) = some ⟨1, x⟩) :
    ∃ p : LineCell O.complex, p.cell = σ ∧ σ.card = 1 := by
  rw [hlab σ hσ] at hx
  have h1 := O.complex.card_le hx
  have h2 := card_pos.2 (nonempty_of_mem_faces hσ)
  simp only [Fin.val_one] at h1
  exact ⟨LineCell.mk σ x hx (by omega), rfl, by omega⟩

variable {car car' : ℕ → Finset ℕ} {q r : ℕ → ℕ → ℝ}
  {K : StratifiedComplex (trivialRTLabel k) 0} {e : W.complex.Iso W'.complex}

/-- The simplices at the ends of a complex carried by both bordisms are the same, and every
choice of segments for the second gives one for the first with agreeing data. -/
theorem exists_pullback_agree (hW : W.IsDecorated) (hW' : W'.IsDecorated)
    (hfac : W.complex.HasFacets
      ((·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces))
    (hfac' : W'.complex.HasFacets
      ((·.image W'.inMap) '' M.complex.faces ∪ (·.image W'.outMap) '' N.complex.faces))
    (h : e.IsPlaced K car car' q r) (hin : e.Fixes M.complex.faces W.inMap W'.inMap)
    (hout : e.Fixes N.complex.faces W.outMap W'.outMap) (hc : W.complex.IsCarried K car)
    (g' : Finset ℕ → Finset ℕ) :
    ((bordismEnds W' μ ν a b).pullback K car' g').faces =
        ((bordismEnds W μ ν a b).pullback K car id).faces ∧
      (∀ f : LineCell K, ∀ v ∈ f.cell, {v} ∈ ((bordismEnds W μ ν a b).pullback K car id).faces →
        ((bordismEnds W' μ ν a b).pullback K car' g').point v =
            ((bordismEnds W μ ν a b).pullback K car id).point v ∧
          ∀ s ∈ ((bordismEnds W μ ν a b).pullback K car id).faces, v ∈ s → s.card = 2 →
            ((bordismEnds W' μ ν a b).pullback K car' g').number v s =
              ((bordismEnds W μ ν a b).pullback K car id).number v s) ∧
      (IsSegmentChoice (bordismEnds W' μ ν a b) K car' g' →
        ∃ g, IsSegmentChoice (bordismEnds W μ ν a b) K car g ∧
          ∀ τ, ∀ s ∈ ((bordismEnds W μ ν a b).pullback K car id).faces,
            ((bordismEnds W' μ ν a b).pullback K car' g').letter τ s =
              ((bordismEnds W μ ν a b).pullback K car g).letter τ s) := by
  classical
  have hiI : ∀ {σ}, σ ∈ M.complex.faces → ∀ {s}, s ∈ K.faces →
      (s.biUnion car = σ.image W.inMap ↔ s.biUnion car' = σ.image W'.inMap) := fun hσ _ hs =>
    h.biUnion_image_iff hin hσ (hW.injOn_in.mono (coe_subset_vertices hσ))
      (hW'.injOn_in.mono (coe_subset_vertices hσ)) hs
  have hiO : ∀ {σ}, σ ∈ N.complex.faces → ∀ {s}, s ∈ K.faces →
      (s.biUnion car = σ.image W.outMap ↔ s.biUnion car' = σ.image W'.outMap) := fun hσ _ hs =>
    h.biUnion_image_iff hout hσ (hW.injOn_out.mono (coe_subset_vertices hσ))
      (hW'.injOn_out.mono (coe_subset_vertices hσ)) hs
  have hmem : ∀ {s}, s ∈ K.faces → (s.biUnion car' ∈ (bordismEnds W' μ ν a b).faces ↔
      s.biUnion car ∈ (bordismEnds W μ ν a b).faces) := fun {s} hs => by
    rw [mem_bordismEnds_faces hfac', mem_bordismEnds_faces hfac]
    constructor
    · rintro (⟨σ, hσ, hsσ⟩ | ⟨σ, hσ, hsσ⟩)
      exacts [.inl ⟨σ, hσ, ((hiI hσ hs).2 hsσ.symm).symm⟩,
        .inr ⟨σ, hσ, ((hiO hσ hs).2 hsσ.symm).symm⟩]
    · rintro (⟨σ, hσ, hsσ⟩ | ⟨σ, hσ, hsσ⟩)
      exacts [.inl ⟨σ, hσ, ((hiI hσ hs).1 hsσ.symm).symm⟩,
        .inr ⟨σ, hσ, ((hiO hσ hs).1 hsσ.symm).symm⟩]
  refine ⟨?_, fun f v hv hvE => ?_, fun hg' => ?_⟩
  · simp only [NetEnds.pullback]
    exact filter_congr fun s hs => hmem (mem_faceFinset.1 hs)
  · obtain ⟨hvK, hvE⟩ := mem_filter.1 hvE
    replace hvK := mem_faceFinset.1 hvK
    rw [singleton_biUnion, mem_bordismEnds_faces hfac] at hvE
    have hlabv : ∃ x, W.complex.label (car v) = some ⟨1, x⟩ := by
      obtain ⟨y, hy⟩ : ∃ y, K.label {v} = some y := Option.isSome_iff_exists.1 hvK
      have hy' : W.complex.label (car v) = some y := by
        rw [← singleton_biUnion (a := v) (t := car), ← hc.label_eq _ hvK, hy]
      have hle := hfac.card_le (car v) hvE y hy'
      have hpos : 0 < (car v).card := by
        have := hc.card_le_biUnion _ hvK
        rwa [card_singleton, singleton_biUnion] at this
      have hbig : W.complex.label (f.cell.biUnion car) = some ⟨1, f.label⟩ := by
        rw [← hc.label_eq _ f.mem_faces, f.label_eq]
        rfl
      have hsub : car v ⊆ f.cell.biUnion car := subset_biUnion_of_mem car hv
      rcases hW.frontier hbig hsub hy' with hyx | hlt
      · exact ⟨f.label, hyx ▸ hy'⟩
      · exact absurd (Fin.lt_def.1 hlt) (by simp only [Fin.isValue, Fin.val_one]; omega)
    obtain ⟨x, hx⟩ := hlabv
    rcases hvE with ⟨σ, hσ, hσv⟩ | ⟨σ, hσ, hσv⟩
    · obtain ⟨p, rfl, hp1⟩ := exists_lineCell_of_label hW.label_in hσ (hσv.symm ▸ hx)
      obtain ⟨u, hu⟩ := card_eq_one.1 hp1
      have hcv : car v = {W.inMap u} := by rw [← hσv]; simp [hu]
      have hcv' : car' v = {W'.inMap u} := by
        have := (hiI hσ hvK).1 (by rw [singleton_biUnion]; exact hσv.symm)
        rw [singleton_biUnion] at this
        rw [this, hu, image_singleton]
      have hp : p.cell.image W.inMap = {W.inMap u} := by rw [hu, image_singleton]
      have hp' : p.cell.image W'.inMap = {W'.inMap u} := by rw [hu, image_singleton]
      refine ⟨?_, fun s hs hvs _ => ?_⟩
      · simp only [NetEnds.pullback, hcv, hcv', sum_singleton, id_eq]
        rw [bordismEnds_point_in μ ν hW p hp, bordismEnds_point_in μ ν hW' p hp']
      · obtain ⟨hsK, hsE⟩ := mem_filter.1 hs
        replace hsK := mem_faceFinset.1 hsK
        simp only [NetEnds.pullback, hcv, hcv', sum_singleton, id_eq]
        rcases (mem_bordismEnds_faces hfac).1 hsE with ⟨τ, hτ, hτs⟩ | ⟨τ, hτ, hτs⟩
        · rw [(hiI hτ hsK).1 hτs.symm, ← hτs]
          exact bordismEnds_number_in_eq hW hW' p hp hp' hτ
        · have hu' : W.inMap u ∈ τ.image W.outMap := (show τ.image W.outMap = _ from hτs).symm ▸
            mem_biUnion.2 ⟨v, hvs, hcv ▸ mem_singleton_self _⟩
          obtain ⟨y, hy, hyu⟩ := mem_image.1 hu'
          exact (Set.disjoint_left.1 hW.disjoint_ends
            ⟨u, mem_vertices_of_mem hσ (hu ▸ mem_singleton_self u), rfl⟩
            ⟨y, mem_vertices_of_mem hτ hy, hyu⟩).elim
    · obtain ⟨p, rfl, hp1⟩ := exists_lineCell_of_label hW.label_out hσ (hσv.symm ▸ hx)
      obtain ⟨u, hu⟩ := card_eq_one.1 hp1
      have hcv : car v = {W.outMap u} := by rw [← hσv]; simp [hu]
      have hcv' : car' v = {W'.outMap u} := by
        have := (hiO hσ hvK).1 (by rw [singleton_biUnion]; exact hσv.symm)
        rw [singleton_biUnion] at this
        rw [this, hu, image_singleton]
      have hp : p.cell.image W.outMap = {W.outMap u} := by rw [hu, image_singleton]
      have hp' : p.cell.image W'.outMap = {W'.outMap u} := by rw [hu, image_singleton]
      refine ⟨?_, fun s hs hvs _ => ?_⟩
      · simp only [NetEnds.pullback, hcv, hcv', sum_singleton, id_eq]
        rw [bordismEnds_point_out μ ν hW p hp, bordismEnds_point_out μ ν hW' p hp']
      · obtain ⟨hsK, hsE⟩ := mem_filter.1 hs
        replace hsK := mem_faceFinset.1 hsK
        simp only [NetEnds.pullback, hcv, hcv', sum_singleton, id_eq]
        rcases (mem_bordismEnds_faces hfac).1 hsE with ⟨τ, hτ, hτs⟩ | ⟨τ, hτ, hτs⟩
        · have hu' : W.outMap u ∈ τ.image W.inMap := (show τ.image W.inMap = _ from hτs).symm ▸
            mem_biUnion.2 ⟨v, hvs, hcv ▸ mem_singleton_self _⟩
          obtain ⟨y, hy, hyu⟩ := mem_image.1 hu'
          exact (Set.disjoint_left.1 hW.disjoint_ends
            ⟨y, mem_vertices_of_mem hτ hy, hyu⟩
            ⟨u, mem_vertices_of_mem hσ (hu ▸ mem_singleton_self u), rfl⟩).elim
        · rw [(hiO hτ hsK).1 hτs.symm, ← hτs]
          exact bordismEnds_number_out_eq hW hW' p hp hp' hτ
  · let g : Finset ℕ → Finset ℕ := fun ε =>
      if hi : ∃ σ ∈ M.complex.faces, σ.image W.inMap = ε then g' (hi.choose.image W'.inMap)
      else if ho : ∃ σ ∈ N.complex.faces, σ.image W.outMap = ε then
        g' (ho.choose.image W'.outMap)
      else ∅
    have hgI : ∀ {σ}, σ ∈ M.complex.faces → g (σ.image W.inMap) = g' (σ.image W'.inMap) :=
      fun {σ} hσ => by
        have hi : ∃ τ ∈ M.complex.faces, τ.image W.inMap = σ.image W.inMap := ⟨σ, hσ, rfl⟩
        simp only [g, dif_pos hi]
        rw [eq_of_image_eq_of_injOn hW.injOn_in hi.choose_spec.1 hσ hi.choose_spec.2]
    have hgO : ∀ {σ}, σ ∈ N.complex.faces → g (σ.image W.outMap) = g' (σ.image W'.outMap) :=
      fun {σ} hσ => by
        have ho : ∃ τ ∈ N.complex.faces, τ.image W.outMap = σ.image W.outMap := ⟨σ, hσ, rfl⟩
        simp only [g]
        rw [dif_neg fun ⟨τ, hτ, hτs⟩ => image_inMap_ne_image_outMap hW hτ hσ hτs, dif_pos ho,
          eq_of_image_eq_of_injOn hW.injOn_out ho.choose_spec.1 hσ ho.choose_spec.2]
    refine ⟨g, fun ε hε hεc => ?_, fun τ s hs => ?_⟩
    · rcases (mem_bordismEnds_faces hfac).1 hε with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · have hσc : (σ.image W'.inMap).card = 2 := by
          rw [card_image_of_injOn (hW'.injOn_in.mono (coe_subset_vertices hσ)),
            ← card_image_of_injOn (hW.injOn_in.mono (coe_subset_vertices hσ))]
          exact hεc
        obtain ⟨h1, h2, h3⟩ := hg' _ ((mem_bordismEnds_faces hfac').2 (.inl ⟨σ, hσ, rfl⟩)) hσc
        rw [hgI hσ]
        exact ⟨h1, h2, (hiI hσ h1).2 h3⟩
      · have hσc : (σ.image W'.outMap).card = 2 := by
          rw [card_image_of_injOn (hW'.injOn_out.mono (coe_subset_vertices hσ)),
            ← card_image_of_injOn (hW.injOn_out.mono (coe_subset_vertices hσ))]
          exact hεc
        obtain ⟨h1, h2, h3⟩ := hg' _ ((mem_bordismEnds_faces hfac').2 (.inr ⟨σ, hσ, rfl⟩)) hσc
        rw [hgO hσ]
        exact ⟨h1, h2, (hiO hσ h1).2 h3⟩
    · obtain ⟨hsK, hsE⟩ := mem_filter.1 hs
      replace hsK := mem_faceFinset.1 hsK
      simp only [NetEnds.pullback]
      rcases (mem_bordismEnds_faces hfac).1 hsE with ⟨σ, hσ, hσs⟩ | ⟨σ, hσ, hσs⟩
      · rw [(hiI hσ hsK).1 hσs.symm, ← hσs, hgI hσ, bordismEnds_letter_in_eq hW hW' τ hσ]
      · rw [(hiO hσ hsK).1 hσs.symm, ← hσs, hgO hσ, bordismEnds_letter_out_eq hW hW' τ hσ]

end DefectTQFT
