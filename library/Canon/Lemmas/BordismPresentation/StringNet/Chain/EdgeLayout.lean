import Canon.Lemmas.BordismPresentation.StringNet.Chain.EdgeSplit
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Recharge
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths

/-!
# An edge added or erased on layouts

A diagonal of one face of a layout is a new edge. Conversely, the charts of the two faces at an
edge glue to one chart for the face without it.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {q : ℕ}

open Classical in
/-- A dart starts where a kept dart starts. -/
theorem exists_startDart (h : M.IsEdgeErasure M' ι d) {hq : 0 < q} {pos : D' × Fin q → ℂ}
    (y : D) : ∃ x, M.vert (ι x) = M.vert y ∧
      sideCurve M (splitPos h hq pos) y 0 = sideCurve M' pos x 0 ∧
      h.faceMap (M.face y) = M'.face x := by
  have h0 : ∀ {D : Type t} [Finite D] {V E F : Type t} (M : CombinatorialMapB D V E F)
      (pos : D × Fin q → ℂ) (y : D), sideCurve M pos y 0 = pos (y, ⟨0, hq⟩) := by
    intro D _ V E F M pos y
    have := sideCurve_part (M := M) pos y ⟨0, hq⟩ (u := 0) ⟨le_rfl, zero_le_one⟩
    simpa using this
  by_cases hy : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl, sideCurve_splitPos_ι x 0, h.faceMap_face x⟩
  rcases h.mem_of_notMem_range hy with rfl | rfl
  · refine ⟨(startCorner h hq).1, ?_, ?_, (face_startCorner h hq).symm⟩
    · rw [ι_startCorner h hq, vert_nextDart, M.flip_flip]
    · rw [sideCurve_splitPos_left ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero, h0]
      rfl
  · refine ⟨(endCorner h hq).1, ?_, ?_, ?_⟩
    · rw [ι_endCorner h hq, vert_nextDart]
    · rw [sideCurve_splitPos_right ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero, h0]
      rfl
    · rw [face_endCorner h hq, h.faceMap_eq_iff]
      exact .inr ⟨.inr rfl, .inl rfl⟩

/-- The curve of a kept dart is on the line of the diagonal only at a corner. -/
theorem chordHeight_sideCurve_ne_zero (h : M.IsEdgeErasure M' ι d) {hq : 0 < q}
    {pos : D' × Fin q → ℂ}
    (hP : ∀ f, IsPolygon (faceParts M' q f) (nextPart (nextDart M')) pos)
    (hd : IsDiagonal (faceParts M' q (h.faceMap (M.face d))) pos (startCorner h hq)
      (endCorner h hq)) {x : D'} (hx : M'.face x = h.faceMap (M.face d)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    chordHeight pos (startCorner h hq) (endCorner h hq) (sideCurve M' pos x t) ≠ 0 := by
  have has : startCorner h hq ∈ faceParts M' q (h.faceMap (M.face d)) :=
    mem_faceParts.2 (face_startCorner h hq)
  have hbs : endCorner h hq ∈ faceParts M' q (h.faceMap (M.face d)) :=
    mem_faceParts.2 (face_endCorner h hq)
  obtain ⟨r, u, hu, rfl⟩ := exists_part_time hq (Ioo_subset_Ico_self ht)
  have hi : (x, r) ∈ faceParts M' q (h.faceMap (M.face d)) := mem_faceParts.2 hx
  rw [sideCurve_part _ x r (Ico_subset_Icc_self hu)]
  intro h0
  obtain ⟨v, hv, e⟩ := (hP _).mem_segment_of_mem hd has hbs
    ((hP _).sidePoint_mem hi (Ico_subset_Icc_self hu)) h0
  have corner : ∀ c : D' × Fin q, c ∈ faceParts M' q (h.faceMap (M.face d)) → c.2.1 = 0 →
      sidePoint (nextPart (nextDart M')) pos (x, r) u ≠ pos c := by
    intro c hc hc0 e1
    rw [← sidePoint_zero (next := nextPart (nextDart M')) (pos := pos) (i := c)] at e1
    obtain ⟨e2, e3⟩ := (hP _).sidePoint_inj hi hc hu ⟨le_rfl, one_pos⟩ e1
    have hr0 : r.1 = 0 := by rw [← e2] at hc0; exact hc0
    rw [hr0, e3, Nat.cast_zero, add_zero, zero_div] at ht
    exact lt_irrefl _ ht.1
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · exact corner _ has rfl (by simpa using e)
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · exact corner _ hbs rfl (by simpa using e)
  refine absurd (e ▸ sideHeight_sidePoint (next := nextPart (nextDart M')) (pos := pos) (x, r) u)
    ((hP _).not_between hd hi ?_ ((hP _).pos_mem has) ((hP _).pos_mem hbs) chordHeight_left
      chordHeight_right ⟨hv0, hv1⟩)
  exact fun e => IsPolygon.chord_ne hd (by rw [e, sub_self])

/-- The inside of the diagonal is inside the polygon. -/
theorem lineMap_mem_openFacePolygon (h : M.IsEdgeErasure M' ι d) {hq : 0 < q}
    {pos : D' × Fin q → ℂ}
    (hP : ∀ f, IsPolygon (faceParts M' q f) (nextPart (nextDart M')) pos)
    (hd : IsDiagonal (faceParts M' q (h.faceMap (M.face d))) pos (startCorner h hq)
      (endCorner h hq)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AffineMap.lineMap (pos (startCorner h hq)) (pos (endCorner h hq)) t ∈
      openFacePolygon M' pos (h.faceMap (M.face d)) := by
  have has := (hP _).pos_mem (mem_faceParts.2 (face_startCorner h hq))
  have hbs := (hP _).pos_mem (mem_faceParts.2 (face_endCorner h hq))
  intro i hi
  refine lt_of_le_of_ne ?_ ((hP _).not_between hd hi
    (fun e => IsPolygon.chord_ne hd (by rw [e, sub_self])) has hbs chordHeight_left
    chordHeight_right ht).symm
  rw [sideHeight_lineMap]
  exact add_nonneg (mul_nonneg (by linarith [ht.2]) (has i hi)) (mul_nonneg ht.1.le (hbs i hi))

/-- A diagonal of a layout is a new edge. -/
theorem Layout.exists_split (L' : Layout σ M' q) (h : M.IsEdgeErasure M' ι d)
    (hd : IsDiagonal (faceParts M' q (h.faceMap (M.face d))) L'.pos (startCorner h L'.parts_pos)
      (endCorner h L'.parts_pos)) :
    ∃ L : Layout σ M q, L.pos = splitPos h L'.parts_pos L'.pos ∧
      (∀ f, L.chart f = L'.chart (h.faceMap f)) ∧ ∀ x t, L.path (ι x) t = L'.path x t := by
  classical
  have hq := L'.parts_pos
  have hP := splitPos_isPolygon L'.isPolygon hd
  set pos := splitPos h L'.parts_pos L'.pos with hpos
  have hsub : ∀ f, facePolygon M pos f ⊆ facePolygon M' L'.pos (h.faceMap f) ∧
      openFacePolygon M pos f ⊆ openFacePolygon M' L'.pos (h.faceMap f) := by
    intro f
    by_cases hf : f = M.face d
    · subst hf
      obtain ⟨-, e, e'⟩ := splitPos_isPolygon_left L'.isPolygon hd
      rw [hpos, e, e']
      exact ⟨inter_subset_left, inter_subset_left⟩
    by_cases hf' : f = M.face (M.flip d)
    · subst hf'
      obtain ⟨-, e, e'⟩ := splitPos_isPolygon_right L'.isPolygon hd
      rw [hpos, e, e', show h.faceMap (M.face (M.flip d)) = h.faceMap (M.face d) from
        (h.faceMap_eq_iff _ _).2 (.inr ⟨.inr rfl, .inl rfl⟩)]
      exact ⟨inter_subset_left, inter_subset_left⟩
    obtain ⟨-, e, e'⟩ := splitPos_isPolygon_of_ne L'.isPolygon hf hf'
    rw [hpos, e, e']
    exact ⟨Subset.rfl, Subset.rfl⟩
  have heq : h.faceMap (M.face (M.flip d)) = h.faceMap (M.face d) :=
    (h.faceMap_eq_iff _ _).2 (.inr ⟨.inr rfl, .inl rfl⟩)
  obtain ⟨-, eg, eg'⟩ := splitPos_isPolygon_left L'.isPolygon hd
  obtain ⟨-, er, er'⟩ := splitPos_isPolygon_right L'.isPolygon hd
  have hι : ∀ x t, L'.chart (h.faceMap (M.face (ι x))) (sideCurve M pos (ι x) t) = L'.path x t :=
    fun x t => by rw [h.faceMap_face, sideCurve_splitPos_ι]; rfl
  refine ⟨{
    chart := fun f => L'.chart (h.faceMap f)
    pos := pos
    parts_pos := hq
    isPolygon := hP
    isPLMap := fun f => isPLMap_mono (L'.isPLMap _) (hsub f).1
    positive := fun f z hz => L'.positive _ z ((hsub f).2 hz)
    seam := fun y t ht => by
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      by_cases hy : y ∈ range ι
      · obtain ⟨x, rfl⟩ := hy
        rw [← h.flip_apply, hι, hι]
        exact L'.path_flip x ht
      rcases h.mem_of_notMem_range hy with rfl | rfl
      · rw [hpos, sideCurve_splitPos_left ht', sideCurve_splitPos_right ht, heq,
          AffineMap.lineMap_apply_one_sub]
      · rw [M.flip_flip, hpos, sideCurve_splitPos_left ht, sideCurve_splitPos_right ht', heq,
          AffineMap.lineMap_apply_one_sub]
    vert_eq := fun y y' e => by
      obtain ⟨x, hx, hxc, hxf⟩ := exists_startDart h (hq := hq) (pos := L'.pos) y
      obtain ⟨x', hx', hxc', hxf'⟩ := exists_startDart h (hq := hq) (pos := L'.pos) y'
      rw [hpos, hxc, hxc', hxf, hxf'] at e
      rw [← hx, ← hx']
      exact (h.vert_eq_iff x x').1 (L'.vert_eq x x' e)
    eq_of_open := fun f f' z hz z' hz' e => by
      obtain ⟨e1, rfl⟩ := L'.eq_of_open _ _ z ((hsub f).2 hz) z' ((hsub f').1 hz') e
      refine ⟨?_, rfl⟩
      by_contra hne
      rcases ((h.faceMap_eq_iff f' f).1 e1).resolve_left hne with ⟨h1 | h1, h2 | h2⟩ <;>
        subst h1 <;> subst h2
      · exact hne rfl
      · rw [hpos, eg] at hz'; rw [hpos, er'] at hz
        obtain ⟨-, h1⟩ := hz'; obtain ⟨-, h2⟩ := hz
        simp only [mem_ofPred_eq] at h1 h2; linarith
      · rw [hpos, er] at hz'; rw [hpos, eg'] at hz
        obtain ⟨-, h1⟩ := hz'; obtain ⟨-, h2⟩ := hz
        simp only [mem_ofPred_eq] at h1 h2; linarith
      · exact hne rfl
    eq_of_side := fun y f' t ht z' hz' e => by
      have ht0 := Ioo_subset_Icc_self ht
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      by_cases hy : y ∈ range ι
      · obtain ⟨x, rfl⟩ := hy
        rw [hι] at e
        have key : ∀ x : D', ∀ w ∈ Ioo (0 : ℝ) 1, h.faceMap f' = M'.face x →
            z' = sideCurve M' L'.pos x w → f' = M.face (ι x) := by
          intro x w hw h1 h2
          by_contra hne
          rw [← h.faceMap_face] at h1
          obtain ⟨ha, hb⟩ := ((h.faceMap_eq_iff _ _).1 h1).resolve_left hne
          have hx : M'.face x = h.faceMap (M.face d) := by
            rw [← h.faceMap_face, h.faceMap_eq_iff]
            exact .inr ⟨hb, .inl rfl⟩
          refine chordHeight_sideCurve_ne_zero h L'.isPolygon hd hx hw ?_
          have hmem : sideCurve M' L'.pos x w ∈ facePolygon M pos (M.face (ι x)) := by
            obtain ⟨r, u, hu, rfl⟩ := exists_part_time hq (Ioo_subset_Ico_self hw)
            rw [← sideCurve_splitPos_ι (h := h) (hq := hq) (pos' := L'.pos), ← hpos,
              StringNets.sideCurve_part pos (ι x) r (Ico_subset_Icc_self hu)]
            exact (hP _).sidePoint_mem (i := (ι x, r)) (mem_faceParts.2 rfl)
              (Ico_subset_Icc_self hu)
          rw [← h2] at hmem ⊢
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha] at hne hz' <;>
            rw [hb] at hne hmem
          · exact absurd rfl hne
          · rw [hpos, eg] at hz'; rw [hpos, er] at hmem; exact le_antisymm hmem.2 hz'.2
          · rw [hpos, er] at hz'; rw [hpos, eg] at hmem; exact le_antisymm hz'.2 hmem.2
          · exact absurd rfl hne
        rcases L'.eq_of_side x _ t ht z' ((hsub f').1 hz') e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨key x t ht h1 h2, by rw [h2, sideCurve_splitPos_ι]⟩
        · have hw : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          refine .inr ⟨by rw [← h.flip_apply]; exact key _ _ hw h1 h2, ?_⟩
          rw [h2, ← h.flip_apply, sideCurve_splitPos_ι]
      rcases h.mem_of_notMem_range hy with rfl | rfl
      · rw [hpos, sideCurve_splitPos_left ht0] at e ⊢
        obtain ⟨h1, h2⟩ := L'.eq_of_open _ _ _ (lineMap_mem_openFacePolygon h L'.isPolygon hd ht)
          z' ((hsub f').1 hz') e
        rw [sideCurve_splitPos_right ht', AffineMap.lineMap_apply_one_sub]
        rcases (h.faceMap_eq_iff _ _).1 h1 with h3 | ⟨h3 | h3, -⟩
        · exact .inl ⟨h3, h2⟩
        · exact .inl ⟨h3, h2⟩
        · exact .inr ⟨h3, h2⟩
      · rw [hpos, sideCurve_splitPos_right ht0, heq] at e
        rw [hpos, sideCurve_splitPos_right ht0, M.flip_flip]
        have e3 : AffineMap.lineMap (L'.pos (endCorner h hq)) (L'.pos (startCorner h hq)) t =
            AffineMap.lineMap (L'.pos (startCorner h hq)) (L'.pos (endCorner h hq)) (1 - t) :=
          (AffineMap.lineMap_apply_one_sub _ _ _).symm
        rw [e3] at e ⊢
        obtain ⟨h1, h2⟩ := L'.eq_of_open _ _ _ (lineMap_mem_openFacePolygon h L'.isPolygon hd
          (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) z' ((hsub f').1 hz') e
        rw [sideCurve_splitPos_left ht']
        rcases (h.faceMap_eq_iff _ _).1 h1 with h3 | ⟨h3 | h3, -⟩
        · exact .inr ⟨h3, h2⟩
        · exact .inr ⟨h3, h2⟩
        · exact .inl ⟨h3, h2⟩
    cover := fun x => by
      obtain ⟨f', z, hz, rfl⟩ := L'.cover x
      obtain ⟨f, rfl⟩ := h.faceMap_surjective f'
      by_cases hf : f = M.face d ∨ f = M.face (M.flip d)
      · have hf0 : h.faceMap f = h.faceMap (M.face d) :=
          (h.faceMap_eq_iff _ _).2 (.inr ⟨hf, .inl rfl⟩)
        rw [hf0] at hz
        rcases le_total 0 (chordHeight L'.pos (startCorner h hq) (endCorner h hq) z) with h1 | h1
        · exact ⟨M.face d, z, by rw [hpos, eg]; exact ⟨hz, h1⟩, by rw [hf0]⟩
        · exact ⟨M.face (M.flip d), z, by rw [hpos, er]; exact ⟨hz, h1⟩, by rw [hf0, heq]⟩
      · obtain ⟨h1, h2⟩ := not_or.1 hf
        obtain ⟨-, e, -⟩ := splitPos_isPolygon_of_ne L'.isPolygon h1 h2
        exact ⟨f, z, by rw [hpos, e]; exact hz, rfl⟩ }, rfl, fun f => rfl, hι⟩

/-- The charts of the faces at a regular edge glue to a chart of the face without it. -/
theorem Layout.exists_merge [T2Space S] (L : Layout σ M q) (h : M.IsEdgeErasure M' ι d) {q' : ℕ}
    (hq' : 0 < q') (pos : D' × Fin q' → ℂ)
    (hP : ∀ f, IsPolygon (faceParts M' q' f) (nextPart (nextDart M')) pos)
    (hd : IsDiagonal (faceParts M' q' (h.faceMap (M.face d))) pos (startCorner h hq')
      (endCorner h hq')) :
    ∃ L' : Layout σ M' q', L'.pos = pos ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, L'.path x t = L.path (ι x) t := by
  classical
  obtain ⟨L₂, e₂, hL₂⟩ := L.exists_recharge hq' (splitPos h hq' pos) (splitPos_isPolygon hP hd)
  set f₀ := h.faceMap (M.face d) with hf₀
  set a := startCorner h hq'
  set b := endCorner h hq'
  obtain ⟨-, eg, eg'⟩ := splitPos_isPolygon_left hP hd
  obtain ⟨-, er, er'⟩ := splitPos_isPolygon_right hP hd
  rw [← e₂] at eg eg' er er'
  let some' : F' → F := fun f => M.face (ι (Function.surjInv M'.face_surjective f))
  have hsome : ∀ f, h.faceMap (some' f) = f := fun f =>
    (h.faceMap_face _).trans (Function.surjInv_eq M'.face_surjective f)
  have hne : ∀ f, f ≠ f₀ → some' f ≠ M.face d ∧ some' f ≠ M.face (M.flip d) := fun f hf =>
    ⟨fun e => hf (by rw [← hsome f, e]), fun e => hf (by
      rw [← hsome f, e, hf₀, h.faceMap_eq_iff]
      exact .inr ⟨.inr rfl, .inl rfl⟩)⟩
  have hother : ∀ f, f ≠ f₀ → facePolygon M L₂.pos (some' f) = facePolygon M' pos f ∧
      openFacePolygon M L₂.pos (some' f) = openFacePolygon M' pos f := fun f hf => by
    obtain ⟨-, e, e'⟩ := splitPos_isPolygon_of_ne (h := h) (hq := hq') hP (hne f hf).1 (hne f hf).2
    rw [e₂, e, e', hsome]
    exact ⟨rfl, rfl⟩
  let glue : ℂ → S := fun z =>
    if 0 ≤ chordHeight pos a b z then L₂.chart (M.face d) z else L₂.chart (M.face (M.flip d)) z
  let chart : F' → ℂ → S := fun f => if f = f₀ then glue else L₂.chart (some' f)
  have hchart₀ : chart f₀ = glue := if_pos rfl
  have hchart : ∀ f, f ≠ f₀ → chart f = L₂.chart (some' f) := fun f hf => if_neg hf
  have hagree : ∀ z ∈ facePolygon M' pos f₀, chordHeight pos a b z = 0 →
      L₂.chart (M.face d) z = L₂.chart (M.face (M.flip d)) z := by
    intro z hz hz0
    obtain ⟨t, ht, rfl⟩ := (hP f₀).mem_segment_of_mem hd (mem_faceParts.2 (face_startCorner h hq'))
      (mem_faceParts.2 (face_endCorner h hq')) hz hz0
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := L₂.seam d (1 - t) ht'
    rw [sub_sub_cancel, e₂, sideCurve_splitPos_left ht, sideCurve_splitPos_right ht',
      AffineMap.lineMap_apply_one_sub] at this
    exact this.symm
  have hgl : ∀ z ∈ facePolygon M L₂.pos (M.face d), glue z = L₂.chart (M.face d) z := fun z hz =>
    if_pos (eg ▸ hz).2
  have hgr : ∀ z ∈ facePolygon M L₂.pos (M.face (M.flip d)),
      glue z = L₂.chart (M.face (M.flip d)) z := fun z hz => by
    rw [er] at hz
    simp only [glue]
    split_ifs with h1
    · exact hagree z hz.1 (le_antisymm hz.2 h1)
    · rfl
  -- every face of `M` lies in the chart of its new face
  have hkey : ∀ g, ∀ z ∈ facePolygon M L₂.pos g,
      z ∈ facePolygon M' pos (h.faceMap g) ∧ chart (h.faceMap g) z = L₂.chart g z := by
    intro g z hz
    by_cases hg : g = M.face d
    · subst hg
      exact ⟨(eg ▸ hz).1, by rw [hchart₀]; exact hgl z hz⟩
    by_cases hg' : g = M.face (M.flip d)
    · subst hg'
      rw [show h.faceMap (M.face (M.flip d)) = f₀ from
        (h.faceMap_eq_iff _ _).2 (.inr ⟨.inr rfl, .inl rfl⟩)]
      exact ⟨(er ▸ hz).1, by rw [hchart₀]; exact hgr z hz⟩
    have hf : h.faceMap g ≠ f₀ := fun e => by
      rcases (h.faceMap_eq_iff _ _).1 e with e | ⟨e | e, -⟩
      · exact hg e
      · exact hg e
      · exact hg' e
    have hs : some' (h.faceMap g) = g := by
      rcases (h.faceMap_eq_iff _ _).1 (hsome (h.faceMap g)) with e | ⟨-, e | e⟩
      · exact e
      · exact absurd e hg
      · exact absurd e hg'
    refine ⟨?_, by rw [hchart _ hf, hs]⟩
    rw [← (hother _ hf).1, hs]; exact hz
  have hback : ∀ f, ∀ z ∈ facePolygon M' pos f, ∃ g, h.faceMap g = f ∧
      z ∈ facePolygon M L₂.pos g ∧ (f ≠ f₀ → g = some' f) := by
    intro f z hz
    by_cases hf : f = f₀
    · subst hf
      rcases le_total 0 (chordHeight pos a b z) with h1 | h1
      · exact ⟨M.face d, rfl, eg.symm ▸ ⟨hz, h1⟩, fun e => absurd rfl e⟩
      · exact ⟨M.face (M.flip d), (h.faceMap_eq_iff _ _).2 (.inr ⟨.inr rfl, .inl rfl⟩),
          er.symm ▸ ⟨hz, h1⟩, fun e => absurd rfl e⟩
    · exact ⟨some' f, hsome f, (hother f hf).1.symm ▸ hz, fun _ => rfl⟩
  have hpath : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      chart (M'.face x) (sideCurve M' pos x t) = L₂.path (ι x) t := fun x t ht => by
    have := (hkey _ _ (L₂.sideCurve_mem (ι x) ht)).2
    rw [h.faceMap_face, e₂, sideCurve_splitPos_ι] at this
    rw [this, Layout.path, e₂, sideCurve_splitPos_ι]
  have hopen : ∀ f, ∀ z ∈ openFacePolygon M' pos f, ∀ g, ∀ z' ∈ facePolygon M L₂.pos g,
      chart f z = L₂.chart g z' → h.faceMap g = f ∧ z' = z := by
    intro f z hz g z' hz' e
    by_cases hf : f = f₀
    · subst hf
      rw [hchart₀] at e
      rcases lt_trichotomy (chordHeight pos a b z) 0 with h1 | h1 | h1
      · have hm : z ∈ openFacePolygon M L₂.pos (M.face (M.flip d)) := er'.symm ▸ ⟨hz, h1⟩
        rw [hgr z (openPolygon_subset hm)] at e
        obtain ⟨rfl, e2⟩ := L₂.eq_of_open _ g z hm z' hz' e
        exact ⟨(h.faceMap_eq_iff _ _).2 (.inr ⟨.inr rfl, .inl rfl⟩), e2⟩
      · obtain ⟨t, ht, ez⟩ := (hP f₀).mem_segment_of_mem hd
          (mem_faceParts.2 (face_startCorner h hq')) (mem_faceParts.2 (face_endCorner h hq'))
          (openPolygon_subset hz) h1
        have ht' : t ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨ht.1.lt_of_ne' fun e0 => ?_, ht.2.lt_of_ne fun e1 => ?_⟩
          · rw [ez, e0, AffineMap.lineMap_apply_zero,
              ← sidePoint_zero (next := nextPart (nextDart M')) (pos := pos) (i := a)] at hz
            exact IsPolygon.sidePoint_notMem (mem_faceParts.2 (face_startCorner h hq')) 0 hz
          · rw [ez, e1, AffineMap.lineMap_apply_one,
              ← sidePoint_zero (next := nextPart (nextDart M')) (pos := pos) (i := b)] at hz
            exact IsPolygon.sidePoint_notMem (mem_faceParts.2 (face_endCorner h hq')) 0 hz
        have hm : z ∈ facePolygon M L₂.pos (M.face d) :=
          eg.symm ▸ ⟨openPolygon_subset hz, h1.ge⟩
        rw [hgl z hm] at e
        have ec : sideCurve M L₂.pos d t = z := by rw [e₂, sideCurve_splitPos_left ht, ez]
        rw [← ec] at e
        rcases L₂.eq_of_side d g t ht' z' hz' e with ⟨hg, e2⟩ | ⟨hg, e2⟩
        · exact ⟨by rw [hg], e2.trans ec⟩
        · refine ⟨by rw [hg, hf₀, h.faceMap_eq_iff]; exact .inr ⟨.inr rfl, .inl rfl⟩, ?_⟩
          rw [e2, e₂, sideCurve_splitPos_right ⟨by linarith [ht'.2], by linarith [ht'.1]⟩,
            AffineMap.lineMap_apply_one_sub, ez]
      · have hm : z ∈ openFacePolygon M L₂.pos (M.face d) := eg'.symm ▸ ⟨hz, h1⟩
        rw [hgl z (openPolygon_subset hm)] at e
        obtain ⟨rfl, e2⟩ := L₂.eq_of_open _ g z hm z' hz' e
        exact ⟨rfl, e2⟩
    · rw [hchart f hf] at e
      obtain ⟨rfl, e2⟩ := L₂.eq_of_open _ g z ((hother f hf).2.symm ▸ hz) z' hz' e
      exact ⟨hsome f, e2⟩
  refine ⟨{
    chart := chart
    pos := pos
    parts_pos := hq'
    isPolygon := hP
    isPLMap := fun f => by
      by_cases hf : f = f₀
      · subst hf
        rw [hchart₀]
        have hU : facePolygon M' pos f₀ =
            facePolygon M L₂.pos (M.face d) ∪ facePolygon M L₂.pos (M.face (M.flip d)) := by
          rw [eg, er, ← inter_union_distrib_left]
          exact (inter_eq_left.2 fun z _ => le_total 0 (chordHeight pos a b z)).symm
        rw [hU]
        exact isPLMap_union (isClosed_polygon _) (isClosed_polygon _)
          (isPLMap_congr (L₂.isPLMap _) hgl) (isPLMap_congr (L₂.isPLMap _) hgr)
      · rw [hchart f hf, ← (hother f hf).1]
        exact L₂.isPLMap _
    positive := fun f z hz => by
      by_cases hf : f = f₀
      swap
      · rw [hchart f hf]
        exact L₂.positive _ z ((hother f hf).2.symm ▸ hz)
      subst hf
      rw [hchart₀]
      have hU : facePolygon M' pos f₀ =
          facePolygon M L₂.pos (M.face d) ∪ facePolygon M L₂.pos (M.face (M.flip d)) := by
        rw [eg, er, ← inter_union_distrib_left]
        exact (inter_eq_left.2 fun z _ => le_total 0 (chordHeight pos a b z)).symm
      have hPL := isPLMap_union (g := glue) (isClosed_polygon _) (isClosed_polygon _)
        (isPLMap_congr (L₂.isPLMap (M.face d)) hgl)
        (isPLMap_congr (L₂.isPLMap (M.face (M.flip d))) hgr)
      rw [← hU] at hPL
      intro e he hze
      have hcont : ContinuousOn glue (facePolygon M' pos f₀) :=
        continuousOn_iff_continuous_domRestrict.2 hPL.1
      obtain ⟨u, hu, A, hA⟩ := hPL.2 e (σ.subset_maximalAtlas he) ⟨z, openPolygon_subset hz⟩ hze
      obtain ⟨W, hW, hWu⟩ := (mem_nhds_subtype _ _ _).1 hu
      have hOnhds : openFacePolygon M' pos f₀ ∈ 𝓝 z :=
        (isOpen_openPolygon (hP f₀).finite).mem_nhds hz
      have hsrc : glue ⁻¹' e.source ∈ 𝓝 z :=
        (hcont.continuousAt (mem_of_superset hOnhds openPolygon_subset)).preimage_mem_nhds
          (e.open_source.mem_nhds hze)
      obtain ⟨O, hOsub, hO, hzO⟩ :=
        mem_nhds_iff.1 (inter_mem (inter_mem hW hOnhds) hsrc)
      -- away from the line the glued chart is positive
      set O' := O ∩ {w | chordHeight pos a b w ≠ 0} with hO'
      have hheight : Continuous (chordHeight pos a b) := by
        unfold chordHeight cross; fun_prop
      have hO'o : IsOpen O' := hO.inter (isOpen_ne_fun hheight continuous_const)
      have hdense : O ⊆ closure O' := fun w hw =>
        mem_closure_iff.2 fun U hU hwU => by
          set n : ℂ := Complex.I * (pos b - pos a)
          have hev : ∀ᶠ ε : ℝ in 𝓝 0, w + ε • n ∈ U ∩ O :=
            (by fun_prop : ContinuousAt (fun ε : ℝ => w + ε • n) 0).preimage_mem_nhds
              (by simpa using (hU.inter hO).mem_nhds ⟨hwU, hw⟩)
          have hlin : ∀ ε : ℝ, chordHeight pos a b (w + ε • n) =
              chordHeight pos a b w + ε * Complex.normSq (pos b - pos a) := fun ε => by
            simp [chordHeight, cross, n, Complex.normSq_apply]; ring
          have hpos' := Complex.normSq_pos.2 (IsPolygon.chord_ne hd)
          have hfin : ∀ᶠ ε : ℝ in 𝓝[≠] 0, chordHeight pos a b (w + ε • n) ≠ 0 := by
            by_cases h0 : chordHeight pos a b w = 0
            · filter_upwards [eventually_mem_nhdsWithin] with ε hε
              rw [hlin, h0, zero_add]
              exact mul_ne_zero hε hpos'.ne'
            · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
              exact ((hheight.comp (by fun_prop : Continuous fun ε : ℝ => w + ε • n)).continuousAt
                (x := 0)).eventually_ne (by simpa using h0)
          obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hfin).exists
          exact ⟨_, h1, h2, h3⟩
      have hsel : ∀ w ∈ O, ∃ c ∈ A, e (glue w) = c w := fun w hw => by
        obtain ⟨⟨hwW, hwo⟩, -⟩ := hOsub hw
        exact hA ⟨w, openPolygon_subset hwo⟩ (hWu hwW)
      have hgc : ContinuousOn (e ∘ glue) O := fun w hw => by
        obtain ⟨⟨-, hwo⟩, hws⟩ := hOsub hw
        exact ((e.continuousAt hws).comp (hcont.continuousAt (mem_of_superset
          ((isOpen_openPolygon (hP f₀).finite).mem_nhds hwo)
            openPolygon_subset))).continuousWithinAt
      have hsigned : ∀ w ∈ O', PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (e ∘ glue) w := by
        intro w hw
        obtain ⟨⟨-, hwo⟩, hws⟩ := hOsub hw.1
        rcases lt_or_gt_of_ne hw.2 with h1 | h1
        · have hm : w ∈ openFacePolygon M L₂.pos (M.face (M.flip d)) := er'.symm ▸ ⟨hwo, h1⟩
          obtain ⟨v, hv, B, hB, hBv⟩ := L₂.positive _ w hm e he
            (by rw [← hgr w (openPolygon_subset hm)]; exact hws)
          refine ⟨v ∩ openFacePolygon M L₂.pos (M.face (M.flip d)), inter_mem hv
            ((isOpen_openPolygon (L₂.isPolygon _).finite).mem_nhds hm), B, hB, fun y hy => ?_⟩
          obtain ⟨c, hc, e'⟩ := hBv y hy.1
          exact ⟨c, hc, by rw [Function.comp_apply, hgr y (openPolygon_subset hy.2)]; exact e'⟩
        · have hm : w ∈ openFacePolygon M L₂.pos (M.face d) := eg'.symm ▸ ⟨hwo, h1⟩
          obtain ⟨v, hv, B, hB, hBv⟩ := L₂.positive _ w hm e he
            (by rw [← hgl w (openPolygon_subset hm)]; exact hws)
          refine ⟨v ∩ openFacePolygon M L₂.pos (M.face d), inter_mem hv
            ((isOpen_openPolygon (L₂.isPolygon _).finite).mem_nhds hm), B, hB, fun y hy => ?_⟩
          obtain ⟨c, hc, e'⟩ := hBv y hy.1
          exact ⟨c, hc, by rw [Function.comp_apply, hgl y (openPolygon_subset hy.2)]; exact e'⟩
      refine ⟨O, hO.mem_nhds hzO, A.filter fun c => 0 < LinearMap.det c.linear,
        fun c hc => by simpa using (Finset.mem_filter.1 hc).2, fun w hw => ?_⟩
      obtain ⟨c, hc, hdet, e'⟩ :=
        exists_pos_selection hO'o inter_subset_left hdense hgc hsel hsigned hw
      exact ⟨c, Finset.mem_filter.2 ⟨hc, hdet⟩, e'⟩
    seam := fun x t ht => by
      rw [hpath _ t ht, hpath x _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, h.flip_apply]
      exact L₂.path_flip _ ht
    vert_eq := fun x x' e => by
      rw [hpath x 0 ⟨le_rfl, zero_le_one⟩, hpath x' 0 ⟨le_rfl, zero_le_one⟩] at e
      exact (h.vert_eq_iff x x').2 (L₂.vert_eq _ _ e)
    eq_of_open := fun f f' z hz z' hz' e => by
      obtain ⟨g, hg, hzg, -⟩ := hback f' z' hz'
      have := (hkey g z' hzg).2
      rw [hg] at this
      rw [this] at e
      obtain ⟨e1, e2⟩ := hopen f z hz g z' hzg e
      exact ⟨hg.symm.trans e1, e2⟩
    eq_of_side := fun x f' t ht z' hz' e => by
      obtain ⟨g, hg, hzg, -⟩ := hback f' z' hz'
      have h' := (hkey g z' hzg).2
      rw [hg] at h'
      rw [h', hpath x t (Ioo_subset_Icc_self ht)] at e
      rcases L₂.eq_of_side (ι x) g t ht z' hzg e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨by rw [← hg, h1, h.faceMap_face], by rw [h2, e₂, sideCurve_splitPos_ι]⟩
      · rw [← h.flip_apply] at h1 h2
        exact .inr ⟨by rw [← hg, h1, h.faceMap_face], by rw [h2, e₂, sideCurve_splitPos_ι]⟩
    cover := fun x => by
      obtain ⟨g, z, hz, rfl⟩ := L₂.cover x
      exact ⟨h.faceMap g, z, (hkey g z hz).1, (hkey g z hz).2⟩ }, rfl,
    fun x t ht => (hpath x t ht).trans (hL₂ _ t ht)⟩

end BordismPresentation.StringNets
