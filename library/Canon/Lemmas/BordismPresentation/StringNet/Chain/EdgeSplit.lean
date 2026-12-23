import Canon.Lemmas.BordismPresentation.StringNet.Chain.Diagonal
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Layout
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Parts
import Canon.Lemmas.StringNet.EdgeErasureLift

/-!
# The polygons of the faces at an erased edge

A diagonal of the polygon of the new face between the ends of the erased edge gives polygons for
all faces before the erasure, the erased edge straight along the diagonal.
-/

namespace BordismPresentation.StringNets

open Set

universe t

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {q : ℕ}

open Classical in
/-- The step of the face walk after an edge is erased. -/
theorem nextDart_eraseEdge (h : M.IsEdgeErasure M' ι d) (x : D') :
    ι (nextDart M' x) = if nextDart M (ι x) = d then nextDart M (M.flip d)
      else if nextDart M (ι x) = M.flip d then nextDart M d else nextDart M (ι x) := by
  obtain ⟨n, hn, hm⟩ := h.faceStep_firstReturn x
  set σ := (M.rot⁻¹ * M.flip) * Equiv.swap d (M.flip d) with hσ
  have h1 : σ (ι x) = nextDart M (ι x) := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h.ne_left x) (h.ne_right x)]
    rfl
  have hσd : σ d = nextDart M (M.flip d) := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; rfl
  have hσd' : σ (M.flip d) = nextDart M d := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; rfl
  have hout : ∀ z, z ∈ ({d, M.flip d} : Set D) ↔ z ∉ range ι := fun z => by
    rw [h.range_eq, mem_compl_iff, not_not]
  have hin : ∀ z, z ∈ range ι → ∀ (k : ℕ), σ^[k + 1] (ι x) = z → n ≤ k := fun z hz k e => by
    by_contra hk
    exact hm k (not_le.1 hk) (e ▸ hz)
  have hn0 : ∀ k, (∀ m < k, σ^[m + 1] (ι x) ∉ range ι) → σ^[k + 1] (ι x) ∈ range ι → n = k := by
    intro k hk hk'
    rcases lt_trichotomy n k with h' | h' | h'
    · exact absurd ⟨_, hn⟩ (hk n h')
    · exact h'
    · exact absurd hk' (hm k h')
  have step : (M.rot⁻¹ * M.flip) (ι x) = nextDart M (ι x) := rfl
  show ι ((M'.rot⁻¹ * M'.flip) x) = _
  rw [hn]
  split_ifs with ha hb
  · obtain ⟨xa, hxa⟩ : nextDart M (M.flip d) ∈ range ι := by
      have := _root_.StringNet.exists_next_eq h.symm
      exact this
    have : n = 1 := hn0 1 (fun m hm' => by
        obtain rfl : m = 0 := by omega
        rw [Function.iterate_one, h1, ha, ← hout]
        exact .inl rfl)
      (by rw [Function.iterate_succ_apply', Function.iterate_one, h1, ha, hσd]; exact ⟨xa, hxa⟩)
    rw [this, Function.iterate_succ_apply', Function.iterate_one, h1, ha, hσd]
  · obtain ⟨xb, hxb⟩ : nextDart M d ∈ range ι := _root_.StringNet.exists_next_eq h
    have : n = 1 := hn0 1 (fun m hm' => by
        obtain rfl : m = 0 := by omega
        rw [Function.iterate_one, h1, hb, ← hout]
        exact .inr rfl)
      (by rw [Function.iterate_succ_apply', Function.iterate_one, h1, hb, hσd']; exact ⟨xb, hxb⟩)
    rw [this, Function.iterate_succ_apply', Function.iterate_one, h1, hb, hσd']
  · have : n = 0 := hn0 0 (fun m hm' => absurd hm' (Nat.not_lt_zero m))
      (by rw [Function.iterate_one, h1, h.range_eq]; simp [ha, hb])
    rw [this, Function.iterate_one, h1]

/-- Two sides with the same points at the ends of their parts are the same curve. -/
theorem sideCurve_congr {pos : D × Fin q → ℂ} {pos' : D' × Fin q → ℂ} {y : D} {x : D'}
    (hq : 0 < q) (h0 : ∀ r : Fin q, pos (y, r) = pos' (x, r))
    (h1 : pos (nextPart (nextDart M) (y, ⟨q - 1, Nat.sub_lt hq one_pos⟩)) =
      pos' (nextPart (nextDart M') (x, ⟨q - 1, Nat.sub_lt hq one_pos⟩))) (t : ℝ) :
    sideCurve M pos y t = sideCurve M' pos' x t := by
  rw [sideCurve, sideCurve, dif_pos hq, dif_pos hq]
  simp only [sidePoint]
  set r : Fin q := ⟨min ⌊t * q⌋₊ (q - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hq one_pos)⟩
  rw [h0]
  congr 1
  by_cases hr : r.1 + 1 < q
  · simp only [nextPart, dif_pos hr]
    exact congrArg _ (h0 _)
  · have : r = ⟨q - 1, Nat.sub_lt hq one_pos⟩ := Fin.ext (by
      have := r.2; show r.1 = q - 1; omega)
    rw [this]
    exact congrArg _ h1

variable (h : M.IsEdgeErasure M' ι d)

/-- The start of the erased edge as a corner after the erasure. -/
noncomputable def startCorner (hq : 0 < q) : D' × Fin q :=
  ((_root_.StringNet.exists_next_eq h.symm).choose, ⟨0, hq⟩)

/-- The end of the erased edge as a corner after the erasure. -/
noncomputable def endCorner (hq : 0 < q) : D' × Fin q :=
  ((_root_.StringNet.exists_next_eq h).choose, ⟨0, hq⟩)

theorem ι_startCorner (hq : 0 < q) : ι (startCorner h hq).1 = nextDart M (M.flip d) :=
  (_root_.StringNet.exists_next_eq h.symm).choose_spec

theorem ι_endCorner (hq : 0 < q) : ι (endCorner h hq).1 = nextDart M d :=
  (_root_.StringNet.exists_next_eq h).choose_spec

theorem face_endCorner (hq : 0 < q) : M'.face (endCorner h hq).1 = h.faceMap (M.face d) := by
  rw [← h.faceMap_face, ι_endCorner h hq, face_nextDart]

theorem face_startCorner (hq : 0 < q) : M'.face (startCorner h hq).1 = h.faceMap (M.face d) := by
  rw [← h.faceMap_face, ι_startCorner h hq, face_nextDart, h.faceMap_eq_iff]
  exact .inr ⟨.inr rfl, .inl rfl⟩

include h in
theorem ι_eq_iff_face {f : F} (hf : f ≠ M.face d) (hf' : f ≠ M.face (M.flip d)) (x : D') :
    M'.face x = h.faceMap f ↔ M.face (ι x) = f := by
  rw [← h.faceMap_face, h.faceMap_eq_iff]
  exact ⟨fun e => e.resolve_right fun e' => e'.2.elim hf hf', .inl⟩

open Classical in
/-- The points of the parts before the erasure: those after it, and equally spaced points of the
diagonal on the erased edge. -/
noncomputable def splitPos (hq : 0 < q) (pos' : D' × Fin q → ℂ) (a : D × Fin q) : ℂ :=
  if hy : a.1 ∈ range ι then pos' (hy.choose, a.2)
  else if a.1 = d then
    AffineMap.lineMap (pos' (startCorner h hq)) (pos' (endCorner h hq)) ((a.2.1 : ℝ) / q)
  else AffineMap.lineMap (pos' (endCorner h hq)) (pos' (startCorner h hq)) ((a.2.1 : ℝ) / q)

variable {h} {hq : 0 < q} {pos' : D' × Fin q → ℂ}

theorem splitPos_ι (x : D') (r : Fin q) : splitPos h hq pos' (ι x, r) = pos' (x, r) := by
  have hy : ι x ∈ range ι := ⟨x, rfl⟩
  rw [splitPos, dif_pos hy]
  exact congrArg (fun y => pos' (y, r)) (h.injective hy.choose_spec)

theorem splitPos_left (r : Fin q) : splitPos h hq pos' (d, r) =
    AffineMap.lineMap (pos' (startCorner h hq)) (pos' (endCorner h hq)) ((r.1 : ℝ) / q) := by
  have hy : d ∉ range ι := fun ⟨x, hx⟩ => h.ne_left x hx
  rw [splitPos, dif_neg hy, if_pos rfl]

theorem splitPos_right (r : Fin q) : splitPos h hq pos' (M.flip d, r) =
    AffineMap.lineMap (pos' (endCorner h hq)) (pos' (startCorner h hq)) ((r.1 : ℝ) / q) := by
  have hy : M.flip d ∉ range ι := fun ⟨x, hx⟩ => h.ne_right x hx
  rw [splitPos, dif_neg hy, if_neg (M.flip_ne d)]

theorem splitPos_next_ι (x : D') :
    splitPos h hq pos' (nextDart M (ι x), ⟨0, hq⟩) = pos' (nextDart M' x, ⟨0, hq⟩) := by
  classical
  have e := nextDart_eraseEdge h x
  split_ifs at e with h1 h2
  · rw [h1, splitPos_left, Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero, startCorner]
    rw [← ι_startCorner h hq] at e
    rw [h.injective e]; rfl
  · rw [h2, splitPos_right, Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero, endCorner]
    rw [← ι_endCorner h hq] at e
    rw [h.injective e]; rfl
  · rw [← e, splitPos_ι]

theorem splitPos_nextPart (x : D') (r : Fin q) :
    splitPos h hq pos' (nextPart (nextDart M) (ι x, r)) =
      pos' (nextPart (nextDart M') (x, r)) := by
  simp only [nextPart]
  split_ifs
  · exact splitPos_ι x _
  · exact splitPos_next_ι x

theorem splitPos_nextPart_left (r : Fin q) : splitPos h hq pos' (nextPart (nextDart M) (d, r)) =
    AffineMap.lineMap (pos' (startCorner h hq)) (pos' (endCorner h hq))
      (((r.1 : ℝ) + 1) / q) := by
  simp only [nextPart]
  split_ifs with hr
  · rw [splitPos_left]; norm_num
  · have : ((r.1 : ℝ) + 1) / q = 1 := by
      rw [div_eq_one_iff_eq (by exact_mod_cast hq.ne')]
      have h2 : r.1 + 1 = q := by have := r.2; omega
      exact_mod_cast h2
    rw [this, AffineMap.lineMap_apply_one, ← ι_endCorner h hq, splitPos_ι]
    rfl

theorem sideCurve_splitPos_ι (x : D') (t : ℝ) :
    sideCurve M (splitPos h hq pos') (ι x) t = sideCurve M' pos' x t :=
  sideCurve_congr hq (fun r => splitPos_ι x r) (splitPos_nextPart x _) t

theorem sideCurve_splitPos_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sideCurve M (splitPos h hq pos') d t =
      AffineMap.lineMap (pos' (startCorner h hq)) (pos' (endCorner h hq)) t := by
  obtain ⟨r, u, hu, rfl⟩ : ∃ (r : Fin q), ∃ u ∈ Icc (0 : ℝ) 1, t = ((r.1 : ℝ) + u) / q := by
    rcases eq_or_lt_of_le ht.2 with rfl | e
    · refine ⟨⟨q - 1, Nat.sub_lt hq one_pos⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have : ((q - 1 : ℕ) : ℝ) + 1 = q := by exact_mod_cast Nat.sub_add_cancel hq
      rw [this, div_self]; exact_mod_cast hq.ne'
    · obtain ⟨r, u, hu, e'⟩ := exists_part_time hq ⟨ht.1, e⟩
      exact ⟨r, u, Ico_subset_Icc_self hu, e'⟩
  rw [sideCurve_part _ d r hu, sidePoint, splitPos_left, splitPos_nextPart_left]
  simp only [AffineMap.lineMap_apply_module]
  match_scalars <;> ring

theorem sideCurve_splitPos_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sideCurve M (splitPos h hq pos') (M.flip d) t =
      AffineMap.lineMap (pos' (endCorner h hq)) (pos' (startCorner h hq)) t := by
  have key : ∀ r : Fin q, splitPos h hq pos' (nextPart (nextDart M) (M.flip d, r)) =
      AffineMap.lineMap (pos' (endCorner h hq)) (pos' (startCorner h hq))
        (((r.1 : ℝ) + 1) / q) := by
    intro r
    simp only [nextPart]
    split_ifs with hr
    · rw [splitPos_right]; norm_num
    · have : ((r.1 : ℝ) + 1) / q = 1 := by
        rw [div_eq_one_iff_eq (by exact_mod_cast hq.ne')]
        have h2 : r.1 + 1 = q := by have := r.2; omega
        exact_mod_cast h2
      rw [this, AffineMap.lineMap_apply_one, ← ι_startCorner h hq, splitPos_ι]
      rfl
  obtain ⟨r, u, hu, rfl⟩ : ∃ (r : Fin q), ∃ u ∈ Icc (0 : ℝ) 1, t = ((r.1 : ℝ) + u) / q := by
    rcases eq_or_lt_of_le ht.2 with rfl | e
    · refine ⟨⟨q - 1, Nat.sub_lt hq one_pos⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have : ((q - 1 : ℕ) : ℝ) + 1 = q := by exact_mod_cast Nat.sub_add_cancel hq
      rw [this, div_self]; exact_mod_cast hq.ne'
    · obtain ⟨r, u, hu, e'⟩ := exists_part_time hq ⟨ht.1, e⟩
      exact ⟨r, u, Ico_subset_Icc_self hu, e'⟩
  rw [sideCurve_part _ _ r hu, sidePoint, splitPos_right, key]
  simp only [AffineMap.lineMap_apply_module]
  match_scalars <;> ring

section Polygons

variable (hP : ∀ f, IsPolygon (faceParts M' q f) (nextPart (nextDart M')) pos')
  (hd : IsDiagonal (faceParts M' q (h.faceMap (M.face d))) pos' (startCorner h hq)
    (endCorner h hq))
include hP hd

/-- Corners of the face on the left of the erased dart lie left of the diagonal. -/
theorem mem_leftCorners_of_face {x : D'} (hx : M.face (ι x) = M.face d) (r : Fin q) :
    (x, r) ∈ leftCorners (faceParts M' q (h.faceMap (M.face d))) pos' (startCorner h hq)
      (endCorner h hq) := by
  classical
  set a := startCorner h hq with ha
  set b := endCorner h hq with hb
  have has : a ∈ faceParts M' q (h.faceMap (M.face d)) := mem_faceParts.2 (face_startCorner h hq)
  have hbs : b ∈ faceParts M' q (h.faceMap (M.face d)) := mem_faceParts.2 (face_endCorner h hq)
  set L := leftCorners (faceParts M' q (h.faceMap (M.face d))) pos' a b
  -- along one dart
  have along : ∀ x : D', (x, (⟨0, hq⟩ : Fin q)) ∈ L → ∀ r : Fin q, (x, r) ∈ L := by
    intro x h0
    rintro ⟨n, hn⟩
    induction n with
    | zero => exact h0
    | succ n ih =>
      have h1 := ih (by omega)
      have e : nextPart (nextDart M') (x, ⟨n, by omega⟩) = (x, (⟨n + 1, hn⟩ : Fin q)) := by
        simp [nextPart, hn]
      refine ⟨mem_faceParts.2 (mem_faceParts.1 (show _ ∈ faceParts M' q _ from h1.1)),
        fun e1 => ?_, ?_⟩
      · have := congrArg (fun z : D' × Fin q => z.2.1) e1
        simp [ha, startCorner] at this
      · rw [← e]
        exact (hP _).chordHeight_next_nonneg hd has hbs h1
  let P : D → Prop := fun y => y = d ∨ ∃ x, ι x = y ∧ ∀ r : Fin q, (x, r) ∈ L
  have hstep : ∀ y, P y → P (nextDart M y) := by
    rintro y (rfl | ⟨x, rfl, hxL⟩)
    · exact .inr ⟨b.1, ι_endCorner h hq, along _ (IsPolygon.end_mem_leftCorners hd hbs)⟩
    · have e := nextDart_eraseEdge h x
      have hlast := hxL ⟨q - 1, Nat.sub_lt hq one_pos⟩
      have e2 : nextPart (nextDart M') (x, (⟨q - 1, Nat.sub_lt hq one_pos⟩ : Fin q)) =
          (nextDart M' x, ⟨0, hq⟩) := by
        simp only [nextPart]; rw [dif_neg (by omega)]
      split_ifs at e with h1 h2
      · exact .inl h1
      · rw [← ι_endCorner h hq] at e
        exfalso
        apply (hP _).next_ne_of_leftCorners hd has hbs hlast
        rw [e2, h.injective e]; rfl
      · refine .inr ⟨nextDart M' x, e, along _ ⟨?_, fun e1 => ?_, ?_⟩⟩
        · refine mem_faceParts.2 ?_
          show M'.face (nextDart M' x) = _
          rw [face_nextDart]; exact mem_faceParts.1 hlast.1
        · have e3 : nextDart M' x = a.1 := congrArg Prod.fst e1
          rw [e3, ι_startCorner h hq] at e
          exact h.ne_right x ((M.rot⁻¹ * M.flip).injective e).symm
        · rw [← e2]
          exact (hP _).chordHeight_next_nonneg hd has hbs hlast
  have hall : ∀ n : ℕ, P (((M.rot⁻¹ * M.flip) ^ n) d) := by
    intro n
    induction n with
    | zero => exact .inl rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep _ ih
  obtain ⟨n, hn⟩ := ((M.face_eq_iff _ _).1 hx.symm).exists_nat_pow_eq
  rcases hn ▸ hall n with e | ⟨x', e, hL⟩
  · exact absurd e (h.ne_left x)
  · exact h.injective e ▸ hL r

/-- Corners of the face on the right of the erased dart lie right of the diagonal. -/
theorem mem_leftCorners_of_face_flip {x : D'} (hx : M.face (ι x) = M.face (M.flip d)) (r : Fin q) :
    (x, r) ∈ leftCorners (faceParts M' q (h.faceMap (M.face d))) pos' (endCorner h hq)
      (startCorner h hq) := by
  have e : startCorner h.symm hq = endCorner h hq := by
    refine Prod.ext (h.injective ?_) rfl
    rw [ι_startCorner h.symm hq, ι_endCorner h hq, M.flip_flip]
  have e' : endCorner h.symm hq = startCorner h hq := rfl
  have ef : h.symm.faceMap (M.face (M.flip d)) = h.faceMap (M.face d) := by
    rw [← face_endCorner h.symm hq, e', face_startCorner]
  have := mem_leftCorners_of_face (h := h.symm) (hq := hq) hP
    (by rw [e, e', ef]; exact hd.symm) hx r
  rwa [e, e', ef] at this

/-- The corners left of the diagonal are those of the face on the left of the erased dart. -/
theorem face_of_mem_leftCorners {a : D' × Fin q}
    (ha : a ∈ leftCorners (faceParts M' q (h.faceMap (M.face d))) pos' (startCorner h hq)
      (endCorner h hq)) : M.face (ι a.1) = M.face d := by
  have hf := mem_faceParts.1 ha.1
  rw [← h.faceMap_face, h.faceMap_eq_iff] at hf
  rcases hf with hf | ⟨hf | hf, -⟩
  · exact hf
  · exact hf
  · exfalso
    obtain ⟨hm, hne, hle⟩ := mem_leftCorners_of_face_flip hP hd hf a.2
    rw [chordHeight_swap] at hle
    rcases (hP _).eq_of_chordHeight_eq_zero hd (mem_faceParts.2 (face_startCorner h hq))
      (mem_faceParts.2 (face_endCorner h hq)) ha.1 (le_antisymm (by linarith) ha.2.2) with e | e
    · exact ha.2.1 e
    · exact hne e

/-- The polygon of the face on the left of the erased dart. -/
theorem splitPos_isPolygon_left :
    IsPolygon (faceParts M q (M.face d)) (nextPart (nextDart M)) (splitPos h hq pos') ∧
    facePolygon M (splitPos h hq pos') (M.face d) =
      facePolygon M' pos' (h.faceMap (M.face d)) ∩
        {z | 0 ≤ chordHeight pos' (startCorner h hq) (endCorner h hq) z} ∧
    openFacePolygon M (splitPos h hq pos') (M.face d) =
      openFacePolygon M' pos' (h.faceMap (M.face d)) ∩
        {z | 0 < chordHeight pos' (startCorner h hq) (endCorner h hq) z} := by
  classical
  have has : startCorner h hq ∈ faceParts M' q (h.faceMap (M.face d)) :=
    mem_faceParts.2 (face_startCorner h hq)
  have hbs : endCorner h hq ∈ faceParts M' q (h.faceMap (M.face d)) :=
    mem_faceParts.2 (face_endCorner h hq)
  have hP0 := hP (h.faceMap (M.face d))
  let parent : D × Fin q → Option (D' × Fin q) := fun a =>
    if hy : a.1 ∈ range ι then some (hy.choose, a.2) else none
  have hpι : ∀ x r, parent (ι x, r) = some (x, r) := fun x r => by
    simp only [parent]
    rw [dif_pos ⟨x, rfl⟩]
    simp only [h.injective (Exists.choose_spec (⟨x, rfl⟩ : ι x ∈ range ι))]
  have hpd : ∀ r, parent (d, r) = none := fun r => dif_neg fun ⟨x, hx⟩ => h.ne_left x hx
  let lo : D × Fin q → ℝ := fun a => if a.1 = d then (a.2.1 : ℝ) / q else 0
  let hi : D × Fin q → ℝ := fun a => if a.1 = d then ((a.2.1 : ℝ) + 1) / q else 1
  have hcases : ∀ a ∈ faceParts M q (M.face d),
      a.1 = d ∨ ∃ x, ι x = a.1 ∧ M.face (ι x) = M.face d := by
    intro a ha
    by_cases h1 : a.1 = d
    · exact .inl h1
    · obtain ⟨x, hx⟩ := h.exists_eq h1 fun e => h.face_ne (by rw [← mem_faceParts.1 ha, e])
      exact .inr ⟨x, hx, hx.symm ▸ mem_faceParts.1 ha⟩
  have hcut : IsCutting (cutSet (faceParts M' q (h.faceMap (M.face d))) pos' (startCorner h hq)
      (endCorner h hq)) (cutNext (nextPart (nextDart M')) (startCorner h hq) (endCorner h hq))
      (cutPos pos' (startCorner h hq)) (faceParts M q (M.face d)) (nextPart (nextDart M))
      (splitPos h hq pos') parent lo hi := by
    have hfac : ∀ {a : D × Fin q}, 0 ≤ lo a ∧ lo a < hi a ∧ hi a ≤ 1 := by
      intro a
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hr : (a.2.1 : ℝ) + 1 ≤ q := by exact_mod_cast a.2.2
      simp only [lo, hi]
      split_ifs
      · exact ⟨by positivity, by gcongr; linarith, (div_le_one hq').2 hr⟩
      · exact ⟨le_rfl, one_pos, le_rfl⟩
    refine ⟨Set.toFinite _, mapsTo_nextPart M q _, (injective_nextPart M q).injOn, fun a ha => ?_,
      ?_, fun a _ => hfac.1, fun a _ => hfac.2.1, fun a _ => hfac.2.2, ?_, fun a ha => ?_,
      fun a ha => ?_⟩
    · rcases a with ⟨y, r⟩
      rcases hcases (y, r) ha with e | ⟨x, e, hx⟩ <;> dsimp only at e <;> subst e
      · rw [hpd]; exact .inl rfl
      · rw [hpι]
        exact .inr ⟨_, mem_leftCorners_of_face hP hd hx r, rfl⟩
    · rintro _ (rfl | ⟨⟨x, r⟩, hx, rfl⟩)
      · exact ⟨(d, ⟨0, hq⟩), mem_faceParts.2 rfl, hpd _⟩
      · exact ⟨(ι x, r), mem_faceParts.2 (face_of_mem_leftCorners hP hd hx), hpι x r⟩
    · rintro ⟨y, r⟩ ha ⟨y', r'⟩ ha' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rcases hcases _ ha with h1 | ⟨x, h1, -⟩ <;> rcases hcases _ ha' with h2 | ⟨x', h2, -⟩ <;>
        dsimp only at h1 h2 <;> subst h1 h2
      · simp only [lo, if_pos rfl] at e2
        rw [div_left_inj' (by exact_mod_cast hq.ne'), Nat.cast_inj] at e2
        exact Prod.ext rfl (Fin.ext e2)
      · rw [hpd, hpι] at e1; cases e1
      · rw [hpd, hpι] at e1; cases e1
      · rw [hpι, hpι, Option.some.injEq, Prod.mk.injEq] at e1
        rw [e1.1, e1.2]
    · rcases a with ⟨y, r⟩
      rcases hcases _ ha with e | ⟨x, e, -⟩ <;> dsimp only at e <;> subst e
      · rw [hpd, splitPos_left]
        simp only [lo, if_pos rfl]
        rfl
      · rw [hpι, splitPos_ι]
        simp only [lo, if_neg (h.ne_left x), sidePoint_zero]
        rfl
    · rcases a with ⟨y, r⟩
      rcases hcases _ ha with e | ⟨x, e, -⟩ <;> dsimp only at e <;> subst e
      · rw [hpd, splitPos_nextPart_left]
        simp only [hi, if_pos rfl]
        rfl
      · rw [hpι, splitPos_nextPart]
        simp only [hi, if_neg (h.ne_left x), sidePoint_one, cutNext]
        split_ifs with e1
        · rw [e1]; rfl
        · rfl
  refine ⟨hcut.isPolygon (hP0.isPolygon_cut hd has hbs), ?_, ?_⟩
  · rw [facePolygon, hcut.polygon_eq, (hP0.polygon_cut hd has hbs).1]
  · rw [openFacePolygon, hcut.openPolygon_eq, (hP0.polygon_cut hd has hbs).2]

omit hd in
/-- The polygons of the other faces. -/
theorem splitPos_isPolygon_of_ne {f : F} (hf : f ≠ M.face d) (hf' : f ≠ M.face (M.flip d)) :
    IsPolygon (faceParts M q f) (nextPart (nextDart M)) (splitPos h hq pos') ∧
    facePolygon M (splitPos h hq pos') f = facePolygon M' pos' (h.faceMap f) ∧
    openFacePolygon M (splitPos h hq pos') f = openFacePolygon M' pos' (h.faceMap f) := by
  classical
  have hx : ∀ a ∈ faceParts M q f, ∃ x, ι x = a.1 := fun a ha =>
    h.exists_eq (fun e => hf (by rw [← mem_faceParts.1 ha, e]))
      fun e => hf' (by rw [← mem_faceParts.1 ha, e])
  let e : D × Fin q → D' × Fin q := fun a =>
    if hy : a.1 ∈ range ι then (hy.choose, a.2) else ((endCorner h hq).1, a.2)
  have he : ∀ x r, e (ι x, r) = (x, r) := fun x r => by
    simp only [e]
    rw [dif_pos ⟨x, rfl⟩]
    simp only [h.injective (Exists.choose_spec (⟨x, rfl⟩ : ι x ∈ range ι))]
  have hbij : BijOn e (faceParts M q f) (faceParts M' q (h.faceMap f)) := by
    refine ⟨fun a ha => ?_, fun a ha b hb eab => ?_, fun a ha => ?_⟩
    · obtain ⟨x, hx⟩ := hx a ha
      rcases a with ⟨y, r⟩; dsimp only at hx; subst hx
      rw [he]
      exact mem_faceParts.2 ((ι_eq_iff_face h hf hf' x).2 (mem_faceParts.1 ha))
    · obtain ⟨x, hxa⟩ := hx a ha
      obtain ⟨x', hxb⟩ := hx b hb
      rcases a with ⟨y, r⟩; dsimp only at hxa; subst hxa
      rcases b with ⟨y', r'⟩; dsimp only at hxb; subst hxb
      rw [he, he, Prod.mk.injEq] at eab
      rw [eab.1, eab.2]
    · exact ⟨(ι a.1, a.2),
        mem_faceParts.2 ((ι_eq_iff_face h hf hf' a.1).1 (mem_faceParts.1 ha)), he _ _⟩
  have hcut := isCutting_of_bijOn (next := nextPart (nextDart M')) (pos := pos')
    (next' := nextPart (nextDart M)) (pos' := splitPos h hq pos') hbij (Set.toFinite _)
    (mapsTo_nextPart M q f) (injective_nextPart M q).injOn
    (fun a ha => ?_) fun a ha => ?_
  · exact ⟨hcut.isPolygon (hP _), hcut.polygon_eq, hcut.openPolygon_eq⟩
  · obtain ⟨x, hx⟩ := hx a ha
    rcases a with ⟨y, r⟩; dsimp only at hx; subst hx
    rw [he]
    simp only [nextPart]
    split_ifs
    · exact he _ _
    · have hface : M.face (nextDart M (ι x)) = f :=
        (face_nextDart M _).trans (mem_faceParts.1 ha)
      have e1 := nextDart_eraseEdge h x
      rw [if_neg fun e2 : nextDart M (ι x) = d => hf (by rw [← hface, e2]),
        if_neg fun e2 : nextDart M (ι x) = M.flip d => hf' (by rw [← hface, e2])] at e1
      rw [← e1, he]
  · obtain ⟨x, hx⟩ := hx a ha
    rcases a with ⟨y, r⟩; dsimp only at hx; subst hx
    rw [he, splitPos_ι]

/-- The polygon of the face on the right of the erased dart. -/
theorem splitPos_isPolygon_right :
    IsPolygon (faceParts M q (M.face (M.flip d))) (nextPart (nextDart M)) (splitPos h hq pos') ∧
    facePolygon M (splitPos h hq pos') (M.face (M.flip d)) =
      facePolygon M' pos' (h.faceMap (M.face d)) ∩
        {z | chordHeight pos' (startCorner h hq) (endCorner h hq) z ≤ 0} ∧
    openFacePolygon M (splitPos h hq pos') (M.face (M.flip d)) =
      openFacePolygon M' pos' (h.faceMap (M.face d)) ∩
        {z | chordHeight pos' (startCorner h hq) (endCorner h hq) z < 0} := by
  classical
  have e : startCorner h.symm hq = endCorner h hq := by
    refine Prod.ext (h.injective ?_) rfl
    rw [ι_startCorner h.symm hq, ι_endCorner h hq, M.flip_flip]
  have e' : endCorner h.symm hq = startCorner h hq := rfl
  have ef : h.symm.faceMap (M.face (M.flip d)) = h.faceMap (M.face d) := by
    rw [← face_endCorner h.symm hq, e', face_startCorner]
  have hpos : splitPos h.symm hq pos' = splitPos h hq pos' := by
    funext ⟨y, r⟩
    by_cases hy : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hy
      rw [splitPos_ι, splitPos_ι]
    by_cases hyd : y = d
    · subst hyd
      have h5 := splitPos_right (h := h.symm) (hq := hq) (pos' := pos') r
      rw [M.flip_flip] at h5
      rw [h5, splitPos_left, e, e']
    · rw [(h.mem_of_notMem_range hy).resolve_left hyd, splitPos_left (h := h.symm), splitPos_right,
        e, e']
  obtain ⟨h1, h2, h3⟩ := splitPos_isPolygon_left (h := h.symm) (hq := hq) hP
    (by rw [e, e', ef]; exact hd.symm)
  rw [hpos] at h1 h2 h3
  rw [e, e', ef] at h2 h3
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩ <;>
    · ext z; simp [chordHeight_swap (a := startCorner h hq) (b := endCorner h hq)]

/-- All faces before the erasure have polygons. -/
theorem splitPos_isPolygon (f : F) :
    IsPolygon (faceParts M q f) (nextPart (nextDart M)) (splitPos h hq pos') := by
  by_cases hf : f = M.face d
  · subst hf; exact (splitPos_isPolygon_left hP hd).1
  by_cases hf' : f = M.face (M.flip d)
  · subst hf'; exact (splitPos_isPolygon_right hP hd).1
  exact (splitPos_isPolygon_of_ne hP hf hf').1

end Polygons

end BordismPresentation.StringNets
