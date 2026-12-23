/-
Tangles can be put side by side.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorExists
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.SeamMap
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorPresents

/-!
# Juxtapositions of tangles exist

The summands translate the discs around the feet, margins included, so the two manifolds summed
along the side, with the seam moved on the boundary to that of the summands, carry the tubes of
the two tangles as a juxtaposed tangle.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.exists_isJuxtaposition`.
* `FiniteTypeFoundations.BottomTopTangle.exists_presents_tensor`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k : ℕ}

/-- The left summand translates a point at most two foot widths from an end. -/
theorem leftCoord_pairPoint_add (i : Fin g) (r : Bool) {u : ℝ} (hu : |u| ≤ 2) :
    leftCoord g h (pairPoint g i r + 1 / (6 * ((g : ℝ) + 1)) * u) =
      pairPoint (g + h) (i.castAdd h) r + 1 / (6 * (((g + h : ℕ) : ℝ) + 1)) * u := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hg : ((g : ℝ) + 1) ≠ 0 := by positivity
  have hgh : ((g : ℝ) + h + 1) ≠ 0 := by positivity
  have e : ((g : ℝ) + 1) / 2 * (pairPoint g i r + 1 / (6 * ((g : ℝ) + 1)) * u + 1) =
      (i : ℕ) + 1 + (if r then 1 / 4 else -(1 / 4)) + u / 12 := by
    simp only [pairPoint]; field_simp; ring
  rw [leftCoord, e, leftStretch_of_le (by cases r <;> simp <;> linarith [(abs_le.1 hu).2])]
  simp only [pairPoint, Fin.val_castAdd]
  push_cast
  field_simp
  ring

/-- The right summand translates a point at most two foot widths from an end. -/
theorem rightCoord_pairPoint_add (i : Fin h) (r : Bool) {u : ℝ} (hu : |u| ≤ 2) :
    rightCoord g h (pairPoint h i r + 1 / (6 * ((h : ℝ) + 1)) * u) =
      pairPoint (g + h) (i.natAdd g) r + 1 / (6 * (((g + h : ℕ) : ℝ) + 1)) * u := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hh : ((h : ℝ) + 1) ≠ 0 := by positivity
  have hgh : ((g : ℝ) + h + 1) ≠ 0 := by positivity
  have e : ((h : ℝ) + 1) / 2 * (pairPoint h i r + 1 / (6 * ((h : ℝ) + 1)) * u + 1) =
      (i : ℕ) + 1 + (if r then 1 / 4 else -(1 / 4)) + u / 12 := by
    simp only [pairPoint]; field_simp; ring
  rw [rightCoord, e, rightStretch_of_ge g (by cases r <;> simp <;> linarith [(abs_le.1 hu).1])]
  simp only [pairPoint, Fin.val_natAdd]
  push_cast
  field_simp
  ring

/-- An end of a component stays in its face. -/
theorem abs_endPoint_coord_le {n : ℕ} (i : Fin n) (r : Bool) {u : ℝ} (hu : |u| ≤ 2) :
    pairPoint n i r + 1 / (6 * ((n : ℝ) + 1)) * u ∈ Icc (-1 : ℝ) 1 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : pairPoint n i r + 1 / (6 * ((n : ℝ) + 1)) * u =
      2 * ((i : ℕ) + 1 + (if r then 1 / 4 else -(1 / 4)) + u / 12) / ((n : ℝ) + 1) - 1 := by
    simp only [pairPoint]; field_simp; ring
  rw [e, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hn, div_le_iff₀ hn]
  cases r <;> simp <;> constructor <;> linarith [(abs_le.1 hu).1, (abs_le.1 hu).2]

namespace BottomTopTangle

/-- The signed offset of a disc coordinate at an end is at most its modulus. -/
theorem abs_offset_le {w : ℂ} (hw : ‖w‖ ≤ 2) (r : Bool) : |if r then w.im else -w.im| ≤ 2 := by
  cases r <;> simpa using (Complex.abs_im_le_norm w).trans hw

/-- An end of a component is no point of the side. -/
theorem tube_ne_side (T : BottomTopTangle g f) (a : ArcIndex g f) (p : TubeDomain)
    (q : sideFaces) : T.tube a p ≠ T.side q := by
  intro e
  have hb : T.tube a p ∈ TopManifold.boundary 3 T.carrier := by
    show _ ∈ TopManifold.manifoldBoundary 3 T.carrier
    rw [← T.range_param]
    exact ⟨_, e.symm⟩
  obtain ⟨t, w⟩ := p
  obtain ⟨atEnd, he⟩ : ∃ atEnd, T.tube a (t, w) = T.param (endPoint a atEnd w) := by
    rcases (T.tube_mem_boundary_iff a (t, w)).1 hb with h0 | h0
    · exact ⟨false, by rw [show t = 0 from h0]; exact T.tube_zero a w⟩
    · exact ⟨true, by rw [show t = 1 from h0]; exact T.tube_one a w⟩
  have hw : ‖(w : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 w.2
  have hq : modelSide 0 0 q = endPoint a atEnd w :=
    T.isEmbedding_param.injective (e.symm.trans he)
  have key : ∀ {n : ℕ} (j : Fin n) (top l : Bool), modelSide 0 0 q = footFacePoint top j l w →
      False := by
    intro n j top l h
    have h' : (q : Space) = _ := (congrArg Subtype.val h).trans (coe_footFacePoint top j l hw)
    have hi := abs_le.1 ((Complex.abs_im_le_norm (w : ℂ)).trans hw)
    have hr := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans hw)
    have h1 : |(q : Space) 1| < 1 := by
      rw [h']; show |-((w : ℂ).re / 12)| < 1
      rw [abs_lt]; constructor <;> linarith
    have h0 : |(q : Space) 0| < 1 := by
      refine abs_zero_lt_one (i := j) ?_
      rw [h', handleCoord_handlePoint, sub_self, add_zero]
      cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [abs_lt] <;> constructor <;> linarith
    exact (max_lt h0 h1).ne q.2.1
  rcases a with j | j
  · exact key j true (!atEnd) (hq.trans (endPoint_inl j atEnd w))
  · exact key j false atEnd (hq.trans (endPoint_inr j atEnd w))

/-- **Any two tangles can be put side by side.** -/
theorem exists_isJuxtaposition (T : BottomTopTangle g f) (T' : BottomTopTangle h k) :
    ∃ (R : BottomTopTangle (g + h) (f + k)) (ι : C(T.carrier, R.carrier))
      (κ : C(T'.carrier, R.carrier)), IsJuxtaposition T T' R ι κ := by
  obtain ⟨P, i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ :=
    Cobordism.exists_isTensor T.toCobordism T'.toCobordism
  obtain ⟨e, he12, heL, heR⟩ := exists_cubeSeamMap g f h k
  -- the manifold with the seam moved
  let m : C(modelSurface 0 0, P.carrier) := P.param.comp ⟨e, e.continuous⟩
  have hme : IsEmbedding m := P.isEmbedding_param.comp e.isEmbedding
  have hmr : range m = TopManifold.manifoldBoundary 3 P.carrier := by
    rw [← P.range_param]
    exact e.surjective.range_comp P.param
  have := P.compactSpace
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation P.isTopologicalManifold hme hmr
    ⟨P.orientation⟩
  -- the parametrisation in coordinates
  have hface : ∀ (top : Bool) {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      (facePoint top a b : Space) 0 = a ∧ (facePoint top a b : Space) 1 = b := fun top a b ha hb =>
    by rw [coe_facePoint top ha hb]; exact ⟨rfl, rfl⟩
  have hsq : ∀ (L : C(standardSurface 0, standardSurface (0 + 0))) (ℓ : ℝ → ℝ),
      (∀ q, (L q : Space) = !₂[ℓ ((q : Space) 0), (q : Space) 1, (q : Space) 2]) →
      ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 → ℓ x ∈ Icc (-1 : ℝ) 1 →
      L (squarePoint x y) = squarePoint (ℓ x) y := fun L ℓ hL x y hx hy hℓ => by
    refine Subtype.ext ((hL _).trans ?_)
    rw [coe_squarePoint hx hy, coe_squarePoint hℓ hy]
    rfl
  have htL : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      m (facePoint true (leftCoord g h x) y) = i (T.param (facePoint true x y)) := fun x y hx hy => by
    have hx' := abs_le.1 (abs_leftCoord_le (g := g) (h := h) (abs_le.2 hx))
    have hx'' := abs_le.1 (abs_leftCoord_le (g := 0) (h := 0) (abs_le.2 hx))
    have he : e (facePoint true (leftCoord g h x) y) = facePoint true (leftCoord 0 0 x) y := by
      refine Subtype.ext (space_ext ?_ ?_ ?_)
      · refine (heL _ x hx ?_).trans (hface true hx'' hy).1.symm
        rw [(hface true hx' hy).1, facePoint_apply_two]
        simp [faceHeight, sideLeftCoord]
      · rw [(he12 _).1, (hface true hx' hy).2, (hface true hx'' hy).2]
      · rw [(he12 _).2, facePoint_apply_two, facePoint_apply_two]
    show P.param (e _) = _
    rw [he]
    show P.top (squarePoint (leftCoord 0 0 x) y) = _
    rw [← hsq (sumLeft 0 0) _ (fun _ => rfl) x y hx hy hx'', t1]
    rfl
  have htR : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      m (facePoint true (rightCoord g h x) y) = j (T'.param (facePoint true x y)) :=
    fun x y hx hy => by
    have hx' := abs_le.1 (abs_rightCoord_le (g := g) (h := h) (abs_le.2 hx))
    have hx'' := abs_le.1 (abs_rightCoord_le (g := 0) (h := 0) (abs_le.2 hx))
    have he : e (facePoint true (rightCoord g h x) y) = facePoint true (rightCoord 0 0 x) y := by
      refine Subtype.ext (space_ext ?_ ?_ ?_)
      · refine (heR _ x hx ?_).trans (hface true hx'' hy).1.symm
        rw [(hface true hx' hy).1, facePoint_apply_two]
        simp [faceHeight, sideRightCoord]
      · rw [(he12 _).1, (hface true hx' hy).2, (hface true hx'' hy).2]
      · rw [(he12 _).2, facePoint_apply_two, facePoint_apply_two]
    show P.param (e _) = _
    rw [he]
    show P.top (squarePoint (rightCoord 0 0 x) y) = _
    rw [← hsq (sumRight 0 0) _ (fun _ => rfl) x y hx hy hx'', t2]
    rfl
  have hbL : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      m (facePoint false (leftCoord f k x) y) = i (T.param (facePoint false x y)) :=
    fun x y hx hy => by
    have hx' := abs_le.1 (abs_leftCoord_le (g := f) (h := k) (abs_le.2 hx))
    have hx'' := abs_le.1 (abs_leftCoord_le (g := 0) (h := 0) (abs_le.2 hx))
    have he : e (facePoint false (leftCoord f k x) y) = facePoint false (leftCoord 0 0 x) y := by
      refine Subtype.ext (space_ext ?_ ?_ ?_)
      · refine (heL _ x hx ?_).trans (hface false hx'' hy).1.symm
        rw [(hface false hx' hy).1, facePoint_apply_two]
        simp [faceHeight, sideLeftCoord]
      · rw [(he12 _).1, (hface false hx' hy).2, (hface false hx'' hy).2]
      · rw [(he12 _).2, facePoint_apply_two, facePoint_apply_two]
    show P.param (e _) = _
    rw [he]
    show P.bottom (squarePoint (leftCoord 0 0 x) y) = _
    rw [← hsq (sumLeft 0 0) _ (fun _ => rfl) x y hx hy hx'', b1]
    rfl
  have hbR : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      m (facePoint false (rightCoord f k x) y) = j (T'.param (facePoint false x y)) :=
    fun x y hx hy => by
    have hx' := abs_le.1 (abs_rightCoord_le (g := f) (h := k) (abs_le.2 hx))
    have hx'' := abs_le.1 (abs_rightCoord_le (g := 0) (h := 0) (abs_le.2 hx))
    have he : e (facePoint false (rightCoord f k x) y) = facePoint false (rightCoord 0 0 x) y := by
      refine Subtype.ext (space_ext ?_ ?_ ?_)
      · refine (heR _ x hx ?_).trans (hface false hx'' hy).1.symm
        rw [(hface false hx' hy).1, facePoint_apply_two]
        simp [faceHeight, sideRightCoord]
      · rw [(he12 _).1, (hface false hx' hy).2, (hface false hx'' hy).2]
      · rw [(he12 _).2, facePoint_apply_two, facePoint_apply_two]
    show P.param (e _) = _
    rw [he]
    show P.bottom (squarePoint (rightCoord 0 0 x) y) = _
    rw [← hsq (sumRight 0 0) _ (fun _ => rfl) x y hx hy hx'', b2]
    rfl
  have hsL : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      m (modelSide 0 0 p) = i (T.side q) := fun p q h0 h1 h2 => by
    have hz := abs_le.2 (abs_le.1 q.2.2)
    let p' : sideFaces := ⟨!₂[(e (modelSide 0 0 p) : Space) 0, (p : Space) 1, (p : Space) 2], by
      have hx : (e (modelSide 0 0 p) : Space) 0 = leftCoord 0 0 ((q : Space) 0) :=
        heL _ _ (abs_le.1 ((le_max_left _ _).trans q.2.1.le)) (by rw [← h2] at h0; exact h0)
      refine ⟨le_antisymm (max_le (mem_modelSurface_zero.1 (e (modelSide 0 0 p)).2).1.1
        ((le_max_right _ _).trans p.2.1.le)) ?_, p.2.2⟩
      rcases max_choice |(q : Space) 0| |(q : Space) 1| with c | c <;> rw [q.2.1] at c
      · rcases (abs_eq zero_le_one).1 c.symm with c | c
        · by_contra hlt
          have hp1 : |(p : Space) 1| < 1 := lt_of_le_of_lt (le_max_right _ _) (not_le.1 hlt)
          have hl := strictMono_sideLeftCoord (g := g) (f := f) (h := h) (k := k) hz
            (by norm_num : (-1 : ℝ) < 1)
          have hr := strictMono_sideRightCoord (g := g) (f := f) (h := h) (k := k) hz
            (by norm_num : (-1 : ℝ) < 1)
          simp only [sideLeftCoord_neg_one, sideRightCoord_one, ← sideLeftCoord_one_eq] at hl hr
          rw [c] at h0
          exact (max_lt (by rw [h0]; exact abs_lt.2 ⟨hl, hr⟩) hp1).ne p.2.1
        · show 1 ≤ max |(e (modelSide 0 0 p) : Space) 0| |(p : Space) 1|
          rw [hx, c, leftCoord_neg_one]
          simp
      · exact le_max_of_le_right (by show 1 ≤ |(p : Space) 1|; rw [h1, ← c])⟩
    show P.param (e (modelSide 0 0 p)) = _
    rw [show e (modelSide 0 0 p) = modelSide 0 0 p' from
      Subtype.ext (space_ext rfl (he12 _).1 (he12 _).2)]
    refine s1 p' q ?_ h1 h2
    rw [sideLeftCoord]
    show (e (modelSide 0 0 p) : Space) 0 = _
    rw [heL _ _ (abs_le.1 ((le_max_left _ _).trans q.2.1.le)) (by rw [← h2] at h0; exact h0)]
    ring
  have hsR : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      m (modelSide 0 0 p) = j (T'.side q) := fun p q h0 h1 h2 => by
    have hz := abs_le.2 (abs_le.1 q.2.2)
    let p' : sideFaces := ⟨!₂[(e (modelSide 0 0 p) : Space) 0, (p : Space) 1, (p : Space) 2], by
      have hx : (e (modelSide 0 0 p) : Space) 0 = rightCoord 0 0 ((q : Space) 0) :=
        heR _ _ (abs_le.1 ((le_max_left _ _).trans q.2.1.le)) (by rw [← h2] at h0; exact h0)
      refine ⟨le_antisymm (max_le (mem_modelSurface_zero.1 (e (modelSide 0 0 p)).2).1.1
        ((le_max_right _ _).trans p.2.1.le)) ?_, p.2.2⟩
      rcases max_choice |(q : Space) 0| |(q : Space) 1| with c | c <;> rw [q.2.1] at c
      · rcases (abs_eq zero_le_one).1 c.symm with c | c
        · show 1 ≤ max |(e (modelSide 0 0 p) : Space) 0| |(p : Space) 1|
          rw [hx, c, rightCoord_one]
          simp
        · by_contra hlt
          have hp1 : |(p : Space) 1| < 1 := lt_of_le_of_lt (le_max_right _ _) (not_le.1 hlt)
          have hl := strictMono_sideLeftCoord (g := g) (f := f) (h := h) (k := k) hz
            (by norm_num : (-1 : ℝ) < 1)
          have hr := strictMono_sideRightCoord (g := g) (f := f) (h := h) (k := k) hz
            (by norm_num : (-1 : ℝ) < 1)
          simp only [sideLeftCoord_neg_one, sideRightCoord_one, ← sideLeftCoord_one_eq] at hl hr
          rw [c, ← sideLeftCoord_one_eq] at h0
          exact (max_lt (by rw [h0]; exact abs_lt.2 ⟨hl, hr⟩) hp1).ne p.2.1
      · exact le_max_of_le_right (by show 1 ≤ |(p : Space) 1|; rw [h1, ← c])⟩
    show P.param (e (modelSide 0 0 p)) = _
    rw [show e (modelSide 0 0 p) = modelSide 0 0 p' from
      Subtype.ext (space_ext rfl (he12 _).1 (he12 _).2)]
    refine s2 p' q ?_ h1 h2
    rw [sideRightCoord]
    show (e (modelSide 0 0 p) : Space) 0 = _
    rw [heR _ _ (abs_le.1 ((le_max_left _ _).trans q.2.1.le)) (by rw [← h2] at h0; exact h0)]
    ring
  -- the tubes
  let tube : ArcIndex (g + h) (f + k) → C(TubeDomain, P.carrier) :=
    Sum.elim (Fin.append (fun a => i.comp (T.tube (.inl a))) fun a => j.comp (T'.tube (.inl a)))
      (Fin.append (fun a => i.comp (T.tube (.inr a))) fun a => j.comp (T'.tube (.inr a)))
  have htubeL : ∀ a : ArcIndex g f,
      tube (a.map (Fin.castAdd h) (Fin.castAdd k)) = i.comp (T.tube a) := fun a => by
    cases a <;> simp [tube]
  have htubeR : ∀ a : ArcIndex h k,
      tube (a.map (Fin.natAdd g) (Fin.natAdd f)) = j.comp (T'.tube a) := fun a => by
    cases a <;> simp [tube]
  have hendL : ∀ (a : ArcIndex g f) (atEnd : Bool) (w : Metric.closedBall (0 : ℂ) 2),
      m (endPoint (a.map (Fin.castAdd h) (Fin.castAdd k)) atEnd w) =
        i (T.param (endPoint a atEnd w)) := fun a atEnd w => by
    have hw : ‖(w : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 w.2
    have hr := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans hw)
    have hy : -((w : ℂ).re / 12) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases a with a | a
    · have hu := abs_offset_le hw atEnd
      show m (facePoint true _ _) = i (T.param (facePoint true _ _))
      exact (congrArg (fun x => m (facePoint true x _)) (leftCoord_pairPoint_add a atEnd hu).symm).trans
        (htL _ _ (abs_endPoint_coord_le a atEnd hu) hy)
    · have hu := abs_offset_le hw (!atEnd)
      show m (facePoint false _ _) = i (T.param (facePoint false _ _))
      exact (congrArg (fun x => m (facePoint false x _)) (leftCoord_pairPoint_add a (!atEnd) hu).symm).trans
        (hbL _ _ (abs_endPoint_coord_le a (!atEnd) hu) hy)
  have hendR : ∀ (a : ArcIndex h k) (atEnd : Bool) (w : Metric.closedBall (0 : ℂ) 2),
      m (endPoint (a.map (Fin.natAdd g) (Fin.natAdd f)) atEnd w) =
        j (T'.param (endPoint a atEnd w)) := fun a atEnd w => by
    have hw : ‖(w : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 w.2
    have hr := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans hw)
    have hy : -((w : ℂ).re / 12) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases a with a | a
    · have hu := abs_offset_le hw atEnd
      show m (facePoint true _ _) = j (T'.param (facePoint true _ _))
      exact (congrArg (fun x => m (facePoint true x _)) (rightCoord_pairPoint_add a atEnd hu).symm).trans
        (htR _ _ (abs_endPoint_coord_le a atEnd hu) hy)
    · have hu := abs_offset_le hw (!atEnd)
      show m (facePoint false _ _) = j (T'.param (facePoint false _ _))
      exact (congrArg (fun x => m (facePoint false x _)) (rightCoord_pairPoint_add a (!atEnd) hu).symm).trans
        (hbR _ _ (abs_endPoint_coord_le a (!atEnd) hu) hy)
  -- the boundary comes from the boundaries
  have hbdy : ∀ p, (∃ q, P.param p = i (T.param q)) ∨ ∃ q, P.param p = j (T'.param q) := fun p => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rcases (range_sumLeft_union_range_sumRight 0 0).symm.subset (mem_univ x) with
        ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [Or.inl ⟨_, t1 y⟩, Or.inr ⟨_, t2 y⟩]
    · rcases exists_sideLeftCoord_or_sideRightCoord 0 0 0 0 x with
        ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
      exacts [Or.inl ⟨_, s1 x q h0 h1 h2⟩, Or.inr ⟨_, s2 x q h0 h1 h2⟩]
    · rcases (range_sumLeft_union_range_sumRight 0 0).symm.subset (mem_univ x) with
        ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [Or.inl ⟨_, b1 y⟩, Or.inr ⟨_, b2 y⟩]
  have hne : ∀ (a : ArcIndex g f) p (b : ArcIndex h k) p', i (T.tube a p) ≠ j (T'.tube b p') :=
    fun a p b p' e => by
    obtain ⟨y, z, ha, -⟩ := (hm _ _).1 e
    exact T.tube_ne_side a p _ ha
  have hinj : Function.Injective fun p : ArcIndex (g + h) (f + k) × TubeDomain => tube p.1 p.2 := by
    rintro ⟨a, p⟩ ⟨b, p'⟩ e
    replace e : tube a p = tube b p' := e
    rcases arcIndex_cases a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases arcIndex_cases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [htubeL, htubeR, ContinuousMap.comp_apply] at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (T.isEmbedding_tube.injective (a₁ := (a, p)) (a₂ := (b, p')) (hi.injective e))
      rfl
    · exact absurd e (hne a p b p')
    · exact absurd e.symm (hne b p' a p)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (T'.isEmbedding_tube.injective (a₁ := (a, p)) (a₂ := (b, p')) (hj.injective e))
      rfl
  have := P.isTopologicalManifold.t2Space
  refine ⟨⟨⟨P.carrier, P.isTopologicalManifold, P.compactSpace, P.connectedSpace, o, m, hme, hmr,
      ho⟩, tube,
    ((continuous_prod_of_discrete_left.2 fun a => (tube a).continuous).isClosedEmbedding
      hinj).isEmbedding, fun a w => ?_, fun a w => ?_, fun a t w h0 h1 => ?_⟩, i, j,
    hi.injective, hj.injective, hc, hm, htL, htR, hbL, hbR, hsL, hsR, fun a p => ?_,
    fun a p => ?_⟩
  · rcases arcIndex_cases a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [htubeL, ContinuousMap.comp_apply, T.tube_zero, hendL]
    · rw [htubeR, ContinuousMap.comp_apply, T'.tube_zero, hendR]
  · rcases arcIndex_cases a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [htubeL, ContinuousMap.comp_apply, T.tube_one, hendL]
    · rw [htubeR, ContinuousMap.comp_apply, T'.tube_one, hendR]
  · intro hb
    rw [← P.range_param] at hb
    obtain ⟨p, hp⟩ := hb
    rcases arcIndex_cases a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [htubeL, ContinuousMap.comp_apply] at hp
      rcases hbdy p with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine T.tube_notMem a t w h0 h1 ?_
        rw [← hi.injective (hq.symm.trans hp), ← T.range_param]
        exact mem_range_self _
      · obtain ⟨y, z, ha, -⟩ := (hm _ _).1 (hp.symm.trans hq)
        exact T.tube_ne_side a _ _ ha
    · rw [htubeR, ContinuousMap.comp_apply] at hp
      rcases hbdy p with ⟨q, hq⟩ | ⟨q, hq⟩
      · obtain ⟨y, z, -, hb⟩ := (hm _ _).1 (hq.symm.trans hp)
        exact T'.tube_ne_side a _ _ hb
      · refine T'.tube_notMem a t w h0 h1 ?_
        rw [← hj.injective (hq.symm.trans hp), ← T'.range_param]
        exact mem_range_self _
  · exact DFunLike.congr_fun (htubeL a) p
  · exact DFunLike.congr_fun (htubeR a) p

/-- **A sum of presented cobordisms is presented by the juxtaposed tangles.** -/
theorem exists_presents_tensor {T : BottomTopTangle g f} {T' : BottomTopTangle h k}
    {M : Cobordism g f} {N : Cobordism h k} {P : Cobordism (g + h) (f + k)} (hT : T.Presents M)
    (hT' : T'.Presents N) (hP : Cobordism.IsTensor M N P) :
    ∃ (R : BottomTopTangle (g + h) (f + k)) (ι : C(T.carrier, R.carrier))
      (κ : C(T'.carrier, R.carrier)), IsJuxtaposition T T' R ι κ ∧ R.Presents P := by
  obtain ⟨R, ι, κ, H⟩ := exists_isJuxtaposition T T'
  exact ⟨R, ι, κ, H, H.presents hT hT' hP⟩

end BottomTopTangle

end FiniteTypeFoundations

end
