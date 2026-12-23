import Canon.Knot.TrivalentGraph.Witnesses.Planar
import Canon.Topology.Knot.KnottedTrivalentGraph.Widening.ExampleSquareRings

/-!
# The handcuff graph on the square cylinder

The split pair of rings `KTGSquareRings.splitPair` (two square rings round the square cylinder,
over `x ∈ [1/8, 3/8]` and `x ∈ [5/8, 7/8]`) gets a vertex disc on each ring and a straight bridge
between the two discs: a graph with two vertices, two loops and one bridge, in the library's
earlier form `RibbonTrivalentGraph ((ℝ × ℝ) × ℝ)`.  It arises from the split pair by a replacement
inside the box.
-/

open Set Metric RibbonTrivalentGraph

namespace KTGSquareRings

/-- The half edges of the handcuff graph: the loop `0` has both ends at the vertex `0`, the loop
`1` has both ends at the vertex `1`, and the bridge `2` goes from the vertex `0` to the
vertex `1`. -/
def handcuffEnds (p : Fin 3 × Bool) : Fin 2 :=
  if p.1 = 2 then (if p.2 then 1 else 0) else if p.1 = 0 then 0 else 1

/-- The vertex disc over the strand of centre `x₀`, thickened: the square of half side `1 / 8`
round `(x₀, 1 / 2)` in the top face of the square cylinder, at the scale `1 + u / 8`. -/
noncomputable def handcuffDiscThick (x₀ : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  SquareCylinder.cyl (x₀ + q.1.1 / 8) (1 / 2 + q.1.2 / 8) (1 + q.2 / 8)

/-- The loop over the strand of centre `x₀`, thickened: the rest of the square ring, from the
angle `5 / 8` once round to the angle `8 + 3 / 8`, at the scale `1 + u / 8`. -/
noncomputable def handcuffLoopThick (x₀ : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  SquareCylinder.cyl (x₀ + q.1.2 / 8) (5 / 8 + q.1.1 * (31 / 4)) (1 + q.2 / 8)

/-- The bridge, thickened: the band `[3/8, 5/8] × [7/16, 9/16]` at the height `u / 8`. -/
noncomputable def handcuffBridgeThick (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((3 / 8 + q.1.1 / 4, 1 / 2 + q.1.2 / 16), q.2 / 8)

/-- The thickened vertex discs of the handcuff graph. -/
noncomputable def handcuffD (v : Fin 2) : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
  handcuffDiscThick (strandCentre v)

/-- The thickened bands of the handcuff graph: the two loops and the bridge. -/
noncomputable def handcuffB : Fin 3 → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
  ![handcuffLoopThick (1 / 4), handcuffLoopThick (3 / 4), handcuffBridgeThick]

/-- The centres of the strands under the bands of the handcuff graph: `1 / 4` and `3 / 4` for the
two loops; the value at the bridge is not used. -/
noncomputable def handcuffCentre : Fin 3 → ℝ := ![1 / 4, 3 / 4, 1 / 2]

/-- A band of the handcuff graph other than the bridge is the loop over its strand. -/
theorem handcuffB_of_ne_two {i : Fin 3} (hi : i ≠ 2) :
    handcuffB i = handcuffLoopThick (handcuffCentre i) := by
  fin_cases i
  · rfl
  · rfl
  · exact absurd rfl hi

/-- The band `2` of the handcuff graph is the bridge. -/
theorem handcuffB_two : handcuffB 2 = handcuffBridgeThick := rfl

/-- The strands under the two loops are disjoint, and a point of a strand determines its
lateral parameter. -/
theorem handcuffCentre_inj {i i' : Fin 3} (hi : i ≠ 2) (hi' : i' ≠ 2) {s s' : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (h : handcuffCentre i + s / 8 = handcuffCentre i' + s' / 8) : i = i' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hs'
  fin_cases i <;> fin_cases i' <;> simp [handcuffCentre] at h hi hi' ⊢ <;> linarith

/-- The strands under the two loops lie in the strips. -/
theorem handcuffCentre_add_mem_strips {i : Fin 3} (hi : i ≠ 2) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : handcuffCentre i + s / 8 ∈ strips := by
  obtain ⟨h1, h2⟩ := hs
  fin_cases i
  · left; constructor <;> simp [handcuffCentre] <;> linarith
  · right; constructor <;> simp [handcuffCentre] <;> linarith
  · exact absurd rfl hi

/-- The strands under the two vertex discs lie in the strips. -/
theorem handcuff_strand_mem_strips (v : Fin 2) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    strandCentre v + s / 8 ∈ strips := by
  obtain ⟨h1, h2⟩ := hs
  rcases strandCentre_cases v with h | h <;> rw [h]
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- The closed unit ball of the plane, for the sup norm, is the square `[-1, 1] × [-1, 1]`. -/
theorem handcuff_mem_closedBall_iff (p : ℝ × ℝ) :
    p ∈ closedBall (0 : ℝ × ℝ) 1 ↔ p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_le, abs_le]
  rfl

/-- The thickened vertex disc depends continuously on its parameters. -/
theorem continuous_handcuffDiscThick (x₀ : ℝ) : Continuous (handcuffDiscThick x₀) :=
  SquareCylinder.continuous_cyl
    (continuous_const.add ((continuous_fst.comp continuous_fst).div_const _))
    (continuous_const.add ((continuous_snd.comp continuous_fst).div_const _))
    (continuous_const.add (continuous_snd.div_const _))

/-- The thickened loop depends continuously on its parameters. -/
theorem continuous_handcuffLoopThick (x₀ : ℝ) : Continuous (handcuffLoopThick x₀) :=
  SquareCylinder.continuous_cyl
    (continuous_const.add ((continuous_snd.comp continuous_fst).div_const _))
    (continuous_const.add ((continuous_fst.comp continuous_fst).mul continuous_const))
    (continuous_const.add (continuous_snd.div_const _))

/-- The thickened bridge depends continuously on its parameters. -/
theorem continuous_handcuffBridgeThick : Continuous handcuffBridgeThick :=
  ((continuous_const.add ((continuous_fst.comp continuous_fst).div_const _)).prodMk
    (continuous_const.add ((continuous_snd.comp continuous_fst).div_const _))).prodMk
    (continuous_snd.div_const _)

/-- Every thickened band of the handcuff graph is continuous. -/
theorem continuous_handcuffB (i : Fin 3) : Continuous (handcuffB i) := by
  fin_cases i
  exacts [continuous_handcuffLoopThick _, continuous_handcuffLoopThick _,
    continuous_handcuffBridgeThick]

/-- A vertex disc lies flat in the top face: at the scale `1` its point with parameter `p`,
`p.2 ∈ [-1, 1]`, is `((x₀ + p.1 / 8, 1 / 2 + p.2 / 8), 0)`. -/
theorem handcuffDiscThick_zero (x₀ : ℝ) {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    handcuffDiscThick x₀ (p, 0) = ((x₀ + p.1 / 8, 1 / 2 + p.2 / 8), 0) := by
  simp only [handcuffDiscThick, zero_div, add_zero]
  exact SquareCylinder.cyl_top (by linarith [hp.1]) (by linarith [hp.2])

/-- A loop starts on the upper side of its vertex disc. -/
theorem handcuffLoopThick_zero (x₀ s : ℝ) :
    handcuffLoopThick x₀ ((0, s), 0) = ((x₀ + s / 8, 5 / 8), 0) := by
  simp only [handcuffLoopThick, zero_mul, add_zero, zero_div]
  exact SquareCylinder.cyl_top (by norm_num) (by norm_num)

/-- A loop ends on the lower side of its vertex disc, after one turn round the cylinder. -/
theorem handcuffLoopThick_one (x₀ s : ℝ) :
    handcuffLoopThick x₀ ((1, s), 0) = ((x₀ + s / 8, 3 / 8), 0) := by
  simp only [handcuffLoopThick, one_mul, zero_div, add_zero]
  have h : (5 / 8 + 31 / 4 : ℝ) = 3 / 8 + ((1 : ℤ) : ℝ) * 8 := by push_cast; ring
  rw [h, SquareCylinder.cyl_add_int_mul]
  exact SquareCylinder.cyl_top (by norm_num) (by norm_num)

/-- Two points of thickened vertex discs agree only over the same point of a strand, at the same
height in the disc and at the same scale. -/
theorem handcuffDiscThick_inj {x₀ x₁ : ℝ} {q q' : (ℝ × ℝ) × ℝ}
    (hq : q.1.2 ∈ Icc (-1 : ℝ) 1) (hu : q.2 ∈ Icc (-1 : ℝ) 1)
    (hq' : q'.1.2 ∈ Icc (-1 : ℝ) 1) (hu' : q'.2 ∈ Icc (-1 : ℝ) 1)
    (h : handcuffDiscThick x₀ q = handcuffDiscThick x₁ q') :
    x₀ + q.1.1 / 8 = x₁ + q'.1.1 / 8 ∧ q.1.2 = q'.1.2 ∧ q.2 = q'.2 := by
  obtain ⟨a1, a2⟩ := hq
  obtain ⟨b1, b2⟩ := hu
  obtain ⟨a3, a4⟩ := hq'
  obtain ⟨b3, b4⟩ := hu'
  obtain ⟨hx, hr, k, hk⟩ := SquareCylinder.cyl_inj (by linarith) (by linarith) h
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  exact ⟨hx, by linarith, by linarith⟩

/-- A point of a thickened vertex disc is never a point of the open part of a thickened loop:
the angles of the discs and of the loops differ modulo `8`. -/
theorem handcuffDiscThick_ne_loop {x₀ x₁ : ℝ} {q q' : (ℝ × ℝ) × ℝ}
    (hq : q.1.2 ∈ Icc (-1 : ℝ) 1) (hu : q.2 ∈ Icc (-1 : ℝ) 1)
    (hq' : q'.1.1 ∈ Ioo (0 : ℝ) 1) (hu' : q'.2 ∈ Icc (-1 : ℝ) 1) :
    handcuffDiscThick x₀ q ≠ handcuffLoopThick x₁ q' := by
  intro h
  obtain ⟨a1, a2⟩ := hq
  obtain ⟨b1, b2⟩ := hu
  obtain ⟨a3, a4⟩ := hq'
  obtain ⟨b3, b4⟩ := hu'
  obtain ⟨-, -, k, hk⟩ := SquareCylinder.cyl_inj (by linarith) (by linarith) h
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk2 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  omega

/-- Two points of the open parts of thickened loops agree only over the same point of a strand,
at the same parameter along the loop and at the same scale. -/
theorem handcuffLoopThick_inj {x₀ x₁ : ℝ} {q q' : (ℝ × ℝ) × ℝ}
    (hq : q.1.1 ∈ Ioo (0 : ℝ) 1) (hu : q.2 ∈ Icc (-1 : ℝ) 1)
    (hq' : q'.1.1 ∈ Ioo (0 : ℝ) 1) (hu' : q'.2 ∈ Icc (-1 : ℝ) 1)
    (h : handcuffLoopThick x₀ q = handcuffLoopThick x₁ q') :
    x₀ + q.1.2 / 8 = x₁ + q'.1.2 / 8 ∧ q.1.1 = q'.1.1 ∧ q.2 = q'.2 := by
  obtain ⟨a1, a2⟩ := hq
  obtain ⟨b1, b2⟩ := hu
  obtain ⟨a3, a4⟩ := hq'
  obtain ⟨b3, b4⟩ := hu'
  obtain ⟨hx, hr, k, hk⟩ := SquareCylinder.cyl_inj (by linarith) (by linarith) h
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  exact ⟨hx, by linarith, by linarith⟩

/-- A point of the square cylinder over the strips is never a point of the open part of the
thickened bridge, which lies over `x ∈ (3/8, 5/8)`. -/
theorem handcuff_cyl_ne_bridge {x θ r : ℝ} (hx : x ∈ strips) {q' : (ℝ × ℝ) × ℝ}
    (ht : q'.1.1 ∈ Ioo (0 : ℝ) 1) : SquareCylinder.cyl x θ r ≠ handcuffBridgeThick q' := by
  intro h
  have h1 : x = 3 / 8 + q'.1.1 / 4 := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) h
  obtain ⟨a3, a4⟩ := ht
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- The thickened bridge is injective. -/
theorem handcuffBridgeThick_injective : Function.Injective handcuffBridgeThick := by
  rintro ⟨⟨t, s⟩, u⟩ ⟨⟨t', s'⟩, u'⟩ h
  simp only [handcuffBridgeThick, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 : t = t' := by linarith
  have e2 : s = s' := by linarith
  have e3 : u = u' := by linarith
  rw [e1, e2, e3]

/-- The thickened discs and bands of the handcuff graph meet only where they must: the map from
all thickened pieces is injective. -/
theorem handcuff_thick_injOn :
    InjOn (fun q : (Fin 2 ⊕ Fin 3 ⊕ Fin 0) × ((ℝ × ℝ) × ℝ) ↦
        Sum.elim handcuffD (Sum.elim handcuffB (Fin.elim0 : Fin 0 → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ))
          q.1 q.2)
      {q | q.2 ∈ Sum.elim (fun _ ↦ closedBall 0 1) (Sum.elim (fun _ ↦ Ioo 0 1 ×ˢ Icc (-1) 1)
        (fun _ ↦ Ico 0 1 ×ˢ Icc (-1) 1)) q.1 ×ˢ Icc (-1) 1} := by
  rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
  rcases c with v | i | j
  · rcases c' with v' | i' | j'
    · simp only [mem_ofPred_eq, Sum.elim_inl, mem_prod, handcuff_mem_closedBall_iff] at hq hq' h
      obtain ⟨hx, h2, h3⟩ := handcuffDiscThick_inj hq.1.2 hq.2 hq'.1.2 hq'.2 h
      obtain ⟨rfl, h1⟩ := strand_inj hq.1.1 hq'.1.1 hx
      rw [Prod.ext (Prod.ext h1 h2) h3]
    · simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_prod,
        handcuff_mem_closedBall_iff] at hq hq' h
      exfalso
      by_cases hi : i' = 2
      · subst hi
        exact handcuff_cyl_ne_bridge (handcuff_strand_mem_strips v hq.1.1) hq'.1.1 h
      · rw [handcuffB_of_ne_two hi] at h
        exact handcuffDiscThick_ne_loop hq.1.2 hq.2 hq'.1.1 hq'.2 h
    · exact j'.elim0
  · rcases c' with v' | i' | j'
    · simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_prod,
        handcuff_mem_closedBall_iff] at hq hq' h
      exfalso
      by_cases hi : i = 2
      · subst hi
        exact handcuff_cyl_ne_bridge (handcuff_strand_mem_strips v' hq'.1.1) hq.1.1 h.symm
      · rw [handcuffB_of_ne_two hi] at h
        exact handcuffDiscThick_ne_loop hq'.1.2 hq'.2 hq.1.1 hq.2 h.symm
    · simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_prod] at hq hq' h
      by_cases hi : i = 2
      · by_cases hi' : i' = 2
        · subst hi
          subst hi'
          rw [handcuffBridgeThick_injective h]
        · exfalso
          subst hi
          rw [handcuffB_of_ne_two hi'] at h
          exact handcuff_cyl_ne_bridge (handcuffCentre_add_mem_strips hi' hq'.1.2) hq.1.1 h.symm
      · by_cases hi' : i' = 2
        · exfalso
          subst hi'
          rw [handcuffB_of_ne_two hi] at h
          exact handcuff_cyl_ne_bridge (handcuffCentre_add_mem_strips hi hq.1.2) hq'.1.1 h
        · rw [handcuffB_of_ne_two hi, handcuffB_of_ne_two hi'] at h
          obtain ⟨hx, h1, h3⟩ := handcuffLoopThick_inj hq.1.1 hq.2 hq'.1.1 hq'.2 h
          obtain ⟨rfl, h2⟩ := handcuffCentre_inj hi hi' hq.1.2 hq'.1.2 hx
          rw [Prod.ext (Prod.ext h1 h2) h3]
    · exact j'.elim0
  · exact j.elim0

/-- The flat pieces of the handcuff graph are the thickened pieces at the height `0`. -/
theorem handcuff_flat_eq (c : Fin 2 ⊕ Fin 3 ⊕ Fin 0) (q : ℝ × ℝ) :
    Sum.elim (fun v p ↦ handcuffD v (p, 0)) (Sum.elim (fun i p ↦ handcuffB i (p, 0))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ)) c q =
      Sum.elim handcuffD (Sum.elim handcuffB
        (Fin.elim0 : Fin 0 → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)) c (q, 0) := by
  rcases c with v | i | j
  · rfl
  · rfl
  · exact j.elim0

/-- The end of the band `i` at the side `b`, in the plane: the two loops end on the lines
`y = 5 / 8` and `y = 3 / 8` over their strands, the bridge on the lines `x = 3 / 8` and
`x = 5 / 8`. -/
theorem handcuffB_end (i : Fin 3) (b : Bool) (s : ℝ) :
    handcuffB i ((if b then 1 else 0, s), 0) =
      if i = 2 then ((if b then 5 / 8 else 3 / 8, 1 / 2 + s / 16), 0)
      else ((handcuffCentre i + s / 8, if b then 3 / 8 else 5 / 8), 0) := by
  by_cases hi : i = 2
  · subst hi
    cases b
    · simp [handcuffB_two, handcuffBridgeThick]
    · simp [handcuffB_two, handcuffBridgeThick]
      norm_num
  · rw [if_neg hi, handcuffB_of_ne_two hi]
    cases b
    · simpa using handcuffLoopThick_zero (handcuffCentre i) s
    · simpa using handcuffLoopThick_one (handcuffCentre i) s

/-- The six ends of the bands of the handcuff graph are disjoint segments, each run through
once. -/
theorem handcuff_injOn_end :
    InjOn (fun q : (Fin 3 × Bool) × ℝ ↦ handcuffB q.1.1 ((if q.1.2 then 1 else 0, q.2), 0))
      (univ ×ˢ Icc (-1) 1) := by
  rintro ⟨⟨i, b⟩, s⟩ ⟨-, hs⟩ ⟨⟨i', b'⟩, s'⟩ ⟨-, hs'⟩ h
  simp only at hs hs' h
  rw [handcuffB_end, handcuffB_end] at h
  obtain ⟨a1, a2⟩ := hs
  obtain ⟨a3, a4⟩ := hs'
  by_cases hi : i = 2
  · by_cases hi' : i' = 2
    · subst hi
      subst hi'
      cases b <;> cases b'
      · obtain rfl : s = s' := by simpa using h
        rfl
      · simp at h
      · simp at h
      · obtain rfl : s = s' := by simpa using h
        rfl
    · exfalso
      subst hi
      rw [if_pos rfl, if_neg hi'] at h
      cases b' <;> simp at h <;> linarith [h.2]
  · by_cases hi' : i' = 2
    · exfalso
      subst hi'
      rw [if_neg hi, if_pos rfl] at h
      cases b <;> simp at h <;> linarith [h.2]
    · rw [if_neg hi, if_neg hi'] at h
      simp only [Prod.mk.injEq, and_true] at h
      obtain ⟨hx, hy⟩ := h
      obtain ⟨rfl, rfl⟩ := handcuffCentre_inj hi hi' ⟨a1, a2⟩ ⟨a3, a4⟩ hx
      cases b <;> cases b' <;> first
        | rfl
        | (exfalso; norm_num at hy)

/-- A point of the boundary square of a vertex disc, from its parameter on the unit circle of the
sup norm. -/
theorem handcuffD_mem_image_sphere {v : Fin 2} {p : ℝ × ℝ} (hp : ‖p‖ = 1) {z : (ℝ × ℝ) × ℝ}
    (hz : z = ((strandCentre v + p.1 / 8, 1 / 2 + p.2 / 8), 0)) :
    z ∈ (fun p ↦ handcuffD v (p, 0)) '' sphere 0 1 := by
  have h2 : p.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hp ▸ norm_snd_le p)
  exact ⟨p, mem_sphere_zero_iff_norm.2 hp, (handcuffDiscThick_zero _ h2).trans hz.symm⟩

/-- Each end of a band of the handcuff graph lies on the boundary of the disc of its vertex. -/
theorem handcuff_band_end (i : Fin 3) (b : Bool) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    handcuffB i ((if b then 1 else 0, s), 0) ∈
      (fun p ↦ handcuffD (handcuffEnds (i, b)) (p, 0)) '' sphere 0 1 := by
  have habs : |s| ≤ 1 := abs_le.2 hs
  have habs2 : |s / 2| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have n1 : ‖((s, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def, habs]
  have n2 : ‖((s, -1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def, habs]
  have n3 : ‖((1, s / 2) : ℝ × ℝ)‖ = 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, max_eq_left habs2]
  have n4 : ‖((-1, s / 2) : ℝ × ℝ)‖ = 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_one, max_eq_left habs2]
  rw [handcuffB_end]
  fin_cases i <;> cases b
  · exact handcuffD_mem_image_sphere (v := 0) n1 (by simp [handcuffCentre, strandCentre]; norm_num)
  · exact handcuffD_mem_image_sphere (v := 0) n2 (by simp [handcuffCentre, strandCentre]; norm_num)
  · exact handcuffD_mem_image_sphere (v := 1) n1 (by simp [handcuffCentre, strandCentre]; norm_num)
  · exact handcuffD_mem_image_sphere (v := 1) n2 (by simp [handcuffCentre, strandCentre]; norm_num)
  · exact handcuffD_mem_image_sphere (v := 0) n3 (by simp [strandCentre]; norm_num; ring)
  · exact handcuffD_mem_image_sphere (v := 1) n4 (by simp [strandCentre]; norm_num; ring)

/-- The flat discs and bands of the handcuff graph meet only where they must. -/
theorem handcuff_flat_injOn :
    InjOn (fun q : (Fin 2 ⊕ Fin 3 ⊕ Fin 0) × (ℝ × ℝ) ↦
        Sum.elim (fun v p ↦ handcuffD v (p, 0)) (Sum.elim (fun i p ↦ handcuffB i (p, 0))
          (Fin.elim0 : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ)) q.1 q.2)
      {q | q.2 ∈ Sum.elim (fun _ ↦ closedBall 0 1) (Sum.elim (fun _ ↦ Ioo 0 1 ×ˢ Icc (-1) 1)
        (fun _ ↦ Ico 0 1 ×ˢ Icc (-1) 1)) q.1} := by
  rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
  simp only [handcuff_flat_eq] at h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key := handcuff_thick_injOn (x₁ := (c, (q, 0))) (x₂ := (c', (q', 0))) (mk_mem_prod hq h0)
    (mk_mem_prod hq' h0) h
  simp only [Prod.mk.injEq, and_true] at key
  rw [key.1, key.2]

/-- The handcuff graph on the square cylinder: a vertex disc on each of the two square rings, the
two rings cut open into loops, and a straight bridge between the two discs. -/
noncomputable def handcuff : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 2
  nE := 3
  nC := 0
  ends := handcuffEnds
  card_ends := fun v ↦ by
    rw [Nat.card_eq_fintype_card]
    revert v
    decide
  disc := fun v p ↦ handcuffD v (p, 0)
  band := fun i p ↦ handcuffB i (p, 0)
  ring := Fin.elim0
  twist := Fin.elim0
  continuousOn_disc := fun v ↦
    ((continuous_handcuffDiscThick _).comp (continuous_id.prodMk continuous_const)).continuousOn
  continuousOn_band := fun i ↦
    ((continuous_handcuffB i).comp (continuous_id.prodMk continuous_const)).continuousOn
  continuous_ring := fun j ↦ Fin.elim0 j
  ring_periodic := fun j ↦ Fin.elim0 j
  band_end := fun i b s hs ↦ handcuff_band_end i b s hs
  injOn_end := handcuff_injOn_end
  injOn := handcuff_flat_injOn
  tame := ⟨handcuffD, handcuffB, Fin.elim0, fun v ↦ (continuous_handcuffDiscThick _).continuousOn,
    fun i ↦ (continuous_handcuffB i).continuousOn, fun j ↦ j.elim0, fun j ↦ j.elim0,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun j ↦ j.elim0, handcuff_thick_injOn⟩

/-- The vertex discs of the handcuff graph are the two middle squares of the strips. -/
theorem handcuff_discs : handcuff.discs = flat (strips ×ˢ Icc (3 / 8) (5 / 8)) := by
  ext ⟨⟨x, y⟩, z⟩
  simp only [discs, mem_iUnion, mem_image]
  constructor
  · rintro ⟨v, p, hp, h⟩
    obtain ⟨h1, h2⟩ := (handcuff_mem_closedBall_iff p).1 hp
    have h' : handcuffDiscThick (strandCentre v) (p, 0) = ((x, y), z) := h
    rw [handcuffDiscThick_zero _ h2] at h'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    exact ⟨⟨handcuff_strand_mem_strips v h1, by linarith [h2.1], by linarith [h2.2]⟩, rfl⟩
  · rintro ⟨⟨hx, hy1, hy2⟩, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    simp only at hx hy1 hy2
    have key : ∀ v : Fin 2, x - strandCentre v ∈ Icc (-(1 / 8) : ℝ) (1 / 8) →
        ∃ p ∈ closedBall (0 : ℝ × ℝ) 1, handcuff.disc v p = ((x, y), 0) := by
      rintro v ⟨a, b⟩
      have h2 : 8 * (y - 1 / 2) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨(8 * (x - strandCentre v), 8 * (y - 1 / 2)),
        (handcuff_mem_closedBall_iff _).2 ⟨⟨by linarith, by linarith⟩, h2⟩, ?_⟩
      refine (handcuffDiscThick_zero (p := (8 * (x - strandCentre v), 8 * (y - 1 / 2))) _ h2).trans
        ?_
      simp only [Prod.mk.injEq, and_true]
      constructor <;> ring
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨(0 : Fin 2),
        key 0 ⟨by simp [strandCentre]; linarith, by simp [strandCentre]; linarith⟩⟩
    · exact ⟨(1 : Fin 2),
        key 1 ⟨by simp [strandCentre]; linarith, by simp [strandCentre]; linarith⟩⟩

/-- A vertex disc of the handcuff graph, as a piece of the square cylinder. -/
theorem handcuff_disc_apply (v : Fin 2) (p : ℝ × ℝ) :
    handcuff.disc v p = cylMap (strandCentre v + p.1 / 8, 1 / 2 + p.2 / 8) := by
  show SquareCylinder.cyl _ _ (1 + 0 / 8) = SquareCylinder.cyl _ _ 1
  rw [zero_div, add_zero]

/-- A loop of the handcuff graph, as a piece of the square cylinder. -/
theorem handcuffLoopThick_apply_zero (x₀ : ℝ) (p : ℝ × ℝ) :
    handcuffLoopThick x₀ (p, 0) = cylMap (x₀ + p.2 / 8, 5 / 8 + p.1 * (31 / 4)) := by
  show SquareCylinder.cyl _ _ (1 + 0 / 8) = SquareCylinder.cyl _ _ 1
  rw [zero_div, add_zero]

/-- The bridge of the handcuff graph is the flat band `[3/8, 5/8] × [7/16, 9/16]`. -/
theorem handcuff_bridge_image :
    (fun p ↦ handcuffBridgeThick (p, 0)) '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      flat (Icc (3 / 8) (5 / 8) ×ˢ Icc (7 / 16) (9 / 16)) := by
  ext ⟨⟨x, y⟩, z⟩
  constructor
  · rintro ⟨⟨t, s⟩, ⟨⟨a, b⟩, c, d⟩, h⟩
    simp only [handcuffBridgeThick, zero_div, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp only at a b c d
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    simp only at a b c d
    refine ⟨(4 * (x - 3 / 8), 16 * (y - 1 / 2)),
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    simp only [handcuffBridgeThick, zero_div, Prod.mk.injEq, and_true]
    constructor <;> ring

/-- The ribbon of the handcuff graph is the two square rings and the bridge. -/
theorem handcuff_ribbon :
    handcuff.ribbon = splitPair.ribbon ∪ flat (Icc (3 / 8) (5 / 8) ×ˢ Icc (7 / 16) (9 / 16)) := by
  rw [splitPair_ribbon, ← handcuff_bridge_image]
  apply Subset.antisymm
  · rintro q ((hq | hq) | hq)
    · obtain ⟨v, p, hp, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨h1, -⟩ := (handcuff_mem_closedBall_iff p).1 hp
      exact Or.inl ⟨(strandCentre v + p.1 / 8, 1 / 2 + p.2 / 8),
        ⟨handcuff_strand_mem_strips v h1, mem_univ _⟩, (handcuff_disc_apply v p).symm⟩
    · obtain ⟨(i : Fin 3), p, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hq
      by_cases hi : i = 2
      · subst hi
        exact Or.inr ⟨p, ⟨ht, hs⟩, rfl⟩
      · left
        refine ⟨(handcuffCentre i + p.2 / 8, 5 / 8 + p.1 * (31 / 4)),
          ⟨handcuffCentre_add_mem_strips hi hs, mem_univ _⟩, ?_⟩
        show _ = handcuffB i (p, 0)
        rw [handcuffB_of_ne_two hi, handcuffLoopThick_apply_zero]
    · obtain ⟨j, -⟩ := mem_iUnion.1 hq
      exact j.elim0
  · rintro q (⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨θ₀, n, ⟨h1, h2⟩, rfl⟩ := SquareCylinder.exists_reduce (3 / 8) θ
      have e : cylMap (x, θ₀ + n * 8) = cylMap (x, θ₀) :=
        SquareCylinder.cyl_add_int_mul x θ₀ 1 n
      rw [e]
      by_cases hθ : θ₀ ≤ 5 / 8
      · have key : ∀ v : Fin 2, x - strandCentre v ∈ Icc (-(1 / 8) : ℝ) (1 / 8) →
            cylMap (x, θ₀) ∈ handcuff.discs := by
          rintro v ⟨a, b⟩
          refine mem_iUnion.2 ⟨v, (8 * (x - strandCentre v), 8 * (θ₀ - 1 / 2)),
            (handcuff_mem_closedBall_iff _).2 ⟨⟨by linarith, by linarith⟩, by linarith,
              by linarith⟩, ?_⟩
          rw [handcuff_disc_apply]
          congr 1
          ext <;> simp
        left; left
        rcases hx with ⟨a, b⟩ | ⟨a, b⟩
        · exact key 0 ⟨by simp [strandCentre]; linarith, by simp [strandCentre]; linarith⟩
        · exact key 1 ⟨by simp [strandCentre]; linarith, by simp [strandCentre]; linarith⟩
      · push Not at hθ
        have key : ∀ i : Fin 3, i ≠ 2 → x - handcuffCentre i ∈ Icc (-(1 / 8) : ℝ) (1 / 8) →
            cylMap (x, θ₀) ∈ ⋃ i, handcuff.band i '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
          rintro i hi ⟨a, b⟩
          refine mem_iUnion.2 ⟨i, ((θ₀ - 5 / 8) / (31 / 4), 8 * (x - handcuffCentre i)),
            ⟨⟨div_nonneg (by linarith) (by norm_num),
              (div_le_one (by norm_num)).2 (by linarith)⟩, by linarith, by linarith⟩, ?_⟩
          show handcuffB i (_, 0) = _
          rw [handcuffB_of_ne_two hi, handcuffLoopThick_apply_zero]
          congr 1
          ext <;> simp
        left; right
        rcases hx with ⟨a, b⟩ | ⟨a, b⟩
        · exact key 0 (by decide)
            ⟨by simp [handcuffCentre]; linarith, by simp [handcuffCentre]; linarith⟩
        · exact key 1 (by decide)
            ⟨by simp [handcuffCentre]; linarith, by simp [handcuffCentre]; linarith⟩
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨(2 : Fin 3), p, hp, rfl⟩))

/-- A flat set over a part of the unit square lies in the box. -/
theorem handcuff_flat_subset_box {S : Set (ℝ × ℝ)} (hS : S ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    flat S ⊆ LocalMove.box := by
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  rw [mem_singleton_iff] at hz
  subst hz
  exact ⟨hS hp, by norm_num, by norm_num⟩

/-- The two middle squares of the strips lie in the unit square. -/
theorem handcuff_squares_subset : strips ×ˢ Icc (3 / 8 : ℝ) (5 / 8) ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  rintro ⟨x, y⟩ ⟨hx, hy1, hy2⟩
  simp only [mem_prod, mem_Icc] at hy1 hy2 ⊢
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The bridge of the handcuff graph lies in the unit square. -/
theorem handcuff_bridge_subset :
    Icc (3 / 8 : ℝ) (5 / 8) ×ˢ Icc (7 / 16 : ℝ) (9 / 16) ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  rintro ⟨x, y⟩ ⟨⟨a, b⟩, c, d⟩
  simp only [mem_prod, mem_Icc] at a b c d ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The bridge and the two rings lie on the square tube, so that the ribbons of the split pair of
rings and of the handcuff graph are locally planar. -/
theorem isLocallyPlanar_handcuff_ribbon :
    Knot.IsLocallyPlanar splitPair.ribbon ∧ Knot.IsLocallyPlanar handcuff.ribbon := by
  have hs : splitPair.ribbon ⊆ range fun q : ℝ × ℝ => SquareCylinder.cyl q.1 q.2 1 := by
    rw [splitPair_ribbon]
    rintro _ ⟨q, -, rfl⟩
    exact ⟨q, rfl⟩
  refine ⟨Knot.KTG.isLocallyPlanar_range_cyl.mono hs, Knot.KTG.isLocallyPlanar_range_cyl.mono ?_⟩
  rw [handcuff_ribbon]
  refine union_subset hs ?_
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨-, hy⟩, hz⟩
  refine ⟨(x, y), ?_⟩
  rw [show z = 0 from hz]
  exact SquareCylinder.cyl_top (by linarith [hy.1]) (by linarith [hy.2])

/-- The handcuff graph arises from the split pair of rings by a replacement inside the box
(chart: the identity): in the box the two strips stay, the two middle squares become vertex
discs and the band `[3/8, 5/8] × [7/16, 9/16]` joins them. -/
theorem replacesIn_handcuff :
    ReplacesIn id ((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc 0 1) ∅
      ((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc 0 1 ∪
        Icc (3 / 8) (5 / 8) ×ˢ Icc (7 / 16) (9 / 16))
      ((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc (3 / 8) (5 / 8)) splitPair handcuff := by
  have hsq := handcuff_flat_subset_box handcuff_squares_subset
  have hbr := handcuff_flat_subset_box handcuff_bridge_subset
  refine ⟨Topology.IsOpenEmbedding.id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_id, image_id]
    exact splitPair_inter_box
  · simp [splitPair_discs, flat]
  · rw [image_id, image_id, handcuff_ribbon, union_inter_distrib_right, splitPair_inter_box,
      inter_eq_left.2 hbr]
    exact (union_prod (s₁ := strips ×ˢ Icc (0 : ℝ) 1)).symm
  · rw [image_id, image_id, handcuff_discs]
    exact inter_eq_left.2 hsq
  · rw [image_id, handcuff_ribbon, union_sdiff_distrib, sdiff_eq_empty.2 hbr, union_empty]
  · rw [image_id, handcuff_discs, splitPair_discs, sdiff_eq_empty.2 hsq, empty_sdiff]

end KTGSquareRings
