/-
Moving the vertices of a polygon along it and through its corners.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Positions
import Canon.Diagram.MoveBound.Proofs.Tower.SlideSequence

/-!
# Passing a corner

A vertex that is not at a corner slides along the polygon between its neighbours.  A corner and
such a vertex behind it change their roles in three slides: the vertex comes near, the corner
vertex is pulled back, cutting off a small triangle that no other point of the polygons meets, and
the other vertex goes into the corner.

## Main definitions

* `LowDimensionalTopology.Tower.setPlace`: change the parameter of one vertex.

## Main results

* `LowDimensionalTopology.Tower.exists_shortcut`: small triangles at a point of embedded polygons are free.
* `LowDimensionalTopology.Tower.slide_setPlace`: a vertex slides along the polygon.
* `LowDimensionalTopology.Tower.slidesWithin_pass`: three slides move a vertex through a corner.
-/

open Set Reidemeister Function

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m m' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : Fin k × ZMod m → E} {P : Fin k → ℤ → ℝ} {p : ℤ → ℝ}

omit [NormedSpace ℝ E] in
/-- The edge vectors repeat. -/
theorem stepVec_add_mul (v : Fin k × ZMod m → E) (i : Fin k) (n z : ℤ) :
    stepVec v i (n + z * m) = stepVec v i n := by
  simp [stepVec]

/-- Corners repeat. -/
theorem IsCorner.add_mul {i : Fin k} {x : ℝ} (h : IsCorner v i x) (z : ℤ) :
    IsCorner v i (x + z * m) := by
  obtain ⟨n, rfl, hn⟩ := h
  refine ⟨n + z * m, by push_cast; ring, ?_⟩
  rwa [show n + z * (m : ℤ) - 1 = n - 1 + z * m by ring, stepVec_add_mul, stepVec_add_mul]

/-- Some period copy lies in a given interval of one period. -/
theorem exists_add_mul_mem_Ico [NeZero m] (a x : ℝ) : ∃ z : ℤ, x + z * m ∈ Ico a (a + m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have h1 := (le_div_iff₀ hm).1 (Int.floor_le ((x - a) / m))
  have h2 := (div_lt_iff₀ hm).1 (Int.lt_floor_add_one ((x - a) / m))
  exact ⟨-⌊(x - a) / m⌋, by push_cast; linarith, by push_cast; linarith⟩

/-- Two consecutive edges of embedded polygons do not fold back. -/
theorem eq_zero_of_fold [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v) {i : Fin k} {c : ℤ}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α • stepVec v i (c - 1) + β • stepVec v i c = 0) : α = 0 ∧ β = 0 := by
  by_contra hne
  have hpos : 0 < α + β := by
    rcases hα.eq_or_lt with rfl | hα'
    · rcases hβ.eq_or_lt with rfl | hβ'
      · exact absurd ⟨rfl, rfl⟩ hne
      · linarith
    · linarith
  set t : ℝ := 1 / (2 * (α + β)) with ht
  have ht0 : 0 < t := by positivity
  have htsum : t * α + t * β = 1 / 2 := by rw [ht]; field_simp
  have hta : 0 ≤ t * α := mul_nonneg ht0.le hα
  have htb : 0 ≤ t * β := mul_nonneg ht0.le hβ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  refine polyCurve_ne hv (i := i) (x := c - t * α) (y := c + t * β) (by linarith) (by linarith) ?_
  have e1 := polyCurve_sub_eq v i (n := c - 1) (x := c - t * α) (y := (c : ℝ))
    ⟨by push_cast; linarith, by push_cast; linarith⟩
    ⟨by push_cast; linarith, by push_cast; linarith⟩
  have e2 := polyCurve_sub_eq v i (n := c) (x := (c : ℝ)) (y := c + t * β)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [← sub_eq_zero, ← neg_eq_zero]
  calc -(polyCurve v i (c - t * α) - polyCurve v i (c + t * β))
      = (polyCurve v i c - polyCurve v i (c - t * α)) +
        (polyCurve v i (c + t * β) - polyCurve v i c) := by abel
    _ = (c - (c - t * α)) • stepVec v i (c - 1) + (c + t * β - c) • stepVec v i c := by rw [e1, e2]
    _ = t • (α • stepVec v i (c - 1) + β • stepVec v i c) := by module
    _ = 0 := by rw [h, smul_zero]

/-- **A small triangle at a point of embedded polygons is free.**  Short cuts across the point with
parameter `c` meet the polygons only at the parameters that they cut off. -/
theorem exists_shortcut [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v) (i : Fin k) (c : ℤ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ y x : ℝ, y ∈ Icc ((c : ℝ) - η) c → x ∈ Icc (c : ℝ) (c + η) →
      y < x → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i' z, polyCurve v i' z =
        (1 - s) • polyCurve v i y + s • polyCurve v i x →
      i' = i ∧ ∃ w : ℤ, z + w * m ∈ Ioo y x := by
  set J : Fin k → Set ℝ := fun i' =>
    if i' = i then Icc ((c : ℝ) + 1 / 2) (c - 1 / 2 + m) else Icc 0 (m : ℝ)
  set U := ⋃ i', polyCurve v i' '' J i'
  have hclosed : IsClosed U := isClosed_iUnion_of_finite fun i' => by
    refine (IsCompact.image ?_ (continuous_polyCurve v i')).isClosed
    simp only [J]
    split_ifs <;> exact isCompact_Icc
  have hout : polyCurve v i c ∉ U := by
    simp only [U, mem_iUnion, mem_image, not_exists, not_and]
    intro i' x hx he
    obtain ⟨rfl, z, hz⟩ := eq_of_polyCurve_eq hv he
    simp only [J, if_true, mem_Icc] at hx
    have h0 : (c : ℝ) < x := by linarith
    exact polyCurve_ne hv h0 (by linarith) he.symm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl _ hout
  set M := ‖stepVec v i (c - 1)‖ + ‖stepVec v i c‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min (1 / 2) (δ / M), lt_min (by norm_num) (div_pos hδ hM), min_le_left _ _,
    fun y x hy hx hyx s hs i' z hz => ?_⟩
  have hy' : (c : ℝ) - 1 / 2 ≤ y := le_trans (by linarith [min_le_left (1 / 2) (δ / M)]) hy.1
  have hx' : x ≤ (c : ℝ) + 1 / 2 := hx.2.trans (by linarith [min_le_left (1 / 2) (δ / M)])
  have ey := polyCurve_sub_eq v i (n := c - 1) (x := y) (y := (c : ℝ))
    ⟨by push_cast; linarith, by push_cast; linarith [hy.2]⟩
    ⟨by push_cast; linarith, by push_cast; linarith⟩
  have ex := polyCurve_sub_eq v i (n := c) (x := (c : ℝ)) (y := x)
    ⟨le_rfl, by linarith⟩ ⟨hx.1, by linarith⟩
  set q := (1 - s) • polyCurve v i y + s • polyCurve v i x
  have hq : q - polyCurve v i c =
      -(((1 - s) * (c - y)) • stepVec v i (c - 1)) + (s * (x - c)) • stepVec v i c := by
    rw [mul_smul, mul_smul, ← ey, ← ex]
    simp only [q]
    module
  have hq' : q ∉ U := fun hU => by
    refine hball (Metric.mem_ball.2 ?_) hU
    rw [dist_eq_norm, hq]
    have h1 : (1 - s) * (c - y) ≤ δ / M := by
      nlinarith [hs.1, hs.2, hy.1, hy.2, min_le_right (1 / 2) (δ / M)]
    have h2 : s * (x - c) ≤ δ / M := by
      nlinarith [hs.1, hs.2, hx.1, hx.2, min_le_right (1 / 2) (δ / M)]
    have h3 : (1 - s) * (c - y) * ‖stepVec v i (c - 1)‖ ≤ δ / M * ‖stepVec v i (c - 1)‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h4 : s * (x - c) * ‖stepVec v i c‖ ≤ δ / M * ‖stepVec v i c‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    calc _ ≤ ‖-(((1 - s) * (c - y)) • stepVec v i (c - 1))‖ + ‖(s * (x - c)) • stepVec v i c‖ :=
          norm_add_le _ _
      _ = (1 - s) * (c - y) * ‖stepVec v i (c - 1)‖ + s * (x - c) * ‖stepVec v i c‖ := by
          rw [norm_neg, norm_smul_of_nonneg (mul_nonneg (by linarith [hs.2]) (by linarith [hy.2])),
            norm_smul_of_nonneg (mul_nonneg hs.1.le (by linarith [hx.1]))]
      _ ≤ δ / M * (M - 1) := by simp only [M]; linarith
      _ < δ := by rw [mul_sub, div_mul_cancel₀ δ hM.ne', mul_one]; linarith [div_pos hδ hM]
  have hi : i' = i := by
    by_contra hne
    obtain ⟨w, hw⟩ := exists_add_mul_mem_Ico (m := m) 0 z
    refine hq' (mem_iUnion.2 ⟨i', z + w * m, ?_, by rw [polyCurve_add_mul, hz]⟩)
    simp only [J, if_neg hne, mem_Icc]
    exact ⟨hw.1, by linarith [hw.2]⟩
  subst hi
  obtain ⟨w, hw⟩ := exists_add_mul_mem_Ico (m := m) ((c : ℝ) - 1 / 2) z
  refine ⟨rfl, w, ?_⟩
  set z' := z + w * m
  have hz' : polyCurve v i' z' = q := by rw [polyCurve_add_mul, hz]
  by_contra hcon
  have hnear : z' ≤ (c : ℝ) + 1 / 2 := by
    by_contra hfar
    refine hq' (mem_iUnion.2 ⟨i', z', ?_, hz'⟩)
    simp only [J, if_true, mem_Icc]
    exact ⟨by linarith, hw.2.le⟩
  rcases not_and_or.1 hcon with h | h <;> rw [not_lt] at h
  · have ez := polyCurve_sub_eq v i' (n := c - 1) (x := z') (y := (c : ℝ))
      ⟨by push_cast; linarith [hw.1], by push_cast; linarith [hy.2]⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have h0 : (c - z' - (1 - s) * (c - y)) • stepVec v i' (c - 1) +
        (s * (x - c)) • stepVec v i' c = 0 := by
      rw [sub_smul, ← ez, hz', ← neg_sub q, hq]
      abel
    have := eq_zero_of_fold hv (by nlinarith [hs.1, hy.2]) (by nlinarith [hs.1, hx.1]) h0
    rcases hy.2.eq_or_lt with rfl | hyc
    · nlinarith [this.2, hs.1]
    · nlinarith [this.1, hs.1]
  · have ez := polyCurve_sub_eq v i' (n := c) (x := (c : ℝ)) (y := z')
      ⟨le_rfl, by linarith⟩ ⟨by linarith [hx.1], by linarith⟩
    have h0 : ((1 - s) * (c - y)) • stepVec v i' (c - 1) +
        (z' - c - s * (x - c)) • stepVec v i' c = 0 := by
      rw [sub_smul, ← ez, hz', hq]
      abel
    have := eq_zero_of_fold hv (by nlinarith [hs.2, hy.2]) (by nlinarith [hs.2, hx.1]) h0
    rcases hy.2.eq_or_lt with rfl | hyc
    · nlinarith [this.2, hs.2]
    · nlinarith [this.1, hs.2]

/-! ### Changing one parameter -/

/-- The places `p` with the vertex `j` and its copies moved to the parameter `x`. -/
def setPlace (m m' : ℕ) (p : ℤ → ℝ) (j : ℤ) (x : ℝ) (l : ℤ) : ℝ :=
  if (m' : ℤ) ∣ l - j then x + ((l - j) / m' : ℤ) * m else p l

/-- The other vertices keep their parameters. -/
theorem setPlace_of_not_dvd {j l : ℤ} (h : ¬ (m' : ℤ) ∣ l - j) (x : ℝ) :
    setPlace m m' p j x l = p l := if_neg h

/-- The copies of the moved vertex. -/
theorem setPlace_add_mul [NeZero m'] (p : ℤ → ℝ) (j z : ℤ) (x : ℝ) :
    setPlace m m' p j x (j + z * m') = x + z * m := by
  rw [setPlace, add_sub_cancel_left, if_pos (dvd_mul_left _ _),
    Int.mul_ediv_cancel z (by exact_mod_cast NeZero.ne m')]

/-- The moved vertex. -/
theorem setPlace_self [NeZero m'] (p : ℤ → ℝ) (j : ℤ) (x : ℝ) : setPlace m m' p j x j = x := by
  simpa using setPlace_add_mul (m := m) (m' := m') p j 0 x

/-- A vertex moved between its neighbours gives places again. -/
theorem IsPlaces.setPlace [NeZero m'] (hp : IsPlaces m m' p) (hm' : 2 ≤ m') {j : ℤ} {x : ℝ}
    (h1 : p (j - 1) < x) (h2 : x < p (j + 1)) : IsPlaces m m' (setPlace m m' p j x) := by
  refine ⟨strictMono_int_of_lt_succ fun l => ?_, fun l => ?_⟩
  · by_cases hl : (m' : ℤ) ∣ l - j
    · obtain ⟨z, hz⟩ := hl
      have el : l = j + z * m' := by linarith [mul_comm (m' : ℤ) z]
      have hn : ¬ (m' : ℤ) ∣ l + 1 - j := fun hd => by
        have h := Int.le_of_dvd one_pos (show (m' : ℤ) ∣ 1 by simpa using dvd_sub hd ⟨z, hz⟩)
        omega
      rw [setPlace_of_not_dvd hn, el, setPlace_add_mul,
        show j + z * m' + 1 = j + 1 + z * m' by ring, hp.add_mul]
      linarith
    · rw [setPlace_of_not_dvd hl]
      by_cases hl' : (m' : ℤ) ∣ l + 1 - j
      · obtain ⟨z, hz⟩ := hl'
        have el : l + 1 = j + z * m' := by linarith [mul_comm (m' : ℤ) z]
        rw [el, setPlace_add_mul, show l = j - 1 + z * m' by omega, hp.add_mul]
        linarith
      · rw [setPlace_of_not_dvd hl']
        exact hp.strictMono (lt_add_one l)
  · by_cases hl : (m' : ℤ) ∣ l - j
    · obtain ⟨z, hz⟩ := hl
      have el : l = j + z * m' := by linarith [mul_comm (m' : ℤ) z]
      subst el
      rw [setPlace_add_mul, show j + z * m' + m' = j + (z + 1) * m' by ring, setPlace_add_mul]
      push_cast
      ring
    · rw [setPlace_of_not_dvd hl, setPlace_of_not_dvd (fun hd => hl ?_), hp.add_period]
      simpa [add_sub_right_comm] using hd

/-- Moving one parameter moves one vertex. -/
theorem poly_update_setPlace [NeZero m'] (P : Fin k → ℤ → ℝ) (i : Fin k) (j : ℤ) (x : ℝ) :
    poly (m' := m') v (update P i (setPlace m m' (P i) j x)) =
      update (poly v P) (i, (j : ZMod m')) (polyCurve v i x) := by
  funext a
  obtain ⟨i', a⟩ := a
  by_cases hi : i' = i
  · subst hi
    by_cases ha : a = (j : ZMod m')
    · subst ha
      have hval : ((j : ZMod m').val : ℤ) = j + -(j / m') * m' := by
        rw [ZMod.val_intCast]
        linarith [Int.emod_add_mul_ediv j m', mul_comm (m' : ℤ) (j / m')]
      rw [update_self, poly, update_self, hval, setPlace_add_mul, polyCurve_add_mul]
    · rw [update_of_ne (by simpa using ha), poly, update_self, setPlace_of_not_dvd]
      · rfl
      · intro hd
        apply ha
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub j (a.val : ℤ) m').2 hd
        simpa using this.symm
  · rw [update_of_ne (by simp [hi]), poly, poly, update_of_ne hi]

/-- Updated places are places. -/
theorem isPlaces_update [NeZero m'] (hm' : 2 ≤ m') (hP : ∀ i, IsPlaces m m' (P i)) (i : Fin k)
    {j : ℤ} {x : ℝ} (h1 : P i (j - 1) < x) (h2 : x < P i (j + 1)) :
    ∀ l, IsPlaces m m' (update P i (setPlace m m' (P i) j x) l) := fun l => by
  rcases eq_or_ne l i with rfl | hl
  · rw [update_self]; exact (hP l).setPlace hm' h1 h2
  · rw [update_of_ne hl]; exact hP l

/-- A vertex off the corners can be moved keeping all corners. -/
theorem HasCorners.update (hP : ∀ i, IsPlaces m m' (P i)) (hC : HasCorners v P) {i : Fin k}
    {j : ℤ} (hj : ¬ IsCorner v i (P i j)) (x : ℝ) :
    HasCorners v (Function.update P i (setPlace m m' (P i) j x)) := by
  intro l c hc
  obtain ⟨n, rfl⟩ := hC l c hc
  rcases eq_or_ne l i with rfl | hl
  · refine ⟨n, ?_⟩
    rw [update_self, setPlace_of_not_dvd]
    rintro ⟨z, hz⟩
    apply hj
    have := hc.add_mul (-z)
    rwa [show n = j + z * m' by linarith [mul_comm (m' : ℤ) z], (hP l).add_mul,
      show P l j + z * m + ((-z : ℤ) : ℝ) * m = P l j by push_cast; ring] at this
  · exact ⟨n, by rw [update_of_ne hl]⟩

/-- A combination of two points with no corner between them is a point between them. -/
theorem exists_polyCurve_combo (hv : IsEmbedded (cyclicNext (Fin k) m) v) {i : Fin k} {a b : ℝ}
    (hfree : ∀ c ∈ Ioo (min a b) (max a b), ¬ IsCorner v i c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ y ∈ uIcc a b, polyCurve v i y = (1 - s) • polyCurve v i a + s • polyCurve v i b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at hfree
    rw [uIcc_of_le h]
    exact exists_polyCurve_eq_combo hv h hfree hs
  · rw [min_eq_right h, max_eq_left h] at hfree
    rw [uIcc_of_ge h]
    obtain ⟨y, hy, e⟩ := exists_polyCurve_eq_combo hv h hfree (s := 1 - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨y, hy, by rw [e, sub_sub_cancel, add_comm]⟩

/-- **A vertex off the corners slides along the polygon between its neighbours.** -/
theorem slide_setPlace [NeZero m] [NeZero m'] (hm' : 2 ≤ m')
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hP : ∀ i, IsPlaces m m' (P i))
    (hC : HasCorners v P) {i : Fin k} {j : ℤ} (hj : ¬ IsCorner v i (P i j)) {x : ℝ}
    (h1 : P i (j - 1) < x) (h2 : x < P i (j + 1)) :
    Slide (cyclicNext (Fin k) m') (poly v P)
      (poly v (update P i (setPlace m m' (P i) j x))) := by
  have hlo : P i (j - 1) < P i j := (hP i).strictMono (by omega)
  have hhi : P i j < P i (j + 1) := (hP i).strictMono (by omega)
  refine ⟨(i, (j : ZMod m')), polyCurve v i x, poly_update_setPlace P i j x, fun τ hτ => ?_⟩
  obtain ⟨y, hy, e⟩ := exists_polyCurve_combo hv (a := P i j) (b := x) (i := i) (fun c hc => by
    rcases lt_trichotomy c (P i j) with h | rfl | h
    · have hfree := hC.not_isCorner hP i (j - 1)
      rw [sub_add_cancel] at hfree
      exact hfree c ⟨lt_trans (lt_min hlo h1) hc.1, h⟩
    · exact hj
    · exact hC.not_isCorner hP i j c ⟨h, lt_trans hc.2 (max_lt hhi h2)⟩) hτ
  rw [poly_intCast hP, ← e, ← poly_update_setPlace P i j y]
  refine isEmbedded_poly hm' hv (isPlaces_update hm' hP i ?_ ?_) (hC.update hP hj y)
  · exact lt_of_lt_of_le (lt_min hlo h1) hy.1
  · exact lt_of_le_of_lt hy.2 (max_lt hhi h2)

/-- **A cut corner is embedded.**  With a corner vertex at the integer `c` and a vertex off the
corners after it, both may move a little, the first back and the second to the parameters after
`c`. -/
theorem isEmbedded_cut [NeZero m] [NeZero m'] (hm' : 3 ≤ m')
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hP : ∀ i, IsPlaces m m' (P i))
    (hC : HasCorners v P) {i : Fin k} {j : ℤ} {c : ℤ} (hc : P i j = c)
    (hj : ¬ IsCorner v i (P i (j + 1))) {η : ℝ}
    (hη : ∀ y x : ℝ, y ∈ Icc ((c : ℝ) - η) c → x ∈ Icc (c : ℝ) (c + η) → y < x →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i' z, polyCurve v i' z =
        (1 - s) • polyCurve v i y + s • polyCurve v i x →
      i' = i ∧ ∃ w : ℤ, z + w * m ∈ Ioo y x)
    {y x : ℝ} (hy : y ∈ Icc ((c : ℝ) - η) c) (hx : x ∈ Icc (c : ℝ) (c + η)) (hyx : y < x)
    (hy1 : P i (j - 1) < y) (hx1 : x < P i (j + 2)) :
    IsEmbedded (cyclicNext (Fin k) m')
      (update (update (poly v P) (i, (j : ZMod m')) (polyCurve v i y))
        (i, ((j + 1 : ℤ) : ZMod m')) (polyCurve v i x)) := by
  have hnd : ∀ d : ℤ, d ≠ 0 → |d| < m' → ¬ (m' : ℤ) ∣ d := fun d hd hd' h =>
    absurd (Int.le_of_dvd (abs_pos.2 hd) ((dvd_abs _ _).2 h)) (not_le.2 hd')
  have hy2 : y < P i (j + 1) := hy.2.trans_lt (hc ▸ (hP i).strictMono (by omega))
  have hP1 := isPlaces_update (by omega) hP i hy1 hy2
  set P1 := update P i (setPlace m m' (P i) j y) with hP1def
  have e1 : P1 i j = y := by simp [hP1def, setPlace_self]
  have e2 : ∀ l : ℤ, ¬ (m' : ℤ) ∣ l - j → P1 i l = P i l := fun l hl => by
    simp [hP1def, setPlace_of_not_dvd hl]
  have hP2 := isPlaces_update (by omega) hP1 i (j := j + 1) (x := x)
    (by rw [add_sub_cancel_right, e1]; exact hyx)
    (by
      rw [show j + 1 + 1 = j + 2 by ring, e2 _ (hnd _ (by omega) (by rw [abs_lt]; omega))]
      exact hx1)
  set P2 := update P1 i (setPlace m m' (P1 i) (j + 1) x) with hP2def
  have f1 : P2 i (j + 1) = x := by simp [hP2def, setPlace_self]
  have f2 : ∀ l : ℤ, ¬ (m' : ℤ) ∣ l - (j + 1) → P2 i l = P1 i l := fun l hl => by
    simp [hP2def, setPlace_of_not_dvd hl]
  have f3 : P2 i j = y := by rw [f2 _ (hnd _ (by omega) (by rw [abs_lt]; omega)), e1]
  have h21 : P1 = update P i (setPlace m m' (P i) j y) := rfl
  rw [← poly_update_setPlace P, ← poly_update_setPlace P1, ← hP2def]
  refine isEmbedded_poly_of_separated (by omega) hv hP2 (i₀ := i) (j₀ := j)
    (fun i' l hl d hd => ?_) ?_
  · rcases eq_or_ne i' i with rfl | hne
    · replace hl : ¬ (m' : ℤ) ∣ l - j := hl.resolve_left (by simp)
      by_cases hnext : (m' : ℤ) ∣ l - (j + 1)
      · obtain ⟨z, hz⟩ := hnext
        have el : l = j + 1 + z * m' := by linarith [mul_comm (m' : ℤ) z]
        subst el
        rw [(hP2 i').add_mul, f1, show j + 1 + z * m' + 1 = j + 2 + z * m' by ring,
          (hP2 i').add_mul, f2 (j + 2) (hnd _ (by omega) (by rw [abs_lt]; omega)),
          e2 (j + 2) (hnd _ (by omega) (by rw [abs_lt]; omega))] at hd
        intro hcd
        have h0 := hcd.add_mul (-z)
        push_cast at h0
        rcases lt_trichotomy (d + -(z : ℝ) * m) (P i' (j + 1)) with h | h | h
        · exact hC.not_isCorner hP i' j _ ⟨by rw [hc]; linarith [hd.1, hx.1], h⟩ h0
        · exact hj (h ▸ h0)
        · exact hC.not_isCorner hP i' (j + 1) _
            ⟨h, by rw [show j + 1 + 1 = j + 2 by ring]; linarith [hd.2]⟩ h0
      · by_cases hprev : (m' : ℤ) ∣ l + 1 - j
        · obtain ⟨z, hz⟩ := hprev
          have el : l = j - 1 + z * m' := by linarith [mul_comm (m' : ℤ) z]
          subst el
          rw [(hP2 i').add_mul, f2 (j - 1) (hnd _ (by omega) (by rw [abs_lt]; omega)),
            e2 (j - 1) (hnd _ (by omega) (by rw [abs_lt]; omega)),
            show j - 1 + z * m' + 1 = j + z * m' by ring, (hP2 i').add_mul, f3] at hd
          intro hcd
          have h0 := hcd.add_mul (-z)
          push_cast at h0
          exact hC.not_isCorner hP i' (j - 1) _
            ⟨by linarith [hd.1], by rw [sub_add_cancel, hc]; linarith [hd.2, hy.2]⟩ h0
        · rw [f2 _ hnext, e2 _ hl,
            f2 _ (by simpa [add_sub_add_right_eq_sub] using hl), e2 _ hprev] at hd
          exact hC.not_isCorner hP i' l d hd
    · simp only [hP2def, hP1def, update_of_ne hne] at hd
      exact hC.not_isCorner hP i' l d hd
  · rw [f3, f1]
    exact hη y x hy hx hyx

/-- **Three slides move a vertex backwards through a corner.** -/
theorem slidesWithin_pass [NeZero m] [NeZero m'] (hm' : 3 ≤ m')
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hP : ∀ i, IsPlaces m m' (P i))
    (hC : HasCorners v P) {i : Fin k} {j : ℤ} (hcor : IsCorner v i (P i j))
    (hj : ¬ IsCorner v i (P i (j + 1))) {b : ℝ} (hb : b < P i j) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ b ≤ P i j - h ∧ P i (j - 1) < P i j - h ∧
      let Q := update P i (setPlace m m' (setPlace m m' (P i) j (P i j - h)) (j + 1) (P i j))
      (∀ l, IsPlaces m m' (Q l)) ∧ HasCorners v Q ∧
        SlidesWithin (cyclicNext (Fin k) m') 3 (poly v P) (poly v Q) := by
  obtain ⟨c, hc, -⟩ := id hcor
  obtain ⟨η, hη0, hη2, hη⟩ := exists_shortcut hv i c
  have hlo : P i (j - 1) < P i j := (hP i).strictMono (by omega)
  have hhi : P i j < P i (j + 1) := (hP i).strictMono (by omega)
  have hhi2 : P i (j + 1) < P i (j + 2) := (hP i).strictMono (by omega)
  obtain ⟨h, h0, hh⟩ := exists_between (show 0 < min (min η (P i (j + 1) - P i j))
    (min (P i j - P i (j - 1)) (P i j - b)) by simp [hη0, hb, hlo, hhi])
  simp only [lt_min_iff] at hh
  obtain ⟨⟨hh1, hh2⟩, hh3, hh4⟩ := hh
  refine ⟨h, h0, by linarith, by linarith, by linarith, ?_⟩
  have hnd : ¬ (m' : ℤ) ∣ (j + 1) - j := fun hd => by
    have := Int.le_of_dvd one_pos (show (m' : ℤ) ∣ 1 by simpa using hd)
    omega
  have hP1 := isPlaces_update (by omega) hP i (x := P i j - h) (by linarith) (by linarith)
  set P1 := update P i (setPlace m m' (P i) j (P i j - h)) with hP1def
  have e1 : P1 i = setPlace m m' (P i) j (P i j - h) := by simp [hP1def]
  have eQ : update P i (setPlace m m' (setPlace m m' (P i) j (P i j - h)) (j + 1) (P i j)) =
      update P1 i (setPlace m m' (P1 i) (j + 1) (P i j)) := by
    rw [e1, hP1def, update_idem]
  have hQ := isPlaces_update (by omega) hP1 i (j := j + 1) (x := P i j)
    (by rw [add_sub_cancel_right, e1, setPlace_self]; linarith)
    (by
      rw [e1, show j + 1 + 1 = j + 2 by ring, setPlace_of_not_dvd]
      · linarith
      · intro hd
        have := Int.le_of_dvd two_pos (show (m' : ℤ) ∣ 2 by simpa using hd)
        omega)
  show (∀ l, IsPlaces m m' (update P i _ l)) ∧ HasCorners v (update P i _) ∧
    SlidesWithin _ 3 _ (poly v (update P i _))
  rw [eQ]
  refine ⟨hQ, ?_, ?_⟩
  · intro l d hd
    obtain ⟨n, rfl⟩ := hC l d hd
    rcases eq_or_ne l i with rfl | hl
    · by_cases hn : (m' : ℤ) ∣ n - j
      · obtain ⟨z, hz⟩ := hn
        refine ⟨j + 1 + z * m', ?_⟩
        rw [update_self, setPlace_add_mul, show n = j + z * m' by linarith [mul_comm (m' : ℤ) z],
          (hP l).add_mul]
      · refine ⟨n, ?_⟩
        rw [update_self, setPlace_of_not_dvd, e1, setPlace_of_not_dvd hn]
        rintro ⟨z, hz⟩
        apply hj
        have := hd.add_mul (-z)
        rwa [show n = j + 1 + z * m' by linarith [mul_comm (m' : ℤ) z], (hP l).add_mul,
          show P l (j + 1) + z * m + ((-z : ℤ) : ℝ) * m = P l (j + 1) by push_cast; ring] at this
    · exact ⟨n, by rw [update_of_ne hl, hP1def, update_of_ne hl]⟩
  -- the second vertex comes near, the first goes back, the second goes into the corner
  have ha : poly (m' := m') v P (i, (j : ZMod m')) = polyCurve v i c := by rw [poly_intCast hP, hc]
  have hne : (i, (j : ZMod m')) ≠ (i, ((j + 1 : ℤ) : ZMod m')) := fun e => by
    exact hnd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (Prod.mk.inj e).2)
  set Z := update (update (poly (m' := m') v P) (i, (j : ZMod m'))
    (polyCurve v i ((c : ℝ) - h))) (i, ((j + 1 : ℤ) : ZMod m'))
    (polyCurve v i ((c : ℝ) + h)) with hZ
  have s1 : Slide (cyclicNext (Fin k) m') (poly v P)
      (poly v (update P i (setPlace m m' (P i) (j + 1) ((c : ℝ) + h)))) := by
    refine slide_setPlace (by omega) hv hP hC hj ?_ ?_
    · rw [add_sub_cancel_right]; linarith
    · rw [show j + 1 + 1 = j + 2 by ring]; linarith
  have hA := poly_update_setPlace (v := v) (m' := m') P i (j + 1) ((c : ℝ) + h)
  have s2 : Slide (cyclicNext (Fin k) m')
      (poly v (update P i (setPlace m m' (P i) (j + 1) ((c : ℝ) + h)))) Z := by
    refine ⟨(i, (j : ZMod m')), polyCurve v i ((c : ℝ) - h), ?_, fun τ hτ => ?_⟩
    · rw [hA, hZ, update_comm hne]
    · rw [hA, update_of_ne hne, ha, update_comm hne.symm]
      have e := polyCurve_sub_eq v i (n := c - 1) (x := (c : ℝ) - h) (y := (c : ℝ))
        ⟨by push_cast; linarith, by push_cast; linarith⟩
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have e' := polyCurve_sub_eq v i (n := c - 1) (x := (c : ℝ) - τ * h) (y := (c : ℝ))
        ⟨by push_cast; nlinarith [hτ.2], by push_cast; nlinarith [hτ.1]⟩
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [show (1 - τ) • polyCurve v i c + τ • polyCurve v i ((c : ℝ) - h) =
          polyCurve v i ((c : ℝ) - τ * h) by
        rw [← sub_eq_zero]
        calc _ = (polyCurve v i c - polyCurve v i ((c : ℝ) - τ * h)) -
              τ • (polyCurve v i c - polyCurve v i ((c : ℝ) - h)) := by module
          _ = 0 := by rw [e, e']; module]
      exact isEmbedded_cut hm' hv hP hC hc hj hη ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
        ⟨by linarith, by linarith⟩ (by nlinarith [hτ.1]) (by nlinarith [hτ.2]) (by linarith)
  have s3 : Slide (cyclicNext (Fin k) m') Z
      (poly v (update P1 i (setPlace m m' (P1 i) (j + 1) (P i j)))) := by
    refine ⟨(i, ((j + 1 : ℤ) : ZMod m')), polyCurve v i c, ?_, fun τ hτ => ?_⟩
    · rw [poly_update_setPlace P1, poly_update_setPlace P, hc, hZ, update_idem]
    · rw [hZ, update_self, update_idem]
      have e := polyCurve_sub_eq v i (n := c) (x := (c : ℝ)) (y := (c : ℝ) + h)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      have e' := polyCurve_sub_eq v i (n := c) (x := (c : ℝ)) (y := (c : ℝ) + (1 - τ) * h)
        ⟨le_rfl, by linarith⟩ ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
      rw [show (1 - τ) • polyCurve v i ((c : ℝ) + h) + τ • polyCurve v i c =
          polyCurve v i ((c : ℝ) + (1 - τ) * h) by
        rw [← sub_eq_zero]
        calc _ = (1 - τ) • (polyCurve v i ((c : ℝ) + h) - polyCurve v i c) -
              (polyCurve v i ((c : ℝ) + (1 - τ) * h) - polyCurve v i c) := by module
          _ = 0 := by rw [e, e']; module]
      exact isEmbedded_cut hm' hv hP hC hc hj hη ⟨by linarith, by linarith⟩
        ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩ (by nlinarith [hτ.2]) (by linarith)
        (by nlinarith [hτ.1])
  exact ((SlidesWithin.single s1).trans (.single s2)).trans (.single s3)

end LowDimensionalTopology.Tower
