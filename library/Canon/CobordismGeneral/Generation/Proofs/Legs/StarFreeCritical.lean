import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScale
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# Free critical points across an axis

The rescaled function across an axis is concave in the coordinates before it and convex in those
after it.  So at each scale a free critical point is determined by its axis coordinate and its
rows, its value is not positive, negative if a row is not zero, and falls along the rays of the
rows.  Free critical points move continuously with the axis coordinate, the rows, the parameter
and the scale.

## Main results

* `CobordismGeneral.Generation.IsFreeCritical.eq`: uniqueness.
* `CobordismGeneral.Generation.IsFreeCritical.le_of_rowPart_eq_smul`: the bound along rays.
* `CobordismGeneral.Generation.IsFreeCritical.eventually_exists`: existence nearby.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open CobordismLow.DimensionTwo (zoom fibreDeriv_zoom_zero)
open scoped ContDiff Topology

noncomputable section

-- The second derivatives are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j : ℕ} {p : Fin (j + 2)}

/-- The coordinates before the axis which have a row are those the rows see. -/
theorem rowPart_eq_iff {u v : Coord (j + 2)} :
    rowPart p u = rowPart p v ↔ ∀ i, i < p → (p : ℕ) ≤ (i : ℕ) + j → u i = v i := by
  refine ⟨fun e i hi hi' ↦ ?_, fun e ↦ funext fun r ↦ ?_⟩
  · have hp := p.isLt
    have hlt := Fin.lt_def.1 hi
    have h := congrFun e (⟨(i : ℕ) + j - p, by omega⟩ : Fin (j + 2))
    rw [rowPart_apply p (show (i : ℕ) + j - p < j by omega)
      (show j ≤ (i : ℕ) + j - p + p by omega), rowPart_apply p
      (show (i : ℕ) + j - p < j by omega) (show j ≤ (i : ℕ) + j - p + p by omega)] at h
    have hi₀ : (⟨(i : ℕ) + j - p + p - j, by omega⟩ : Fin (j + 2)) = i :=
      Fin.ext (show (i : ℕ) + j - p + p - j = i by omega)
    rwa [hi₀] at h
  · by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
    · rw [rowPart_apply p hr.1 hr.2, rowPart_apply p hr.1 hr.2]
      refine e _ (Fin.lt_def.2 ?_) ?_
      · change (r : ℕ) + p - j < p
        omega
      · change (p : ℕ) ≤ (r : ℕ) + p - j + j
        omega
    · rw [rowPart_of_not p hr, rowPart_of_not p hr]

/-- A vector after the axis has no rows. -/
theorem rowPart_eq_zero_of_after {v : Coord (j + 2)} (hv : ∀ i, i < p → v i = 0) :
    rowPart p v = 0 :=
  (rowPart_congr p (v := 0) hv).trans (map_zero _)

variable {P : Type} [TopologicalSpace P] {F : Coord (j + 2) × P → ℝ}

section Fold

variable (hF : IsSmoothAlongFibres F univ) (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
include hF hA

/-- A point of the axis is free critical. -/
theorem isFreeCritical_single (X : ℝ) (s : P) (l : ℝ) :
    IsFreeCritical p F (Pi.single p X) s l := fun v _ _ ↦ by
  rw [fibreDeriv_axisZoom_single p hF hA]
  rfl

variable {u u' : Coord (j + 2)} {s : P} {l : ℝ}

/-- **A free critical point is determined** by its axis coordinate and its rows. -/
theorem IsFreeCritical.eq (h : IsFreeCritical p F u s l) (h' : IsFreeCritical p F u' s l)
    (hp : u p = u' p) (hrow : rowPart p u = rowPart p u') : u = u' := by
  set d := u' - u with hd
  have hdp : d p = 0 := by simp [hd, hp]
  set a : Coord (j + 2) := fun i ↦ if i < p then d i else 0
  set b : Coord (j + 2) := fun i ↦ if p < i then d i else 0
  have ha : a p = 0 := by simp [a]
  have hb : b p = 0 := by simp [b]
  have ha' : rowPart p a = 0 := by
    rw [rowPart_congr p (v := d) fun i hi ↦ if_pos hi, hd, map_sub, hrow, sub_self]
  have hb' : rowPart p b = 0 := rowPart_eq_zero_of_after fun i hi ↦ if_neg hi.not_gt
  have hsum : u + (a + b) = u' := by
    rw [show a + b = d from before_add_after hdp, hd, add_sub_cancel]
  set f := fun e ↦ zoom (axisSlice p F) (e, (u p, s), l) with hf
  obtain ⟨h₁, h₂⟩ := eq_zero_of_saddle (contDiff_zoom_axisSlice p hF (u p) s l)
    (c := u) (u := a) (w := b)
    (fun h₀ y ↦ by
      rw [fderiv_fderiv_zoom_axisSlice p hF hA, axisCross_eq_self p ha]
      exact (hA s).neg _ a h₀ fun i hi ↦ by simp [a, hi.not_gt])
    (fun h₀ y ↦ by
      rw [fderiv_fderiv_zoom_axisSlice p hF hA, axisCross_eq_self p hb]
      exact (hA s).pos _ b h₀ fun i hi ↦ by simp [b, hi.not_gt])
    ((fibreDeriv_axisZoom_cross p hF u s l ha).symm.trans (h a ha ha'))
    ((fibreDeriv_axisZoom_cross p hF u s l hb).symm.trans (h b hb hb'))
    (by
      rw [hsum, hp]
      exact (fibreDeriv_axisZoom_cross p hF u' s l ha).symm.trans (h' a ha ha'))
    (by
      rw [hsum, hp]
      exact (fibreDeriv_axisZoom_cross p hF u' s l hb).symm.trans (h' b hb hb'))
  rw [← hsum, h₁, h₂, add_zero, add_zero]

/-- A free critical point lies below the point before the axis. -/
theorem IsFreeCritical.le_before (h : IsFreeCritical p F u s l) :
    axisZoom p F (u, s, l) ≤ axisZoom p F (fun i ↦ if p < i then 0 else u i, s, l) := by
  have hd : ∀ i, i ≤ p → ((fun i ↦ if p < i then 0 else u i) - u) i = 0 := fun i hi ↦ by
    simp [hi.not_gt]
  have := tangent_le_axisZoom p hF hA s l hd
  rwa [h _ (hd p le_rfl) (rowPart_eq_zero_of_after fun i hi ↦ hd i hi.le), add_zero] at this

/-- The value at a free critical point is not positive. -/
theorem IsFreeCritical.nonpos (h : IsFreeCritical p F u s l) : axisZoom p F (u, s, l) ≤ 0 :=
  (h.le_before hF hA).trans (axisZoom_nonpos p hF hA fun i hi ↦ by simp [hi])

/-- The value at a free critical point with a row which is not zero is negative. -/
theorem IsFreeCritical.neg (h : IsFreeCritical p F u s l) (hne : rowPart p u ≠ 0) :
    axisZoom p F (u, s, l) < 0 := by
  refine (h.le_before hF hA).trans_lt (axisZoom_neg p hF hA (fun i hi ↦ by simp [hi]) fun e ↦ ?_)
  refine hne ((rowPart_congr p fun i hi ↦ ?_).trans (map_zero (rowPart p)))
  simpa [axisCross_apply, hi.not_gt, hi.ne] using congrFun e i

/-- **The values fall along the rays of the rows.** -/
theorem IsFreeCritical.le_of_rowPart_eq_smul {θ : ℝ} (h : IsFreeCritical p F u s l)
    (h' : IsFreeCritical p F u' s l) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hp : u p = u' p)
    (hrow : rowPart p u' = θ • rowPart p u) :
    axisZoom p F (u, s, l) ≤ axisZoom p F (u', s, l) := by
  set v : Coord (j + 2) := fun i ↦ if p < i then u' i else u i
  set w : Coord (j + 2) := fun i ↦ if p < i then u' i else if i = p then u i else θ * u i
  set w₀ : Coord (j + 2) := fun i ↦ if p < i then u' i else if i = p then u i else 0
  -- from the point to the one with the other coordinates after the axis
  have hv : ∀ i, i ≤ p → (v - u) i = 0 := fun i hi ↦ by simp [v, hi.not_gt]
  have h₁ := tangent_le_axisZoom p hF hA s l hv
  rw [h _ (hv p le_rfl) (rowPart_eq_zero_of_after fun i hi ↦ hv i hi.le), add_zero] at h₁
  -- along the ray
  have hb : ∀ x : Coord (j + 2), (∀ i, p ≤ i → x i = w i) → ∀ i, p ≤ i → (x - w) i = 0 :=
    fun x hx i hi ↦ by rw [Pi.sub_apply, hx i hi, sub_self]
  have hvw : ∀ i, p ≤ i → v i = w i := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi <;> simp [v, w, *]
  have hw₀w : ∀ i, p ≤ i → w₀ i = w i := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi <;> simp [w₀, w, *]
  have hv' := axisZoom_le_tangent p hF hA s l (hb v hvw)
  have hw₀ := axisZoom_le_tangent p hF hA s l (hb w₀ hw₀w)
  have hcomb : θ • (v - w) + (1 - θ) • (w₀ - w) = 0 := by
    ext i
    by_cases h₁ : p < i
    · simp [v, w, w₀, h₁]
    by_cases h₂ : i = p
    · subst h₂
      simp [v, w, w₀]
    · simp [v, w, w₀, h₁, h₂]
      ring
  have hlin : θ * fibreDeriv (axisZoom p F) (w, s, l) (v - w) +
      (1 - θ) * fibreDeriv (axisZoom p F) (w, s, l) (w₀ - w) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hcomb, map_zero]
  have hnn : 0 ≤ axisZoom p F (w₀, s, l) := by
    have hd : ∀ i, i ≤ p → (w₀ - (Pi.single p (u p) : Coord (j + 2))) i = 0 := fun i hi ↦ by
      rcases hi.eq_or_lt with rfl | hi
      · simp [w₀]
      · simp [w₀, hi.not_gt, hi.ne]
    have := tangent_le_axisZoom p hF hA s l hd
    rwa [axisZoom_single p hF, fibreDeriv_axisZoom_single p hF hA, zero_apply, add_zero] at this
  -- to the other point
  have hw : ∀ i, p ≤ i → (w - u') i = 0 := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi
    · simp [w, hp]
    · simp [w, hi]
  have hwr : rowPart p (w - u') = 0 := by
    rw [map_sub, hrow, ← map_smul, sub_eq_zero]
    exact rowPart_congr p fun i hi ↦ by simp [w, hi.not_gt, hi.ne]
  have h₂ := axisZoom_le_tangent p hF hA s l hw
  rw [h' _ (hw p le_rfl) hwr, add_zero] at h₂
  have h₃ : axisZoom p F (u, s, l) ≤ θ * axisZoom p F (u, s, l) :=
    le_mul_of_le_one_left (h.nonpos hF hA) hθ₁
  nlinarith [mul_le_mul_of_nonneg_left hv' hθ₀, mul_le_mul_of_nonneg_left hw₀ (sub_nonneg.2 hθ₁),
    mul_le_mul_of_nonneg_left h₁ hθ₀, mul_nonneg (sub_nonneg.2 hθ₁) hnn]

end Fold

variable (p) in
/-- The coordinates with a time from the first vector, the others from the covector. -/
def freeMap : Coord (j + 2) × (Coord (j + 2) →L[ℝ] ℝ) →L[ℝ] Coord (j + 2) :=
  ContinuousLinearMap.pi fun i ↦
    if i = p ∨ (i < p ∧ (p : ℕ) ≤ (i : ℕ) + j) then
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    else (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Its coordinates. -/
theorem freeMap_apply (z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] ℝ)) (i : Fin (j + 2)) :
    freeMap p z i =
      if i = p ∨ (i < p ∧ (p : ℕ) ≤ (i : ℕ) + j) then z.1 i else z.2 (Pi.single i 1) := by
  simp only [freeMap, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- It sees the axis coordinate, the rows and the covector on the other coordinates. -/
theorem freeMap_eq_iff {z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] ℝ)} {y : Coord (j + 2)} :
    freeMap p z = freeMap p (y, 0) ↔ z.1 p = y p ∧ rowPart p z.1 = rowPart p y ∧
      ∀ v, v p = 0 → rowPart p v = 0 → z.2 v = 0 := by
  refine ⟨fun e ↦ ?_, fun ⟨hp, hrow, hfree⟩ ↦ funext fun i ↦ ?_⟩
  · have he : ∀ i, freeMap p z i = freeMap p (y, 0) i := congrFun e
    simp only [freeMap_apply] at he
    refine ⟨by simpa using he p, rowPart_eq_iff.2 fun i hi hi' ↦ by
      simpa [hi, hi'] using he i, fun v hv hv' ↦ ?_⟩
    rw [pi_eq_sum_univ' v, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = p ∨ (i < p ∧ (p : ℕ) ≤ (i : ℕ) + j)
    · rcases hi with rfl | hi
      · simp [hv]
      · have := rowPart_eq_iff.1 (hv'.trans (map_zero (rowPart p)).symm) i hi.1 hi.2
        simp [this]
    · have := he i
      rw [if_neg hi, if_neg hi] at this
      simp [this]
  · rw [freeMap_apply, freeMap_apply]
    split_ifs with hi
    · rcases hi with rfl | hi
      exacts [hp, rowPart_eq_iff.1 hrow i hi.1 hi.2]
    · rw [not_or] at hi
      refine (hfree _ (Pi.single_eq_of_ne (Ne.symm hi.1) _) ?_).trans rfl
      refine (rowPart_eq_iff (v := 0)).2 (fun i' h h' ↦ Pi.single_eq_of_ne ?_ _) |>.trans
        (map_zero _)
      rintro rfl
      exact hi.2 ⟨h, h'⟩

variable (p F) in
/-- The axis coordinate, the rows and the derivatives in the other directions. -/
def freeCoords (q : Coord (j + 2) × P × ℝ) : Coord (j + 2) :=
  freeMap p (q.1, fibreDeriv (axisZoom p F) q)

section Exists

variable (hF : IsSmoothAlongFibres F univ)
include hF

/-- They are smooth along fibres. -/
theorem isSmoothAlongFibres_freeCoords : IsSmoothAlongFibres (freeCoords p F) univ :=
  (((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk
    ((isSmoothAlongFibres_axisZoom p hF).fibreDeriv isOpen_univ)).comp_left (freeMap p)).congr
      isOpen_univ fun _ _ ↦ rfl

variable (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p) {u : Coord (j + 2)} {s : P} {l : ℝ}
include hA

/-- Their derivatives are injective. -/
theorem injective_fibreDeriv_freeCoords :
    Injective (fibreDeriv (freeCoords p F) (u, s, l)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hZ₁ := (isSmoothAlongFibres_axisZoom p hF).fibreDeriv isOpen_univ
  have hd : HasFDerivAt (fun x ↦ freeCoords p F (x, s, l))
      ((freeMap p).comp ((ContinuousLinearMap.id ℝ _).prod
        (fibreDeriv (fibreDeriv (axisZoom p F)) (u, s, l)))) u :=
    (freeMap p).hasFDerivAt.comp u ((hasFDerivAt_id u).prodMk
      (hZ₁.hasFDerivAt (q := (u, s, l)) trivial))
  have e : freeMap p (v, fibreDeriv (fibreDeriv (axisZoom p F)) (u, s, l) v) =
      freeMap p ((0 : Coord (j + 2)), 0) := by
    rw [show fibreDeriv (freeCoords p F) (u, s, l) = _ from hd.fderiv] at hv
    exact hv.trans (map_zero _).symm
  obtain ⟨hvp, hvr, hfree⟩ := freeMap_eq_iff.1 e
  simp only [Pi.zero_apply, map_zero] at hvp hvr hfree
  set a : Coord (j + 2) := fun i ↦ if i < p then v i else 0
  set b : Coord (j + 2) := fun i ↦ if p < i then v i else 0
  have hab : a + b = v := before_add_after hvp
  have ha : a p = 0 := by simp [a]
  have hb : b p = 0 := by simp [b]
  have hw : (b - a) p = 0 := by simp [ha, hb]
  have hwr : rowPart p (b - a) = 0 := by
    rw [map_sub, rowPart_congr p (u := a) (v := v) fun i hi ↦ if_pos hi, hvr, sub_zero]
    exact rowPart_eq_zero_of_after fun i hi ↦ if_neg hi.not_gt
  set f := fun e ↦ zoom (axisSlice p F) (e, (u p, s), l) with hf
  have hf2 : ContDiff ℝ 2 f := contDiff_zoom_axisSlice p hF (u p) s l
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  have h₁ := (ContinuousLinearMap.apply ℝ ℝ (b - a)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hZ₁.hasFDerivAt (q := (u, s, l)) trivial).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
  have h₂ := (ContinuousLinearMap.apply ℝ ℝ (b - a)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hf2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero u).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
  have h := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [comp_apply, ContinuousLinearMap.apply_apply]
    rw [fibreDeriv_axisZoom_cross p hF _ s l hw]
    simp [hvp, f, fibreDeriv]))
  simp only [ContinuousLinearMap.apply_apply] at h
  rw [hfree _ hw hwr, ← hab] at h
  have hs := (hf2.contDiffAt (x := u)).isSymmSndFDerivAt (by simp) a b
  simp only [map_add, map_sub, add_apply] at h
  rw [hs] at h
  have hna : a ≠ 0 → fderiv ℝ (fderiv ℝ f) u a a < 0 := fun h₀ ↦ by
    rw [fderiv_fderiv_zoom_axisSlice p hF hA, axisCross_eq_self p ha]
    exact (hA s).neg _ a h₀ fun i hi ↦ by simp [a, hi.not_gt]
  have hpb : b ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) u b b := fun h₀ ↦ by
    rw [fderiv_fderiv_zoom_axisSlice p hF hA, axisCross_eq_self p hb]
    exact (hA s).pos _ b h₀ fun i hi ↦ by simp [b, hi.not_gt]
  rcases eq_or_ne a 0 with ha₀ | ha₀ <;> rcases eq_or_ne b 0 with hb₀ | hb₀
  · rw [← hab, ha₀, hb₀, add_zero]
  · simp [ha₀] at h
    linarith [hpb hb₀]
  · simp [hb₀] at h
    linarith [hna ha₀]
  · linarith [hpb hb₀, hna ha₀]

/-- **Free critical points move continuously** with the axis coordinate, the rows, the parameter
and the scale. -/
theorem IsFreeCritical.eventually_exists (h : IsFreeCritical p F u s l) {e : Coord (j + 2)}
    (he : rowPart p u = rowPart p e) {O : Set (Coord (j + 2) × P × ℝ)} (hO : O ∈ 𝓝 (u, s, l)) :
    ∀ᶠ z : ℝ × Coord (j + 2) × P × ℝ in 𝓝 (u p, e, s, l), ∃ x, (x, z.2.2.1, z.2.2.2) ∈ O ∧
      x p = z.1 ∧ rowPart p x = rowPart p z.2.1 ∧ IsFreeCritical p F x z.2.2.1 z.2.2.2 := by
  have hinj := injective_fibreDeriv_freeCoords hF hA (u := u) (s := s) (l := l)
  obtain ⟨G, hG, -, hGeq, -⟩ :=
    (isSmoothAlongFibres_freeCoords hF).exists_openPartialHomeomorph isOpen_univ
      (q := (u, s, l)) trivial (LinearEquiv.ofBijective
        (fibreDeriv (freeCoords p F) (u, s, l)).toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv rfl
  let g : ℝ × Coord (j + 2) × P × ℝ → Coord (j + 2) × P × ℝ := fun z ↦
    (freeMap p (Pi.single p z.1 + axisCross p z.2.1, 0), z.2.2)
  have hg : Continuous g := by
    refine ((freeMap p).continuous.comp (Continuous.prodMk ?_ continuous_const)).prodMk
      (continuous_snd.comp continuous_snd)
    exact ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp continuous_fst).add
      ((axisCross p).continuous.comp (continuous_fst.comp continuous_snd))
  have hy : ∀ (X : ℝ) (x : Coord (j + 2)),
      ((Pi.single p X : Coord (j + 2)) + axisCross p x) p = X ∧
        rowPart p (Pi.single p X + axisCross p x) = rowPart p x := fun X x ↦
    ⟨by simp, rowPart_congr p fun i hi ↦ by simp [axisCross_apply, hi.ne]⟩
  have hbase : G (u, s, l) = g (u p, e, s, l) := by
    rw [hGeq _ hG]
    refine Prod.ext (freeMap_eq_iff.2 ⟨?_, ?_, h⟩) rfl
    · exact (hy _ _).1.symm
    · exact he.trans (hy _ _).2.symm
  have hnhds : G '' (interior O ∩ G.source) ∈ 𝓝 (g (u p, e, s, l)) := hbase ▸
    G.image_mem_nhds hG (inter_mem (interior_mem_nhds.2 hO) (G.open_source.mem_nhds hG))
  filter_upwards [hg.continuousAt.preimage_mem_nhds hnhds] with z hz
  obtain ⟨⟨x, t, l'⟩, ⟨hxO, hxs⟩, hx⟩ := hz
  rw [hGeq _ hxs] at hx
  obtain ⟨hx₁, hx₂⟩ := Prod.ext_iff.1 hx
  simp only [g] at hx₁ hx₂
  obtain ⟨hp, hrow, hfree⟩ := freeMap_eq_iff.1 hx₁
  rw [← hx₂]
  exact ⟨x, interior_subset hxO, hp.trans (hy _ _).1, hrow.trans (hy _ _).2, hfree⟩

end Exists

end CobordismGeneral.Generation
