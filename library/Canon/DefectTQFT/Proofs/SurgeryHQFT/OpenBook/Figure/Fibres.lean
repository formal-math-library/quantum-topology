/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Place
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Shapes

/-!
# The fibres of the projection in the model tetrahedron

In the model with its vertices reordered the fibres of the projection of a tetrahedron to the
square are the lines of the slope, and the level grows upwards along them.  The rays of the faces
of the tetrahedron are rays of the faces of the reordered model, and after straightening they run
in fibres.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.simplexPoint`, `fibrePoint`: the point of the standard
  tetrahedron at a point of the model and of the reordered model.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.rayPoint`: the point at a depth on a straightened ray.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.proj_fibrePoint_along`, `along_of_proj_eq`: the fibres.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsStraightening.slot_inward`: straightened rays.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary vertex)
open TetraSystem (inward faceWeights)
open MoveBall (solid lowerDepth upperDepth along baryRate rise IsPiecePoint)

/-! ### Points of the standard tetrahedron -/

open scoped Classical in
/-- The point of the standard tetrahedron at a point of the model, the centre outside. -/
def simplexPoint (p : ℝ × ℝ × ℝ) : stdSimplex ℝ (Fin 4) :=
  if h : bary p ∈ stdSimplex ℝ (Fin 4) then ⟨_, h⟩ else TetraSystem.centre

theorem simplexPoint_apply {p : ℝ × ℝ × ℝ} (hp : p ∈ solid) (i : Fin 4) :
    simplexPoint p i = bary p i := by
  rw [simplexPoint, dif_pos ⟨hp, DualModel.sum_bary p⟩]
  rfl

theorem simplexPoint_sum (y : stdSimplex ℝ (Fin 4)) :
    simplexPoint (∑ i, y i • vertex i) = y := by
  have e := DualModel.bary_combination _ (stdSimplex.sum_eq_one y)
  have h : bary (∑ i, y i • vertex i) ∈ stdSimplex ℝ (Fin 4) := by rw [e]; exact y.2
  rw [simplexPoint, dif_pos h]
  exact Subtype.ext e

theorem continuousOn_simplexPoint : ContinuousOn simplexPoint solid := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact DualModel.continuous_bary.continuousOn.congr fun p hp => funext (simplexPoint_apply hp)

/-- A tetrahedron of a system in the coordinates of the model. -/
theorem chart_eq_cell {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    (t : Fin T.card) (p : ℝ × ℝ × ℝ) : T.chart t p = T.cell t (simplexPoint p) := by
  unfold TetraSystem.chart simplexPoint
  split_ifs <;> rfl

variable (ρ : Equiv.Perm (Fin 4))

theorem slot_symm_slot (w : ℝ × ℝ × ℝ) : slot ρ.symm (slot ρ w) = w :=
  DualModel.bary_injective (funext fun a => by simp [bary_slot])

theorem slot_slot_symm (w : ℝ × ℝ × ℝ) : slot ρ (slot ρ.symm w) = w :=
  DualModel.bary_injective (funext fun a => by simp [bary_slot])

/-- The point of the standard tetrahedron at a point of the reordered model. -/
def fibrePoint (u : ℝ × ℝ × ℝ) : stdSimplex ℝ (Fin 4) :=
  simplexPoint (slot ρ.symm u)

theorem fibrePoint_slot (w : ℝ × ℝ × ℝ) : fibrePoint ρ (slot ρ w) = simplexPoint w := by
  rw [fibrePoint, slot_symm_slot]

variable {u : ℝ × ℝ × ℝ}

theorem fibrePoint_apply (hu : u ∈ solid) (a : Fin 4) : fibrePoint ρ u (ρ a) = bary u a := by
  rw [fibrePoint, simplexPoint_apply (slot_mem_solid ρ.symm hu), bary_slot]
  simp

theorem continuousOn_fibrePoint : ContinuousOn (fibrePoint ρ) solid :=
  continuousOn_simplexPoint.comp (contDiff_slot ρ.symm).continuous.continuousOn
    fun _ hu => slot_mem_solid ρ.symm hu

/-- The weights of the corners at a fibre point give its place on a quadrilateral. -/
theorem sum_fibrePoint_smul (P : Fin 4 → ℂ) (hu : u ∈ solid) :
    ∑ a, fibrePoint ρ u (ρ a) • P a = place P u :=
  Finset.sum_congr rfl fun a _ => by rw [fibrePoint_apply ρ hu]

variable (r : Ratios)

theorem scaled_fibrePoint (hu : u ∈ solid) (a : Fin 4) :
    scaled ρ r (fibrePoint ρ u) a = bary u a / r.coeff a := by
  rw [scaled, fibrePoint_apply ρ hu]

theorem lowWeight_fibrePoint_eq_zero_iff (hu : u ∈ solid) :
    lowWeight ρ r (fibrePoint ρ u) = 0 ↔ lowerDepth u = 0 := by
  rw [lowWeight, scaled_fibrePoint ρ r hu, scaled_fibrePoint ρ r hu, MoveBall.lowerDepth_eq]
  have := hu 0
  have := hu 2
  have h₀ := r.pos 0
  have h₂ := r.pos 2
  constructor <;> intro h
  · rcases min_choice (bary u 0 / r.coeff 0) (bary u 2 / r.coeff 2) with e | e <;>
      rw [e, div_eq_zero_iff] at h <;>
      rcases h with h | h <;> first | exact absurd h (by positivity) | simp [*]
  · rcases min_choice (bary u 0) (bary u 2) with e | e <;> rw [e] at h <;>
      have h' := (mul_eq_zero.1 h).resolve_left four_ne_zero <;> rw [h'] <;>
      simp <;> positivity

theorem highWeight_fibrePoint_eq_zero_iff (hu : u ∈ solid) :
    highWeight ρ r (fibrePoint ρ u) = 0 ↔ upperDepth u = 0 := by
  rw [highWeight, scaled_fibrePoint ρ r hu, scaled_fibrePoint ρ r hu, MoveBall.upperDepth_eq]
  have := hu 1
  have := hu 3
  have h₁ := r.pos 1
  have h₃ := r.pos 3
  constructor <;> intro h
  · rcases min_choice (bary u 1 / r.coeff 1) (bary u 3 / r.coeff 3) with e | e <;>
      rw [e, div_eq_zero_iff] at h <;>
      rcases h with h | h <;> first | exact absurd h (by positivity) | simp [*]
  · rcases min_choice (bary u 1) (bary u 3) with e | e <;> rw [e] at h <;>
      have h' := (mul_eq_zero.1 h).resolve_left four_ne_zero <;> rw [h'] <;>
      simp <;> positivity

/-- The projection is inside exactly off the common edges of the sides. -/
theorem proj_fibrePoint_mem_iff (hu : u ∈ solid) :
    proj ρ r (fibrePoint ρ u) ∈ innerSquare ↔ 0 < lowerDepth u ∨ 0 < upperDepth u := by
  obtain ⟨hA, hB⟩ := MoveBall.mem_solid_iff.1 hu
  have hl := lowWeight_nonneg ρ r (fibrePoint ρ u)
  have hh := highWeight_nonneg ρ r (fibrePoint ρ u)
  rw [proj_mem_innerSquare]
  constructor
  · intro h
    by_contra hn
    simp only [not_or, not_lt] at hn
    rw [(lowWeight_fibrePoint_eq_zero_iff ρ r hu).2 (le_antisymm hn.1 hA),
      (highWeight_fibrePoint_eq_zero_iff ρ r hu).2 (le_antisymm hn.2 hB)] at h
    linarith
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg
        (hl.lt_of_ne' fun e => h.ne' ((lowWeight_fibrePoint_eq_zero_iff ρ r hu).1 e)) hh
    · exact add_pos_of_nonneg_of_pos hl
        (hh.lt_of_ne' fun e => h.ne' ((highWeight_fibrePoint_eq_zero_iff ρ r hu).1 e))

/-! ### The fibres -/

/-- The rates of the coordinates along the slope. -/
theorem baryRate_slope (a : Fin 4) : baryRate a ((slope r).1, (slope r).2, 1) =
    bif DualModel.isUpper a then -(r.coeff a / 2) else r.coeff a / 2 := by
  have := r.sum₀
  have := r.sum₁
  fin_cases a <;> simp [baryRate, bary, slope, DualModel.isUpper] <;> linarith

theorem baryRate_slope_ne_zero (a : Fin 4) :
    baryRate a ((slope r).1, (slope r).2, 1) ≠ 0 := by
  rw [baryRate_slope]
  cases DualModel.isUpper a <;> simp [(r.pos a).ne']

theorem rise_slope (a : Fin 4) : rise (slope r) a =
    bif DualModel.isUpper a then -(1 / (2 * r.coeff a)) else 1 / (2 * r.coeff a) := by
  rw [rise, baryRate_slope]
  have := (r.pos a).ne'
  cases DualModel.isUpper a <;> simp <;> ring

theorem bary_along (u : ℝ × ℝ × ℝ) (t : ℝ) (a : Fin 4) : bary (along (slope r) u t) a =
    bary u a + t * baryRate a ((slope r).1, (slope r).2, 1) :=
  MoveBall.bary_add_smul a u _ t

/-- **The lines of the slope are in fibres.** -/
theorem proj_fibrePoint_along (hu : u ∈ solid) {t : ℝ} (hu' : along (slope r) u t ∈ solid) :
    proj ρ r (fibrePoint ρ (along (slope r) u t)) = proj ρ r (fibrePoint ρ u) := by
  have h := fun a => (r.pos a).ne'
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [proj, scaled_fibrePoint ρ r hu, scaled_fibrePoint ρ r hu', bary_along,
      baryRate_slope, DualModel.isUpper] <;>
    refine congrArg _ ?_ <;>
    simp <;> field_simp [h 0, h 1, h 2, h 3] <;> ring

/-- **A fibre is one line.** -/
theorem along_of_proj_eq {u' : ℝ × ℝ × ℝ} (hu : u ∈ solid) (hu' : u' ∈ solid)
    (h : proj ρ r (fibrePoint ρ u') = proj ρ r (fibrePoint ρ u)) :
    along (slope r) u (u'.2.2 - u.2.2) = u' := by
  have e := congrArg Subtype.val h
  simp only [proj, Prod.mk.injEq, scaled_fibrePoint ρ r hu, scaled_fibrePoint ρ r hu'] at e
  have e₁ := sided_injective (r.pos 1) (r.pos 3) e.1
  have e₂ := sided_injective (r.pos 2) (r.pos 0) e.2
  have h₀ := r.sum₀
  have h₁ := r.sum₁
  set D : Fin 4 → ℝ := fun a => bary u' a - bary u a
  have d₂ : D 2 * r.coeff 0 = D 0 * r.coeff 2 := by
    rw [div_sub_div _ _ (r.pos 2).ne' (r.pos 0).ne',
      div_sub_div _ _ (r.pos 2).ne' (r.pos 0).ne', div_left_inj' (mul_pos (r.pos 2) (r.pos 0)).ne']
      at e₂
    simp only [D]
    linear_combination e₂
  have d₁ : D 1 * r.coeff 3 = D 3 * r.coeff 1 := by
    rw [div_sub_div _ _ (r.pos 1).ne' (r.pos 3).ne',
      div_sub_div _ _ (r.pos 1).ne' (r.pos 3).ne', div_left_inj' (mul_pos (r.pos 1) (r.pos 3)).ne']
      at e₁
    simp only [D]
    linear_combination e₁
  have hsum := (DualModel.sum_bary u').trans (DualModel.sum_bary u).symm
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  have hz : u'.2.2 - u.2.2 = 2 * (D 0 + D 2) := by simp [D, bary]; ring
  refine DualModel.bary_injective (funext fun a => ?_)
  rw [bary_along, baryRate_slope, hz]
  fin_cases a <;> simp [DualModel.isUpper] <;> simp only [D] at d₁ d₂ ⊢
  · linear_combination d₂ + (bary u' 0 - bary u 0) * h₀
  · linear_combination (-1 : ℝ) * r.coeff 1 * hsum - d₁ + (bary u' 1 - bary u 1) * h₁
  · linear_combination -d₂ + (bary u' 2 - bary u 2) * h₀
  · linear_combination (-1 : ℝ) * r.coeff 3 * hsum + d₁ + (bary u' 3 - bary u 3) * h₁

/-- **A higher level in a fibre is further along the slope.** -/
theorem exists_along_of_level_lt {y y' : stdSimplex ℝ (Fin 4)} (hy : proj ρ r y ∈ innerSquare)
    (h : proj ρ r y' = proj ρ r y) (hl : level ρ y < level ρ y') :
    ∃ t > 0, along (slope r) (slot ρ (∑ i, y i • vertex i)) t =
      slot ρ (∑ i, y' i • vertex i) := by
  set u := slot ρ (∑ i, y i • vertex i) with hu
  set u' := slot ρ (∑ i, y' i • vertex i) with hu'
  have hb : ∀ z : stdSimplex ℝ (Fin 4), ∀ a,
      bary (slot ρ (∑ i, z i • vertex i)) a = z (ρ a) := fun z a => by
    rw [bary_slot, DualModel.bary_combination _ (stdSimplex.sum_eq_one z)]
  have hs : u ∈ solid := fun a => (hb y a).symm ▸ stdSimplex.zero_le y _
  have hs' : u' ∈ solid := fun a => (hb y' a).symm ▸ stdSimplex.zero_le y' _
  have he := along_of_proj_eq ρ r hs hs' (by
    simp only [u, u', fibrePoint_slot, simplexPoint_sum, h])
  refine ⟨_, not_le.1 fun ht => ?_, he⟩
  rcases ht.eq_or_lt with ht | ht
  · rw [ht, MoveBall.along_zero] at he
    have : y = y' := stdSimplex.ext (funext fun i => by
      obtain ⟨a, rfl⟩ := ρ.surjective i
      rw [← hb y, ← hb y', ← hu, ← hu', he])
    exact hl.ne (by rw [this])
  have hc : ∀ a, y' (ρ a) = y (ρ a) +
      (u'.2.2 - u.2.2) * baryRate a ((slope r).1, (slope r).2, 1) := fun a => by
    rw [← hb y, ← hb y', ← hu, ← hu', ← bary_along, he]
  have hL : lowLevel ρ y' < lowLevel ρ y := by
    refine harmonic_lt (stdSimplex.zero_le y' _) (stdSimplex.zero_le y' _) ?_ ?_ <;>
      rw [hc, baryRate_slope] <;> simp [DualModel.isUpper] <;>
      nlinarith [r.pos 0, r.pos 2]
  have hH : highLevel ρ y < highLevel ρ y' := by
    refine harmonic_lt (stdSimplex.zero_le y _) (stdSimplex.zero_le y _) ?_ ?_ <;>
      rw [hc, baryRate_slope] <;> simp [DualModel.isUpper] <;>
      nlinarith [r.pos 1, r.pos 3]
  rw [level, level, div_lt_div_iff₀ (levels_pos ρ r y hy) (levels_pos ρ r y' (h ▸ hy))] at hl
  nlinarith [lowLevel_nonneg ρ y', highLevel_nonneg ρ y]

/-! ### Rays and pieces in the reordered model -/

/-- The rays of a face are those of a face of the reordered model. -/
theorem exists_slot_inward (j : Fin 4) (u v : ℝ) : ∃ u' v',
    |u'| ≤ |u| + |v| ∧ |v'| ≤ |u| + |v| ∧
      ∀ s, slot ρ (inward j u v s) = inward (ρ.symm j) u' v' s := by
  have hne : ∀ m, ∃ m', j.succAbove m' = ρ ((ρ.symm j).succAbove m) := fun m =>
    Fin.exists_succAbove_eq fun h => Fin.succAbove_ne (ρ.symm j) m
      (ρ.injective (h.trans (ρ.apply_symm_apply j).symm))
  choose π hπ using hne
  have hinj : Function.Injective π := fun m m' h => Fin.succAbove_right_injective
    (ρ.injective ((hπ m).symm.trans ((congrArg _ h).trans (hπ m'))))
  have hsum := (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)).sum_comp
    (faceWeights u v)
  simp only [Equiv.ofBijective_apply, Fin.sum_univ_three] at hsum
  have hb : ∀ m, |faceWeights u v m - 1 / 3| ≤ |u| + |v| := fun m => by
    have := le_abs_self u
    have := neg_abs_le u
    have := le_abs_self v
    have := neg_abs_le v
    rw [abs_le]
    fin_cases m <;> simp [faceWeights] <;> constructor <;> linarith [abs_nonneg u, abs_nonneg v]
  refine ⟨_, _, hb (π 0), hb (π 1), fun s => DualModel.bary_injective (funext fun i => ?_)⟩
  rw [bary_slot, TetraSystem.bary_inward j (u, v, s),
    TetraSystem.bary_inward (ρ.symm j) (_, _, s)]
  rcases Fin.eq_self_or_eq_succAbove (ρ.symm j) i with rfl | ⟨m, rfl⟩
  · simp
  · simp only [← hπ, Fin.insertNth_apply_succAbove]
    fin_cases m <;> simp [faceWeights] at hsum ⊢
    linarith

theorem isPiecePoint_slot {w : ℝ × ℝ × ℝ} (h : IsPiecePoint w) : IsPiecePoint (slot ρ w) := by
  simp only [IsPiecePoint, bary_slot]
  rcases h with ⟨h₁, h₂⟩ | ⟨j, h₀, hj, h'⟩
  · exact Or.inl ⟨fun i => h₁ _, fun i k hik => h₂ _ _ (ρ.injective.ne hik)⟩
  · refine Or.inr ⟨ρ.symm j, by simpa using h₀, by simpa using hj, fun i hi => ?_⟩
    simpa using h' (ρ i) fun e => hi (by simp [← e])

/-- The point at the depth `x.2.2` on the straightened ray of the face opposite `j`. -/
def rayPoint (j : Fin 4) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  along (slope r) (slot ρ (inward j x.1 x.2.1 0)) (x.2.2 * rise (slope r) (ρ.symm j))

theorem contDiff_rayPoint (j : Fin 4) : ContDiff ℝ ∞ (rayPoint ρ r j) := by
  have := contDiff_slot ρ
  unfold rayPoint along inward
  fun_prop

theorem bary_rayPoint_self (j : Fin 4) (x : ℝ × ℝ × ℝ) :
    bary (rayPoint ρ r j x) (ρ.symm j) = x.2.2 / 4 := by
  rw [rayPoint, bary_along, bary_slot]
  simp only [ρ.apply_symm_apply, TetraSystem.bary_inward j (x.1, x.2.1, 0),
    Fin.insertNth_apply_same, rise]
  have := baryRate_slope_ne_zero r (ρ.symm j)
  field_simp
  ring

/-- **A straightened ray runs in a fibre.** -/
theorem IsStraightening.slot_inward {δ : ℝ} {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hS : IsStraightening (slope r) δ S) (j : Fin 4) {x : ℝ × ℝ × ℝ}
    (hx : |x.1| + |x.2.1| ≤ δ) (h₀ : 0 ≤ x.2.2) (h₁ : x.2.2 ≤ δ) :
    S (slot ρ (inward j x.1 x.2.1 x.2.2)) = rayPoint ρ r j x := by
  obtain ⟨u, v, hu, hv, h⟩ := exists_slot_inward ρ j x.1 x.2.1
  rw [h, hS.ray _ _ _ _ (hu.trans hx) (hv.trans hx) h₀ h₁, rayPoint, h, along]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
