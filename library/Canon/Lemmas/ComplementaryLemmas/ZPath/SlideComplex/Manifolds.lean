/-
The descending and the ascending manifolds of a family of planar fields.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.LinearEquation
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Field
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The descending and the ascending manifolds

We compute the descending and the ascending manifolds of the saddles `p = (0, 0)` and `q = (1, 0)`
and of the minima `(1, 1)` and `(1, -1)`. Over each `b`, with `x` and `y` for the coordinates:

* the descending manifold of `p` is `downP = 0`, `x < 1`, `x² y² < 1`;
* the ascending manifold of `p` lies in the line `x = 0`;
* the descending manifold of `q` is `x = 1`, `-1 < y < 1`;
* the ascending manifold of `q` is `upQ = 0`, `0 < x`, `x² y² < 1`;
* the ascending manifold of `(1, τ)` contains the region `0 < x ≤ 1`, `x² y² < 1`, `0 < τ upQ`.

Here the first and the fourth are shown for `0 < x < 1`.
-/

open Set Filter Bundle
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot)

/-- The curve `w` runs along the field over `b` at the times in `U`. -/
def Along (b : ℝ) (U : Set ℝ) (w : ℝ → Fin 2 → ℝ) : Prop :=
  ∃ C : ℝ → ℝ, ContinuousOn C U ∧ (∀ t ∈ U, 0 < C t) ∧
    ∀ t ∈ U, HasDerivAt w (C t • vel b (w t)) t

section Ends

variable {b : ℝ} {U : Set ℝ} {w : ℝ → Fin 2 → ℝ} {l : Filter ℝ} [l.NeBot] {e : Fin 2 → ℝ}
  {J R : (Fin 2 → ℝ) → ℝ}

/-- A function that decays along the field vanishes on a curve if it vanishes at the left end. -/
theorem Along.left (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected)
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Iic t) (hlim : Tendsto w l (𝓝 e))
    (hJ : ∀ t ∈ U, ∀ c, HasDerivAt w (c • vel b (w t)) t →
      HasDerivAt (fun t ↦ J (w t)) (-(c * R (w t) * J (w t))) t)
    (cJ : Continuous J) (cR : Continuous R) (hJe : J e = 0) (hRe : 0 < R e) :
    ∀ t ∈ U, J (w t) = 0 := by
  obtain ⟨C, hC, hC0, hw⟩ := h
  have hcw : ContinuousOn w U := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  refine eq_zero_of_tendsto_left hU hU' (fun t ht ↦ hJ t ht _ (hw t ht))
    (hC.mul (cR.comp_continuousOn hcw)) hl ?_ (hJe ▸ (cJ.tendsto _).comp hlim)
  obtain ⟨t, ht⟩ := hl.ex_mem
  filter_upwards [((cR.tendsto _).comp hlim).eventually_const_lt hRe, hl.mem_of_mem ht]
    with s hs hs' using (mul_pos (hC0 s hs'.1) hs).le

/-- A function that grows along the field vanishes on a curve if it vanishes at the right end. -/
theorem Along.right (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected)
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Ici t) (hlim : Tendsto w l (𝓝 e))
    (hJ : ∀ t ∈ U, ∀ c, HasDerivAt w (c • vel b (w t)) t →
      HasDerivAt (fun t ↦ J (w t)) (c * R (w t) * J (w t)) t)
    (cJ : Continuous J) (cR : Continuous R) (hJe : J e = 0) (hRe : 0 < R e) :
    ∀ t ∈ U, J (w t) = 0 := by
  obtain ⟨C, hC, hC0, hw⟩ := h
  have hcw : ContinuousOn w U := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  refine eq_zero_of_tendsto_right hU hU' (fun t ht ↦ hJ t ht _ (hw t ht))
    (hC.mul (cR.comp_continuousOn hcw)) hl ?_ (hJe ▸ (cJ.tendsto _).comp hlim)
  obtain ⟨t, ht⟩ := hl.ex_mem
  filter_upwards [((cR.tendsto _).comp hlim).eventually_const_lt hRe, hl.mem_of_mem ht]
    with s hs hs' using (mul_pos (hC0 s hs'.1) hs).le

/-- The first coordinate grows along the field where it is less than `1`. -/
theorem hasDerivAt_fst {c t : ℝ} (h : HasDerivAt w (c • vel b (w t)) t) :
    HasDerivAt (fun t ↦ w t 0) (c * (1 - w t 0) * w t 0) t :=
  (hasDerivAt_pi.1 h 0).congr_deriv (by
    rw [Pi.smul_apply, vel_zero, smul_eq_mul]
    ring)

/-- The distance from the line `x = 1` decays along the field. -/
theorem hasDerivAt_one_sub_fst {c t : ℝ} (h : HasDerivAt w (c • vel b (w t)) t) :
    HasDerivAt (fun t ↦ 1 - w t 0) (-(c * w t 0 * (1 - w t 0))) t :=
  ((hasDerivAt_fst h).const_sub 1).congr_deriv (by ring)

/-- A curve that starts at `p` runs in the descending manifold of `p`. -/
theorem Along.downP_eq_zero (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected)
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Iic t) (hlim : Tendsto w l (𝓝 ![0, 0])) :
    ∀ t ∈ U, downP b (w t) = 0 :=
  h.left hU hU' hl hlim (fun _ _ _ ↦ hasDerivAt_downP) (continuous_downP b) (continuous_rateP b)
    (by simp [downP]) (by simp [rateP])

/-- A curve that ends at `q` runs in the ascending manifold of `q`. -/
theorem Along.upQ_eq_zero (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected)
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Ici t) (hlim : Tendsto w l (𝓝 ![1, 0])) :
    ∀ t ∈ U, upQ b (w t) = 0 :=
  h.right hU hU' hl hlim (fun _ _ _ ↦ hasDerivAt_upQ) (continuous_upQ b) (continuous_rateQ b)
    (by simp [upQ]) (by simp [rateQ])

/-- A curve that starts in the line `x = 1` runs in it. -/
theorem Along.fst_eq_one (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected)
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Iic t) (hlim : Tendsto w l (𝓝 e)) (he : e 0 = 1) :
    ∀ t ∈ U, w t 0 = 1 := fun t ht ↦ (sub_eq_zero.1 <|
  h.left (J := fun w ↦ 1 - w 0) (R := fun w ↦ w 0) hU hU' hl hlim
    (fun _ _ _ ↦ hasDerivAt_one_sub_fst) (by fun_prop) (by fun_prop) (by simp [he]) (by simp [he])
    t ht).symm

/-- A curve that ends in the line `x = 0` runs in it. -/
theorem Along.fst_eq_zero (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected)
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Ici t) (hlim : Tendsto w l (𝓝 e)) (he : e 0 = 0) :
    ∀ t ∈ U, w t 0 = 0 :=
  h.right (J := fun w ↦ w 0) (R := fun w ↦ 1 - w 0) hU hU' hl hlim
    (fun _ _ _ ↦ hasDerivAt_fst) (by fun_prop) (by fun_prop) he (by simp [he])

/-- No curve but the constant one starts at a minimum. -/
theorem Along.eq_min (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected)
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Iic t) (hlim : Tendsto w l (𝓝 e)) (he : e 0 = 1)
    (he' : e 1 ^ 2 = 1) : ∀ t ∈ U, w t = e := by
  have h1 := h.fst_eq_one hU hU' hl hlim he
  have key : ∀ t ∈ U, w t 1 - e 1 = 0 := by
    refine h.left (J := fun w ↦ w 1 - e 1) (R := fun w ↦ w 1 * (w 1 + e 1) / (1 + w 1 ^ 2)) hU
      hU' hl hlim (fun t ht c hw ↦ ?_) (by fun_prop) ?_ (sub_self _) ?_
    · refine ((hasDerivAt_pi.1 hw 1).sub_const (e 1)).congr_deriv ?_
      rw [Pi.smul_apply, vel_one, smul_eq_mul, h1 t ht]
      have : 1 + w t 1 ^ 2 ≠ 0 := by positivity
      field_simp
      linear_combination (-(c * w t 1)) * he'
    · exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by positivity
    · have : 0 < e 1 * (e 1 + e 1) := by nlinarith
      positivity
  exact fun t ht ↦ funext (Fin.forall_fin_two.2 ⟨(h1 t ht).trans he.symm, sub_eq_zero.1 (key t ht)⟩)

/-- A function that decays along the field is positive on a curve if it is positive at one end. -/
theorem Along.pos (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected) (hl : U ∈ l)
    (hlim : Tendsto w l (𝓝 e)) (hJ : ∀ t ∈ U, ∀ c, HasDerivAt w (c • vel b (w t)) t →
      HasDerivAt (fun t ↦ J (w t)) (-(c * R (w t) * J (w t))) t)
    (cJ : Continuous J) (cR : Continuous R) (hJe : 0 < J e) : ∀ t ∈ U, 0 < J (w t) := by
  obtain ⟨C, hC, hC0, hw⟩ := h
  have hcw : ContinuousOn w U := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsU⟩ := ((((cJ.tendsto _).comp hlim).eventually_const_lt hJe).and hl).exists
  intro t ht
  by_contra hneg
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc
    ((cJ.comp_continuousOn hcw).mono (hU'.uIcc_subset ht hsU))
    (show (0 : ℝ) ∈ uIcc (J (w t)) (J (w s)) from Icc_subset_uIcc ⟨not_lt.1 hneg, hs.le⟩)
  exact hs.ne' (eq_zero_of_eq_zero hU hU' (fun t ht ↦ hJ t ht _ (hw t ht))
    (hC.mul (cR.comp_continuousOn hcw)) (hU'.uIcc_subset ht hsU hr) hr0 s hsU)

/-- A curve with one end in the half plane `x < 1` runs in it. -/
theorem Along.fst_lt_one (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected) (hl : U ∈ l)
    (hlim : Tendsto w l (𝓝 e)) (he : e 0 < 1) : ∀ t ∈ U, w t 0 < 1 := fun t ht ↦
  sub_pos.1 (h.pos (J := fun w ↦ 1 - w 0) (R := fun w ↦ w 0) hU hU' hl hlim
    (fun _ _ _ ↦ hasDerivAt_one_sub_fst) (by fun_prop) (by fun_prop) (sub_pos.2 he) t ht)

/-- A curve with one end in the half plane `0 < x` runs in it. -/
theorem Along.fst_pos (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected) (hl : U ∈ l)
    (hlim : Tendsto w l (𝓝 e)) (he : 0 < e 0) : ∀ t ∈ U, 0 < w t 0 :=
  h.pos (J := fun w ↦ w 0) (R := fun w ↦ -(1 - w 0)) hU hU' hl hlim
    (fun _ _ _ h ↦ (hasDerivAt_fst h).congr_deriv (by ring)) (by fun_prop) (by fun_prop) he

/-- A curve with one end in the region `x ^ 2 * y ^ 2 < 1` runs in it. -/
theorem Along.sq_lt_one (h : Along b U w) (hU : IsOpen U) (hU' : U.OrdConnected) (hl : U ∈ l)
    (hlim : Tendsto w l (𝓝 e)) (he : e 0 ^ 2 * e 1 ^ 2 < 1) :
    ∀ t ∈ U, w t 0 ^ 2 * w t 1 ^ 2 < 1 := by
  refine fun t ht ↦ sub_pos.1 (h.pos (J := fun w ↦ 1 - w 0 ^ 2 * w 1 ^ 2) (R := fun w ↦
    2 * w 0 ^ 2 * w 1 * (w 0 * w 1 + 2 * b * (w 0 - w 0 ^ 2) * (1 - w 0 ^ 2 * w 1 ^ 2)) /
      (1 + w 0 ^ 2 * w 1 ^ 2)) hU hU' hl hlim (fun t ht c hw ↦ ?_) (by fun_prop) ?_
        (sub_pos.2 he) t ht)
  · have hx : HasDerivAt (fun t ↦ w t 0) (c * vel b (w t) 0) t := hasDerivAt_pi.1 hw 0
    have hy : HasDerivAt (fun t ↦ w t 1) (c * vel b (w t) 1) t := hasDerivAt_pi.1 hw 1
    refine (((hx.fun_pow 2).mul (hy.fun_pow 2)).const_sub 1).congr_deriv ?_
    simp only [vel_zero, vel_one]
    have : 1 + w t 0 ^ 2 * w t 1 ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by positivity

end Ends

/-- The filter at the left end of the line. -/
theorem hasBasis_atBot : (atBot : Filter ℝ).HasBasis (· ∈ univ) fun t ↦ univ ∩ Iic t := by
  simpa using atBot_basis (α := ℝ)

/-- The filter at the right end of the line. -/
theorem hasBasis_atTop : (atTop : Filter ℝ).HasBasis (· ∈ univ) fun t ↦ univ ∩ Ici t := by
  simpa using atTop_basis (α := ℝ)

/-- The critical locus through the points `c`. -/
def locus (c : Fin 2 → ℝ) : Set Tot := {z | z.2 = c}

section Sets

variable {b : ℝ} {w c : Fin 2 → ℝ} {S : Set Tot}

/-- The trajectory through a point of a descending manifold. -/
theorem exists_along_of_mem_descendingManifold (hS : S ⊆ locus c)
    (h : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S) :
    ∃ γ, Along b univ γ ∧ γ 0 = w ∧ Tendsto γ atBot (𝓝 c) := by
  obtain ⟨γ, hγ, h0, c', hc', hlim⟩ := mem_descendingManifold.1 h
  obtain rfl : c' = c := hS hc'
  exact ⟨γ, ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ one_pos,
    fun t _ ↦ (one_smul ℝ (vel b (γ t))).symm ▸ hγ t⟩, h0, hlim⟩

/-- The trajectory through a point of an ascending manifold. -/
theorem exists_along_of_mem_ascendingManifold (hS : S ⊆ locus c)
    (h : (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S) :
    ∃ γ, Along b univ γ ∧ γ 0 = w ∧ Tendsto γ atTop (𝓝 c) := by
  obtain ⟨γ, hγ, h0, c', hc', hlim⟩ := mem_ascendingManifold.1 h
  obtain rfl : c' = c := hS hc'
  exact ⟨γ, ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ one_pos,
    fun t _ ↦ (one_smul ℝ (vel b (γ t))).symm ▸ hγ t⟩, h0, hlim⟩

/-- Points of the descending manifold of `p`. -/
theorem of_mem_descendingManifold_p (hS : S ⊆ locus ![0, 0])
    (h : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S) :
    downP b w = 0 ∧ w 0 < 1 ∧ w 0 ^ 2 * w 1 ^ 2 < 1 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := exists_along_of_mem_descendingManifold hS h
  exact ⟨hγ.downP_eq_zero isOpen_univ ordConnected_univ hasBasis_atBot hlim 0 trivial,
    hγ.fst_lt_one isOpen_univ ordConnected_univ univ_mem hlim (by simp) 0 trivial,
    hγ.sq_lt_one isOpen_univ ordConnected_univ univ_mem hlim (by simp) 0 trivial⟩

/-- Points of the descending manifold of `q`. -/
theorem of_mem_descendingManifold_q (hS : S ⊆ locus ![1, 0])
    (h : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S) : w 0 = 1 ∧ w 1 ^ 2 < 1 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := exists_along_of_mem_descendingManifold hS h
  have h1 := hγ.fst_eq_one isOpen_univ ordConnected_univ hasBasis_atBot hlim rfl 0 trivial
  have h2 := hγ.sq_lt_one isOpen_univ ordConnected_univ univ_mem hlim (by simp) 0 trivial
  rw [h1, one_pow, one_mul] at h2
  exact ⟨h1, h2⟩

/-- The descending manifold of a minimum is a point. -/
theorem of_mem_descendingManifold_min {y : ℝ} (hy : y ^ 2 = 1) (hS : S ⊆ locus ![1, y])
    (h : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S) : w = ![1, y] := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := exists_along_of_mem_descendingManifold hS h
  exact hγ.eq_min isOpen_univ ordConnected_univ hasBasis_atBot hlim rfl hy 0 trivial

/-- Points of the ascending manifold of `p`. -/
theorem of_mem_ascendingManifold_p (hS : S ⊆ locus ![0, 0])
    (h : (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S) : w 0 = 0 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := exists_along_of_mem_ascendingManifold hS h
  exact hγ.fst_eq_zero isOpen_univ ordConnected_univ hasBasis_atTop hlim rfl 0 trivial

/-- Points of the ascending manifold of `q`. -/
theorem of_mem_ascendingManifold_q (hS : S ⊆ locus ![1, 0])
    (h : (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S) :
    upQ b w = 0 ∧ 0 < w 0 ∧ w 0 ^ 2 * w 1 ^ 2 < 1 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := exists_along_of_mem_ascendingManifold hS h
  exact ⟨hγ.upQ_eq_zero isOpen_univ ordConnected_univ hasBasis_atTop hlim 0 trivial,
    hγ.fst_pos isOpen_univ ordConnected_univ univ_mem hlim (by simp) 0 trivial,
    hγ.sq_lt_one isOpen_univ ordConnected_univ univ_mem hlim (by simp) 0 trivial⟩

/-- Points of the ascending manifold of a minimum. -/
theorem of_mem_ascendingManifold_min {y : ℝ} (hy : y ^ 2 = 1) (hS : S ⊆ locus ![1, y])
    (h : (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S) : 0 < w 0 ∧ 0 < y * upQ b w := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := exists_along_of_mem_ascendingManifold hS h
  refine ⟨hγ.fst_pos isOpen_univ ordConnected_univ univ_mem hlim (by simp) 0 trivial,
    hγ.pos (J := fun w ↦ y * upQ b w) (R := fun w ↦ -rateQ b w) isOpen_univ ordConnected_univ
      univ_mem hlim (fun _ _ c h ↦ ((hasDerivAt_upQ h).const_mul y).congr_deriv (by ring))
      ((continuous_upQ b).const_mul y) (continuous_rateQ b).neg ?_ 0 trivial⟩
  simp only [upQ, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- The trajectory through a point with `0 < x < 1`, in linear coordinates. -/
theorem exists_trajectory {x₀ v₀ N : ℝ} (hx : x₀ ∈ Ioo (0 : ℝ) 1)
    (hN : N = 3 * x₀ * (1 - x₀) * v₀ - b * x₀ ^ 2 * (3 - 2 * x₀)) : ∃ x v : ℝ → ℝ,
      (∀ t, HasDerivAt (fun t ↦ ![x t, height (x t) (v t)]) (vel b ![x t, height (x t) (v t)]) t) ∧
      x 0 = x₀ ∧ v 0 = v₀ ∧ (∀ t, x t ∈ Ioo (0 : ℝ) 1) ∧ Tendsto x atBot (𝓝 0) ∧
      Tendsto x atTop (𝓝 1) ∧
      ∀ t, v t = (N + b * x t ^ 2 * (3 - 2 * x t)) / (3 * x t * (1 - x t)) := by
  obtain ⟨s, rfl⟩ : x₀ ∈ range Real.sigmoid := by rwa [Real.range_sigmoid]
  have hd : ∀ t, HasDerivAt (fun t ↦ Real.sigmoid (t + s))
      (Real.sigmoid (t + s) - Real.sigmoid (t + s) ^ 2) t := fun t ↦
    ((Real.hasDerivAt_sigmoid (t + s)).comp_add_const t s).congr_deriv (by ring)
  have hpos : ∀ t, Real.sigmoid (t + s) ∈ Ioo (0 : ℝ) 1 := fun t ↦
    ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  refine ⟨fun t ↦ Real.sigmoid (t + s), _, fun t ↦ hasDerivAt_height (hd t) ?_, by simp, ?_, hpos,
    Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id),
    Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id), fun _ ↦ rfl⟩
  · have h1 := (hpos t).1.ne'
    have h2 : 1 - Real.sigmoid (t + s) ≠ 0 := by linarith [(hpos t).2]
    refine ((((((hd t).fun_pow 2).const_mul b).mul (((hd t).const_mul 2).const_sub 3)).const_add
      N).div (((hd t).const_mul 3).mul ((hd t).const_sub 1)) (by simp [h1, h2])).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  · have h1 := hx.1.ne'
    have h2 : 1 - Real.sigmoid s ≠ 0 := by linarith [hx.2]
    simp only [zero_add, hN]
    field_simp
    ring

/-- Points that lie on the descending manifold of `p`. -/
theorem mem_descendingManifold_p (hS : (⟨b, ![0, 0]⟩ : Tot) ∈ S) (hx : w 0 ∈ Ioo (0 : ℝ) 1)
    (h : w 0 ^ 2 * w 1 ^ 2 < 1) (hw : downP b w = 0) : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S := by
  have h1 : 1 - w 0 ^ 2 * w 1 ^ 2 ≠ 0 := by linarith
  obtain ⟨x, v, hγ, hx0, hv0, hpos, hbot, -, hv⟩ := exists_trajectory (b := b)
    (v₀ := w 1 / (1 - w 0 ^ 2 * w 1 ^ 2)) (N := 0) hx (by
      rw [downP] at hw
      field_simp
      linear_combination (-w 0) * hw)
  refine mem_descendingManifold.2 ⟨_, hγ, by rw [hx0, hv0, height_div h], _, hS, ?_⟩
  have h2 : Tendsto v atBot (𝓝 (b * 0 * (3 - 2 * 0) / (3 * (1 - 0)))) := by
    refine ((((hbot.const_mul b).mul ((hbot.const_mul 2).const_sub 3)).div
      ((hbot.const_sub 1).const_mul 3) (by norm_num))).congr fun t ↦ ?_
    have := (hpos t).1.ne'
    have h3 : 1 - x t ≠ 0 := by linarith [(hpos t).2]
    rw [hv, Pi.div_apply]
    field_simp
    ring
  have h3 := (continuous_height.tendsto _).comp (hbot.prodMk_nhds h2)
  refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨hbot, ?_⟩)
  simpa [height, Function.comp_def] using h3

/-- Points that lie on the ascending manifold of `q`. -/
theorem mem_ascendingManifold_q (hS : (⟨b, ![1, 0]⟩ : Tot) ∈ S) (hx : w 0 ∈ Ioo (0 : ℝ) 1)
    (h : w 0 ^ 2 * w 1 ^ 2 < 1) (hw : upQ b w = 0) : (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S := by
  have h1 : 1 - w 0 ^ 2 * w 1 ^ 2 ≠ 0 := by linarith
  obtain ⟨x, v, hγ, hx0, hv0, hpos, -, htop, hv⟩ := exists_trajectory (b := b)
    (v₀ := w 1 / (1 - w 0 ^ 2 * w 1 ^ 2)) (N := -b) hx (by
      rw [upQ] at hw
      field_simp
      linear_combination (-(1 - w 0)) * hw)
  refine mem_ascendingManifold.2 ⟨_, hγ, by rw [hx0, hv0, height_div h], _, hS, ?_⟩
  have h2 : Tendsto v atTop (𝓝 (-(b * (1 - 1) * (1 + 2 * 1) / (3 * 1)))) := by
    refine ((((htop.const_sub 1).const_mul b).mul ((htop.const_mul 2).const_add 1)).div
      (htop.const_mul 3) (by norm_num)).neg.congr fun t ↦ ?_
    have := (hpos t).1.ne'
    have h3 : 1 - x t ≠ 0 := by linarith [(hpos t).2]
    rw [hv, Pi.div_apply]
    field_simp
    ring
  have h3 := (continuous_height.tendsto _).comp (htop.prodMk_nhds h2)
  refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨htop, ?_⟩)
  simpa [height, Function.comp_def] using h3

/-- Points that lie on the ascending manifold of a minimum. -/
theorem mem_ascendingManifold_min {τ : ℝ} (hτ : τ ^ 2 = 1) (hS : (⟨b, ![1, τ]⟩ : Tot) ∈ S)
    (hx : w 0 ∈ Ioc (0 : ℝ) 1) (h : w 0 ^ 2 * w 1 ^ 2 < 1) (hw : 0 < τ * upQ b w) :
    (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S := by
  have h1 : 0 < 1 - w 0 ^ 2 * w 1 ^ 2 := by linarith
  suffices hs : ∃ x v : ℝ → ℝ, (∀ t, HasDerivAt (fun t ↦ ![x t, height (x t) (v t)])
      (vel b ![x t, height (x t) (v t)]) t) ∧ x 0 = w 0 ∧ v 0 = w 1 / (1 - w 0 ^ 2 * w 1 ^ 2) ∧
      Tendsto x atTop (𝓝 1) ∧ Tendsto (fun t ↦ τ * v t) atTop atTop by
    obtain ⟨x, v, hγ, hx0, hv0, htop, hv⟩ := hs
    refine mem_ascendingManifold.2 ⟨_, hγ, by rw [hx0, hv0, height_div h], _, hS, ?_⟩
    refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨htop, ?_⟩)
    have := (tendsto_height htop hv).const_mul τ
    simp only [height_mul hτ, ← mul_assoc, ← sq, hτ, one_mul, mul_one] at this
    exact this
  rcases hx.2.lt_or_eq with hlt | heq
  · obtain ⟨x, v, hγ, hx0, hv0, hpos, -, htop, hv⟩ := exists_trajectory (b := b)
      (v₀ := w 1 / (1 - w 0 ^ 2 * w 1 ^ 2)) ⟨hx.1, hlt⟩ rfl
    refine ⟨x, v, hγ, hx0, hv0, htop, ?_⟩
    set N := 3 * w 0 * (1 - w 0) * (w 1 / (1 - w 0 ^ 2 * w 1 ^ 2)) - b * w 0 ^ 2 * (3 - 2 * w 0)
    have hN : 0 < τ * (N + b * 1 ^ 2 * (3 - 2 * 1)) := by
      have e : τ * (N + b * 1 ^ 2 * (3 - 2 * 1)) =
          (1 - w 0) / (1 - w 0 ^ 2 * w 1 ^ 2) * (τ * upQ b w) := by
        simp only [N, upQ]
        field_simp
        ring
      rw [e]
      exact mul_pos (div_pos (by linarith) h1) hw
    have h2 : Tendsto (fun t ↦ (3 * x t * (1 - x t))⁻¹) atTop atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t ↦ ?_⟩)
      · simpa using (htop.const_mul 3).mul (htop.const_sub 1)
      · exact mul_pos (mul_pos three_pos (hpos t).1) (by linarith [(hpos t).2])
    refine (((((htop.pow 2).const_mul b).mul ((htop.const_mul 2).const_sub 3)).const_add
      N).const_mul τ).pos_mul_atTop hN h2 |>.congr fun t ↦ ?_
    rw [hv]
    ring
  · have hd : ∀ t, HasDerivAt (fun t ↦ w 1 / (1 - w 0 ^ 2 * w 1 ^ 2) * Real.exp t)
        (w 1 / (1 - w 0 ^ 2 * w 1 ^ 2) * Real.exp t) t := fun t ↦
      (Real.hasDerivAt_exp t).const_mul _
    refine ⟨fun _ ↦ 1, _, fun t ↦ hasDerivAt_height ((hasDerivAt_const t 1).congr_deriv (by ring))
      ((hd t).congr_deriv (by ring)), heq.symm, by simp, tendsto_const_nhds, ?_⟩
    have h3 : 0 < τ * (w 1 / (1 - w 0 ^ 2 * w 1 ^ 2)) := by
      rw [mul_div_assoc', div_pos_iff_of_pos_right h1]
      simp only [upQ, heq] at hw
      nlinarith
    refine (Real.tendsto_exp_atTop.const_mul_atTop h3).congr fun t ↦ ?_
    ring

/-- Points that lie on the descending manifold of `q`. -/
theorem mem_descendingManifold_q (hS : (⟨b, ![1, 0]⟩ : Tot) ∈ S) (hx : w 0 = 1)
    (h : w 1 ^ 2 < 1) : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S := by
  have h' : w 0 ^ 2 * w 1 ^ 2 < 1 := by rwa [hx, one_pow, one_mul]
  have hd : ∀ t, HasDerivAt (fun t ↦ w 1 / (1 - w 0 ^ 2 * w 1 ^ 2) * Real.exp t)
      (w 1 / (1 - w 0 ^ 2 * w 1 ^ 2) * Real.exp t) t := fun t ↦ (Real.hasDerivAt_exp t).const_mul _
  refine mem_descendingManifold.2 ⟨_, fun t ↦ hasDerivAt_height (x := fun _ ↦ 1)
    ((hasDerivAt_const t 1).congr_deriv (by ring)) ((hd t).congr_deriv (by ring)), ?_, _, hS, ?_⟩
  · simpa [hx] using height_div h'
  · refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨tendsto_const_nhds, ?_⟩)
    have h2 := (continuous_height.tendsto _).comp ((tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds
      (Real.tendsto_exp_atBot.const_mul (w 1 / (1 - w 0 ^ 2 * w 1 ^ 2))))
    simpa [height, Function.comp_def] using h2

end Sets

end ComplementaryLemmas.ZPath.SlideComplex
