import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinates for a tube along an arc

A tube of discs along an arc that joins two parts of the boundary of a four-manifold is described in
the strip `|x 0| ≤ 1` of `ℝ⁴`, whose two edges are the boundary.  Bending takes the strip to the
half-space.  Widening turns discs whose radius depends on the point of the arc into planes.

## Main definitions

* `AdditionalLemmas.ArcTube.bend`: the strip near its axis, bent into the half-space.
* `AdditionalLemmas.ArcTube.widen`, `AdditionalLemmas.ArcTube.narrow`: discs as planes, and back.
* `AdditionalLemmas.ArcTube.width`: the radii.

## Main result

* `AdditionalLemmas.ArcTube.exists_width`: discs with given ends which are thin in between.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.ArcTube

/-- The strip `|x 0| ≤ 1` near the axis, bent so that its two edges come to lie in the boundary of
the half-space. -/
def bend (x : EuclideanSpace ℝ (Fin (3 + 1))) : EuclideanSpace ℝ (Fin (3 + 1)) :=
  !₂[(1 - x 0 ^ 2) * (1 + x 1), x 0 * (1 + 2 * x 1), x 2, x 3]

/-- Bending is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  have h (i) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (3 + 1)) => x i := contDiff_piLp_apply 2
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.sub ((h 0).pow 2)).mul (contDiff_const.add (h 1))
  · exact (h 0).mul (contDiff_const.add (contDiff_const.mul (h 1)))
  · exact h 2
  · exact h 3

/-- On the axis bending is a local diffeomorphism. -/
theorem injective_fderiv_bend {x : EuclideanSpace ℝ (Fin (3 + 1))} (hx : x 1 = 0) :
    Function.Injective (fderiv ℝ bend x) := by
  have h (i) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (3 + 1)) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).hasFDerivAt
  have hb := (contDiff_bend.differentiable (by simp) x).hasFDerivAt
  have key (i) : HasFDerivAt (fun y => bend y i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).comp (fderiv ℝ bend x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).hasFDerivAt.comp x hb
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h0 := DFunLike.congr_fun ((key 0).unique
    ((((h 0).pow 2).const_sub 1).mul ((h 1).const_add 1))) w
  have h1 := DFunLike.congr_fun ((key 1).unique
    ((h 0).mul (((h 1).const_mul 2).const_add 1))) w
  have h2 := DFunLike.congr_fun ((key 2).unique (h 2)) w
  have h3 := DFunLike.congr_fun ((key 3).unique (h 3)) w
  simp [hw, hx] at h0 h1 h2 h3
  have h5 : (1 + 3 * x 0 ^ 2) * w 1 = 0 := by linear_combination -h0 - 2 * x 0 * h1
  have h4 := (mul_eq_zero.1 h5).resolve_left (by positivity)
  rw [h4] at h1
  ext i
  fin_cases i
  · simpa using h1.symm
  · exact h4
  · exact h2.symm
  · exact h3.symm

/-- The points that go to the image of the axis lie on the axis. -/
theorem eq_of_bend_eq {x : EuclideanSpace ℝ (Fin (3 + 1))} (h1 : |x 1| ≤ 1 / 2)
    {v a b : ℝ} (h : bend x = !₂[1 - v ^ 2, v, a, b]) : x = !₂[v, 0, a, b] := by
  have e0 : (1 - x 0 ^ 2) * (1 + x 1) = 1 - v ^ 2 := congrArg (· 0) h
  have e1 : x 0 * (1 + 2 * x 1) = v := congrArg (· 1) h
  have e2 : x 2 = a := congrArg (· 2) h
  have e3 : x 3 = b := congrArg (· 3) h
  have h2 : x 1 * (1 + 3 * x 0 ^ 2 + 4 * x 1 * x 0 ^ 2) = 0 := by
    rw [← e1] at e0
    linear_combination e0
  have h3 : 0 < 1 + 3 * x 0 ^ 2 + 4 * x 1 * x 0 ^ 2 := by
    nlinarith [(abs_le.1 h1).1, sq_nonneg (x 0)]
  have h4 := (mul_eq_zero.1 h2).resolve_right h3.ne'
  ext i
  fin_cases i
  · simpa [h4] using e1
  · exact h4
  · exact e2
  · exact e3

variable (σ τ : ℝ) (μ : ℝ → ℝ)

/-- The coordinates in which the disc of radius `(μ v)⁻¹` over the point `v` of the axis is a plane,
where the coordinate along the axis is turned round for `σ = -1` and moved by `τ`. -/
def widen (x : EuclideanSpace ℝ (Fin (3 + 1))) : EuclideanSpace ℝ (Fin (3 + 1)) :=
  !₂[σ * x 0 + τ, x 1, (√(1 - μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2)))⁻¹ * x 2,
    (√(1 - μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2)))⁻¹ * x 3]

/-- The old coordinates as functions of the new ones. -/
def narrow (y : EuclideanSpace ℝ (Fin (3 + 1))) : EuclideanSpace ℝ (Fin (3 + 1)) :=
  !₂[σ * (y 0 - τ), y 1, (√(1 + μ (σ * (y 0 - τ)) ^ 2 * (y 2 ^ 2 + y 3 ^ 2)))⁻¹ * y 2,
    (√(1 + μ (σ * (y 0 - τ)) ^ 2 * (y 2 ^ 2 + y 3 ^ 2)))⁻¹ * y 3]

variable {σ τ μ}

/-- Narrowing takes the new coordinates back to the old ones. -/
theorem narrow_widen (hσ : σ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin (3 + 1))}
    (hx : μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) < 1) : narrow σ τ μ (widen σ τ μ x) = x := by
  have h0 : σ * (σ * x 0) = x 0 := by linear_combination x 0 * hσ
  have h1 : 0 < 1 - μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by linarith
  set s := √(1 - μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h1
  have hs2 : s ^ 2 = 1 - μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := Real.sq_sqrt h1.le
  have h2 : √(1 + μ (x 0) ^ 2 * ((s⁻¹ * x 2) ^ 2 + (s⁻¹ * x 3) ^ 2)) = s⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linarith
  ext i
  fin_cases i
  · simpa [narrow, widen] using h0
  · rfl
  · simp [narrow, widen, h0, ← hs, h2, hs0.ne']
  · simp [narrow, widen, h0, ← hs, h2, hs0.ne']

/-- Narrowing is smooth. -/
theorem contDiff_narrow (hμ : ContDiff ℝ ∞ μ) : ContDiff ℝ ∞ (narrow σ τ μ) := by
  have h (i) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (3 + 1)) => x i := contDiff_piLp_apply 2
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (3 + 1)) => σ * (x 0 - τ) :=
    contDiff_const.mul ((h 0).sub contDiff_const)
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (3 + 1)) =>
      (√(1 + μ (σ * (x 0 - τ)) ^ 2 * (x 2 ^ 2 + x 3 ^ 2)))⁻¹ := by
    refine ContDiff.inv (ContDiff.sqrt (contDiff_const.add (((hμ.comp h0).pow 2).mul
      (((h 2).pow 2).add ((h 3).pow 2)))) fun x => ?_) fun x => ?_
    · positivity
    · positivity
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact h0
  · exact h 1
  · exact h1.mul (h 2)
  · exact h1.mul (h 3)

/-- Widening is smooth inside the discs. -/
theorem contDiffAt_widen (hμ : ContDiff ℝ ∞ μ) {x : EuclideanSpace ℝ (Fin (3 + 1))}
    (hx : μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) < 1) : ContDiffAt ℝ ∞ (widen σ τ μ) x := by
  have h (i) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (3 + 1)) => x i := contDiff_piLp_apply 2
  have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (3 + 1)) =>
      (√(1 - μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2)))⁻¹) x := by
    refine ContDiffAt.inv (ContDiffAt.sqrt (contDiff_const.sub (((hμ.comp (h 0)).pow 2).mul
      (((h 2).pow 2).add ((h 3).pow 2)))).contDiffAt ?_) ?_
    · have h2 : 0 < 1 - μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by linarith
      exact h2.ne'
    · exact (Real.sqrt_pos.2 (by linarith)).ne'
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.mul (h 0)).add contDiff_const).contDiffAt
  · exact (h 1).contDiffAt
  · exact h1.mul (h 2).contDiffAt
  · exact h1.mul (h 3).contDiffAt

/-- Widening is a local diffeomorphism inside the discs. -/
theorem injective_fderiv_widen (hσ : σ ^ 2 = 1) (hμ : ContDiff ℝ ∞ μ)
    {x : EuclideanSpace ℝ (Fin (3 + 1))} (hx : μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) < 1) :
    Function.Injective (fderiv ℝ (widen σ τ μ) x) := by
  have h1 := (contDiffAt_widen (σ := σ) (τ := τ) hμ hx).differentiableAt (by simp)
  have h2 := (contDiff_narrow (σ := σ) (τ := τ) hμ).differentiable (by simp) (widen σ τ μ x)
  have h3 : narrow σ τ μ ∘ widen σ τ μ =ᶠ[𝓝 x] id := by
    have h (i) : Continuous fun x : EuclideanSpace ℝ (Fin (3 + 1)) => x i := by fun_prop
    have h4 : Continuous fun x : EuclideanSpace ℝ (Fin (3 + 1)) =>
        μ (x 0) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) :=
      ((hμ.continuous.comp (h 0)).pow 2).mul (((h 2).pow 2).add ((h 3).pow 2))
    filter_upwards [(isOpen_lt h4 continuous_const).mem_nhds hx] with y hy
    exact narrow_widen hσ hy
  have h4 := (fderiv_comp x h2 h1).symm.trans (h3.fderiv_eq.trans fderiv_id)
  exact Function.LeftInverse.injective (g := fderiv ℝ (narrow σ τ μ) (widen σ τ μ x))
    fun w => DFunLike.congr_fun h4 w

/-- The inverse of the radius of the disc over the point `v` of the axis: it is `m₁` and `m₀` at the
two ends, and large in between for large `L`. -/
def width (m₁ m₀ L v : ℝ) : ℝ := m₁ * ((1 - v) / 2) + m₀ * ((1 + v) / 2) + L * (1 - v ^ 2)

variable {m₁ m₀ : ℝ}

/-- The radii are positive. -/
theorem width_pos (hm₁ : 0 < m₁) (hm₀ : 0 < m₀) {L v : ℝ} (hL : 0 ≤ L) (hv : |v| ≤ 1) :
    0 < width m₁ m₀ L v := by
  have h1 := (abs_le.1 hv).1
  have h2 := (abs_le.1 hv).2
  have h3 : 0 ≤ L * (1 - v ^ 2) := mul_nonneg hL (by nlinarith)
  have h4 : 0 < m₁ * ((1 - v) / 2) + m₀ * ((1 + v) / 2) := by
    rcases h2.lt_or_eq with h | rfl
    · have : 0 < m₁ * ((1 - v) / 2) := mul_pos hm₁ (by linarith)
      have : 0 ≤ m₀ * ((1 + v) / 2) := mul_nonneg hm₀.le (by linarith)
      linarith
    · norm_num
      exact hm₀
  exact add_pos_of_pos_of_nonneg h4 h3

/-- A continuous family of discs which are thin away from the two ends lies in any given
neighbourhood of the axis and the two discs at the ends. -/
theorem exists_width {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {v : T → ℝ}
    (hv : Continuous v) (hv1 : ∀ t, |v t| ≤ 1) (hm₁ : 0 < m₁) (hm₀ : 0 < m₀) {G : Set (T × ℂ)}
    (hG : IsOpen G) (h0 : ∀ t, (t, 0) ∈ G) (h1 : ∀ t q, v t = -1 → m₁ * ‖q‖ ≤ 1 → (t, q) ∈ G)
    (h2 : ∀ t q, v t = 1 → m₀ * ‖q‖ ≤ 1 → (t, q) ∈ G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t q, width m₁ m₀ L (v t) * ‖q‖ ≤ 1 → (t, q) ∈ G := by
  let V (n : ℕ) : Set (T × ℂ) := {p | width m₁ m₀ n (v p.1) * ‖p.2‖ ≤ 1}
  have hVc (n) : IsClosed (V n) := by
    refine isClosed_le ?_ continuous_const
    unfold width
    fun_prop
  have hmono (n m : ℕ) (h : n ≤ m) : V m ⊆ V n := by
    rintro ⟨t, q⟩ hp
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg q)) hp
    have h3 : (n : ℝ) * (1 - v t ^ 2) ≤ m * (1 - v t ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h)
        (by nlinarith [(abs_le.1 (hv1 t)).1, (abs_le.1 (hv1 t)).2])
    unfold width
    linarith
  have hcpt (n) : IsCompact (V n) := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (min m₁ m₀)⁻¹)).of_isClosed_subset
      (hVc n) ?_
    rintro ⟨t, q⟩ hp
    refine ⟨mem_univ _, ?_⟩
    have h3 : width m₁ m₀ (0 : ℕ) (v t) * ‖q‖ ≤ 1 := hmono 0 n n.zero_le hp
    have h4 : min m₁ m₀ ≤ width m₁ m₀ (0 : ℕ) (v t) := by
      have h5 := (abs_le.1 (hv1 t)).1
      have h6 := (abs_le.1 (hv1 t)).2
      have h7 := mul_le_mul_of_nonneg_right (min_le_left m₁ m₀) (by linarith : 0 ≤ (1 - v t) / 2)
      have h8 := mul_le_mul_of_nonneg_right (min_le_right m₁ m₀) (by linarith : 0 ≤ (1 + v t) / 2)
      unfold width
      push_cast
      linarith
    rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀ (lt_min hm₁ hm₀), mul_comm]
    exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg q)).trans h3
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := V)
    (directed_of_isDirected_le fun n m h => hmono n m h) hcpt hVc (U := G) fun p hp => by
      obtain ⟨t, q⟩ := p
      refine hG.mem_nhds ?_
      rw [mem_iInter] at hp
      have h3 (n : ℕ) : width m₁ m₀ n (v t) * ‖q‖ ≤ 1 := hp n
      rcases (abs_le.1 (hv1 t)).1.lt_or_eq with h4 | h4
      · rcases (abs_le.1 (hv1 t)).2.lt_or_eq with h5 | h5
        · suffices h : q = 0 from h ▸ h0 t
          by_contra hq
          have h6 : 0 < (1 - v t ^ 2) * ‖q‖ := mul_pos (by nlinarith) (norm_pos_iff.2 hq)
          obtain ⟨n, hn⟩ := exists_nat_gt ((1 - v t ^ 2) * ‖q‖)⁻¹
          have h7 := (inv_lt_iff_one_lt_mul₀ h6).1 hn
          have h8 : 0 ≤ width m₁ m₀ 0 (v t) * ‖q‖ :=
            mul_nonneg (width_pos hm₁ hm₀ le_rfl (hv1 t)).le (norm_nonneg q)
          have h9 := h3 n
          unfold width at h8 h9
          nlinarith
        · refine h2 t q h5 ((le_of_eq ?_).trans (h3 0))
          simp [width, h5]
      · refine h1 t q h4.symm ((le_of_eq ?_).trans (h3 0))
        simp [width, ← h4]
  exact ⟨n, n.cast_nonneg, fun t q h => hn h⟩

end AdditionalLemmas.ArcTube
