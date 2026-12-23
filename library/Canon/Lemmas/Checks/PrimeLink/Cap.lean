/-
A link with a cap: one component runs along half of the unit circle, the rest lies behind it.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.CappedSum
import Canon.Lemmas.Knot.StandardCap

/-!
# The cap of a link

Every link with a component is isotopic to one of which a component contains the right half of the
unit circle of the plane `z = 0`, while everything else lies in the half-space `x < 0`.  For knots
this is `Knot.exists_isotopic_standardCap`.

A point of the link farthest from the origin has a tangent plane that the link meets only there.
With this plane as `x = 0`, a change of parameter, a homothety and a shear put an arc of the link
onto the second coordinate axis and the rest outside the unit ball, and a conformal map bends the
axis to the circle.

## Main results

* `exists_supporting`: the tangent plane.
* `exists_flat`: the straight arc.
* `exists_isRightCapped`: the cap.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set

namespace Checks.PrimeLink

open Knot Knot.Link

variable {n : ℕ}

/-- Two orthogonal vectors of `ℝ³` are the first two rows of a linear automorphism of positive
determinant. -/
theorem exists_frame {p T : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) (hT : T ≠ 0) (h : ⟪p, T⟫ = 0) :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, e v 0 = ⟪p, v⟫ ∧ e v 1 = ⟪T, v⟫) ∧
        ∀ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), (L.mapEquiv e).IsotopicB L := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![p 0, p 1, p 2; T 0, T 1, T 2;
    p 1 * T 2 - p 2 * T 1, p 2 * T 0 - p 0 * T 2, p 0 * T 1 - p 1 * T 0]
  have hM : 0 < M.det := by
    have hp' := real_inner_self_pos.2 hp
    have hT' := real_inner_self_pos.2 hT
    rw [inner_vec3] at h hp' hT'
    have e : M.det = (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * (T 0 * T 0 + T 1 * T 1 + T 2 * T 2) -
        (p 0 * T 0 + p 1 * T 1 + p 2 * T 2) ^ 2 := by
      simp [M, Matrix.det_fin_three]
      ring
    rw [e, h]
    have := mul_pos hp' hT'
    linarith
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_toLin b hM.ne'
  have hc (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
      e v k = M k 0 * v 0 + M k 1 * v 1 + M k 2 * v 2 := by
    rw [he, Matrix.toLin_apply]
    simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases k <;> simp
  refine ⟨e, fun v => ⟨?_, ?_⟩, fun m L => fixesIsotopyClasses_toLin_of_det_pos b hM L _
    fun i t => he _⟩
  · rw [hc, inner_vec3]
    simp [M]
  · rw [hc, inner_vec3]
    simp [M]

/-- **Supporting position.**  A link with a component is isotopic to one in the half-space `x ≤ 0`
that meets the plane `x = 0` in one point only, the origin, through which one of its components
passes at the parameter `0` with increasing second coordinate. -/
theorem exists_supporting (hn : 0 < n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n), l.IsotopicB L ∧ l i 0 = 0 ∧
      (∀ j t, l j t 0 ≤ 0) ∧ (∀ j t, l j t 0 = 0 → l j t = 0) ∧
        0 < deriv (fun s => l i s 1) 0 := by
  obtain ⟨p, ⟨_, ⟨i, rfl⟩, t₀, rfl⟩, hmax⟩ := L.isCompact_carrier.exists_isMaxOn
    ⟨L ⟨0, hn⟩ 0, mem_iUnion.2 ⟨_, 0, rfl⟩⟩ continuous_norm.continuousOn
  have hle (j t) : ‖L j t‖ ≤ ‖L i t₀‖ := hmax (mem_iUnion.2 ⟨j, t, rfl⟩)
  have hd : HasDerivAt (L i) (deriv (L i) t₀) t₀ :=
    ((L.contDiff i).differentiable (by simp) t₀).hasDerivAt
  have hp : L i t₀ ≠ 0 := fun h => by
    have h0 (t) : L i t = 0 := norm_le_zero_iff.1 ((hle i t).trans (by rw [h, norm_zero]))
    exact L.deriv_ne_zero i t₀ (by rw [show (L i : ℝ → _) = fun _ => 0 from funext h0, deriv_const])
  have hT := L.deriv_ne_zero i t₀
  have horth : ⟪L i t₀, deriv (L i) t₀⟫ = 0 := by
    have h1 : IsLocalMax (fun t => ‖L i t‖ ^ 2) t₀ :=
      Filter.Eventually.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (hle i t) 2
    have h2 := h1.hasDerivAt_eq_zero hd.norm_sq
    linarith
  obtain ⟨e, he, hiso⟩ := exists_frame hp hT horth
  have hx (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ ≤ ‖L i t₀‖) : ⟪L i t₀, v - L i t₀⟫ ≤ 0 ∧
      (⟪L i t₀, v - L i t₀⟫ = 0 → v - L i t₀ = 0) := by
    have h1 := norm_sub_sq_real v (L i t₀)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have h3 : ⟪L i t₀, v - L i t₀⟫ = ⟪v, L i t₀⟫ - ‖L i t₀‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm, real_inner_self_eq_norm_sq]
    have h4 := sq_nonneg ‖v - L i t₀‖
    refine ⟨by linarith, fun h => ?_⟩
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  let l := ((L.translate (-L i t₀)).mapEquiv e).reparam (fun _ t => t + t₀)
    (fun _ => contDiff_id.add contDiff_const) (fun _ t => by simp) fun _ t => by ring
  have hl (j t) : l j t = e (L j (t + t₀) - L i t₀) := by
    simp [l, sub_eq_add_neg]
  refine ⟨l, i, (isotopic_reparam _ _ _ _ _).symm.trans
    ((hiso n _).trans (translate_isotopic L _)), ?_, fun j t => ?_, fun j t h => ?_, ?_⟩
  · rw [hl, zero_add, sub_self, map_zero]
  · rw [hl, (he _).1]
    exact (hx _ (hle j _)).1
  · rw [hl, (he _).1] at h
    rw [hl, (hx _ (hle j _)).2 h, map_zero]
  · have h1 : HasDerivAt (fun s => l i s 1) ⟪deriv (L i) t₀, deriv (L i) t₀⟫ 0 := by
      have h2 : HasDerivAt (fun s => L i (s + t₀)) (deriv (L i) t₀) 0 :=
        HasDerivAt.comp_add_const 0 t₀ (by rwa [zero_add])
      simp_rw [hl, (he _).2]
      exact (innerSL ℝ (deriv (L i) t₀)).hasFDerivAt.comp_hasDerivAt 0 (h2.sub_const _)
    rw [h1.deriv]
    exact real_inner_self_pos.2 hT

/-- Positive continuous functions of the points of a link have a common positive lower bound. -/
theorem exists_pos_le {f : Fin n → ℝ → ℝ} (i : Fin n) (hf : ∀ j, Continuous (f j))
    (hp : ∀ j, Function.Periodic (f j) (2 * Real.pi)) (h0 : ∀ j t, 0 < f j t) :
    ∃ η > 0, ∀ j t, η ≤ f j t := by
  choose t ht using fun j => exists_forall_le_of_periodic (hf j).neg Real.two_pi_pos
    fun t => by simp only [Pi.neg_apply, hp j t]
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_min fun j => f j (t j)
  exact ⟨_, h0 k (t k), fun j s => (hk j).trans (neg_le_neg_iff.1 (ht j s))⟩

/-- **A straight arc.**  A link with a component is isotopic to one in the half-space `x ≤ 0` of
which a component runs along the second coordinate axis through the unit ball, with all other
points outside this ball. -/
theorem exists_flat (hn : 0 < n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n), l.IsotopicB L ∧
      (∀ y : ℝ, |y| ≤ 3 / 2 → l i (2 * Real.arctan y) = !₂[0, y, 0]) ∧
      (∀ j t, l j t 0 ≤ 0) ∧ ∀ j t, (j = i → Real.cos t < 0) → 1 < ‖l j t‖ := by
  obtain ⟨K, i, hK, h0, hle, heq, hd⟩ := exists_supporting hn L
  have hcoord (j : Fin n) (k : Fin 3) : ContDiff ℝ ∞ fun t => K j t k :=
    contDiff_euclidean.1 (K.contDiff j) k
  -- the second coordinate increases on a window
  obtain ⟨δ, hδ, hδπ, hmono⟩ : ∃ δ > 0, δ < Real.pi ∧
      ∀ t ∈ Icc (-δ) δ, 0 < deriv (fun s => K i s 1) t := by
    have h1 : ∀ᶠ t in nhds (0 : ℝ), 0 < deriv (fun s => K i s 1) t :=
      ((hcoord i 1).continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hd)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min δ Real.pi / 2, by positivity, ?_, fun t ht => h2 ?_⟩
    · linarith [min_le_right δ Real.pi, Real.pi_pos]
    · rw [Real.dist_eq, sub_zero]
      have : 0 < min δ Real.pi := lt_min hδ Real.pi_pos
      exact (abs_le.2 ht).trans_lt (by linarith [min_le_left δ Real.pi])
  have hinc : StrictMonoOn (fun s => K i s 1) (Icc (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcoord i 1).continuous.continuousOn
      fun t ht => hmono t (interior_subset ht)
  -- the rest of the link stays away from the plane `x = 0`
  obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ j t, (j = i → Real.cos t ≤ Real.cos δ) → K j t 0 ≤ -η := by
    obtain ⟨η, hη, h⟩ := exists_pos_le i
      (f := fun j t => -K j t 0 + if j = i then max 0 (Real.cos t - Real.cos δ) else 0)
      (fun j => (hcoord j 0).continuous.neg.add (continuous_if_const _
        (fun _ => continuous_const.max (Real.continuous_cos.sub continuous_const))
        fun _ => continuous_const))
      (fun j t => by simp only [K.periodic j t, Real.cos_add_two_pi])
      (fun j t => by
        have h1 := hle j t
        by_cases hj : j = i
        · rw [if_pos hj]
          rcases h1.lt_or_eq with h | h
          · have := le_max_left 0 (Real.cos t - Real.cos δ)
            linarith
          · obtain ⟨-, k, hk⟩ := K.injective ((heq j t h).trans h0.symm)
            have h2 : Real.cos t = 1 := by
              rw [show t = 0 + k * (2 * Real.pi) by linarith, Real.cos_add_int_mul_two_pi,
                Real.cos_zero]
            have h3 : Real.cos δ < 1 := by
              rw [← Real.cos_zero]
              exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ.le hδ
            have := le_max_right 0 (Real.cos t - Real.cos δ)
            linarith
        · rw [if_neg hj, add_zero]
          refine neg_pos.2 (h1.lt_of_ne fun h => hj (K.injective ((heq j t h).trans h0.symm)).1))
    refine ⟨η, hη, fun j t hj => ?_⟩
    have h1 := h j t
    by_cases hji : j = i
    · rw [if_pos hji, max_eq_left (by linarith [hj hji])] at h1
      linarith
    · rw [if_neg hji] at h1
      linarith
  -- a smaller window, near that plane
  obtain ⟨ρ, hρ, hρδ, hnear⟩ : ∃ ρ > 0, ρ ≤ δ ∧ ∀ t ∈ Icc (-ρ) ρ, -(η / 2) ≤ K i t 0 := by
    have h1 : ∀ᶠ t in nhds (0 : ℝ), -(η / 2) < K i t 0 := by
      refine (hcoord i 0).continuous.continuousAt.eventually (lt_mem_nhds ?_)
      beta_reduce
      rw [h0]
      exact neg_neg_of_pos (half_pos hη)
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min ρ δ / 2, by positivity, by linarith [min_le_right ρ δ], fun t ht => (h2 ?_).le⟩
    rw [Real.dist_eq, sub_zero]
    have : 0 < min ρ δ := lt_min hρ hδ
    exact (abs_le.2 ht).trans_lt (by linarith [min_le_left ρ δ])
  have hy0 : K i 0 1 = 0 := by rw [h0]; rfl
  have hyp : K i 0 1 < K i (ρ / 2) 1 :=
    hinc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hyn : K i (-(ρ / 2)) 1 < K i 0 1 :=
    hinc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [hy0] at hyp hyn
  obtain ⟨c, hc, hcη, hcp, hcn⟩ : ∃ c > 0, 3 ≤ c * η ∧ 2 ≤ c * K i (ρ / 2) 1 ∧
      c * K i (-(ρ / 2)) 1 ≤ -2 := by
    have hm : 0 < min η (min (K i (ρ / 2) 1) (-K i (-(ρ / 2)) 1)) :=
      lt_min hη (lt_min hyp (by linarith))
    have h1 := min_le_left η (min (K i (ρ / 2) 1) (-K i (-(ρ / 2)) 1))
    have h2 := min_le_right η (min (K i (ρ / 2) 1) (-K i (-(ρ / 2)) 1))
    have h3 := h2.trans (min_le_left _ _)
    have h4 := h2.trans (min_le_right _ _)
    generalize min η (min (K i (ρ / 2) 1) (-K i (-(ρ / 2)) 1)) = m at *
    have h (x : ℝ) (hx : m ≤ x) : 3 ≤ 3 / m * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith
    exact ⟨3 / m, by positivity, h _ h1, by linarith [h _ h3], by linarith [h _ h4]⟩
  -- the parameter along the arc
  have hθ : ContDiff ℝ ∞ fun t => 2 * Real.arctan (c * K i t 1) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul (hcoord i 1)))
  obtain ⟨φ, hφ, hφpos, hφper, hφθ⟩ := StandardCap.exists_reparam hθ
    (fun t => by simp only [K.periodic i t]) (a := -ρ) (b := ρ) (a' := -(ρ / 2)) (b' := ρ / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun t ht => by
      have h1 : HasDerivAt (fun s => K i s 1) (deriv (fun s => K i s 1) t) t :=
        ((hcoord i 1).differentiable (by simp) t).hasDerivAt
      rw [((h1.const_mul c).arctan.const_mul 2).deriv]
      have := hmono t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      positivity)
    (by linarith [Real.arctan_lt_pi_div_two (c * K i ρ 1),
      Real.neg_pi_div_two_lt_arctan (c * K i (-ρ) 1)])
  obtain ⟨M, hM, hMv⟩ := exists_isotopic_smul (K.reparam (fun _ => φ) (fun _ => hφ)
    (fun _ => hφpos) fun _ => hφper) hc
  have hMc (j t k) : M j t k = c * K j (φ t) k := by rw [hMv]; rfl
  have harc (y : ℝ) (hy : |y| ≤ 2) : φ (2 * Real.arctan y) ∈ Icc (-(ρ / 2)) (ρ / 2) ∧
      M i (2 * Real.arctan y) 1 = y := by
    rw [abs_le] at hy
    obtain ⟨h1, h2⟩ := hφθ (2 * Real.arctan y)
      ⟨by linarith [Real.arctan_strictMono.monotone (hcn.trans hy.1)],
        by linarith [Real.arctan_strictMono.monotone (hy.2.trans hcp)]⟩
    exact ⟨h1, by rw [hMc]; exact Real.arctan_injective (by linarith)⟩
  have hcase (j t) : (∃ y, j = i ∧ |y| ≤ 2 ∧ M j t = M i (2 * Real.arctan y) ∧
      Real.cos t = Real.cos (2 * Real.arctan y)) ∨ M j t 0 ≤ -(c * η) ∨ 2 < |M j t 1| := by
    by_cases h : j = i → Real.cos (φ t) ≤ Real.cos δ
    · right; left
      rw [hMc]
      nlinarith [hfar j (φ t) h]
    push Not at h
    obtain ⟨rfl, h⟩ := h
    by_cases hy : |M j t 1| ≤ 2
    · left
      obtain ⟨k, hk⟩ := exists_int_abs_sub_lt_of_cos_lt hδ.le h
      obtain ⟨h1, h2⟩ := harc _ hy
      have h3 : φ (t - k * (2 * Real.pi)) = φ t - k * (2 * Real.pi) := by
        have := add_int_mul_two_pi_of_add_two_pi hφper (t - k * (2 * Real.pi)) k
        rw [sub_add_cancel] at this
        linarith
      have h4 : M j (t - k * (2 * Real.pi)) = M j t := (M.periodic j).sub_int_mul_eq k
      have h5 : t - k * (2 * Real.pi) = 2 * Real.arctan (M j t 1) := by
        refine (strictMono_of_deriv_pos hφpos).injective (hinc.injOn ?_ ?_ ?_)
        · rw [h3]
          exact abs_le.1 hk.le
        · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · refine mul_left_cancel₀ hc.ne' ?_
          simp only [← hMc, h2, h4]
      exact ⟨_, rfl, hy, by rw [← h5, h4], by rw [← h5, Real.cos_sub_int_mul_two_pi]⟩
    · exact .inr (.inr (not_le.1 hy))
  -- the arc is pushed onto the axis by a shear
  let χ (y : ℝ) : ℝ := Real.smoothTransition ((4 - y ^ 2) * (4 / 7))
  have hχ0 (y : ℝ) (hy : 2 ≤ |y|) : χ y = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs y])
  have hχ1 (y : ℝ) (hy : |y| ≤ 3 / 2) : χ y = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs y, abs_nonneg y])
  have hχ (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let W (y : ℝ) : EuclideanSpace ℝ (Fin 3) := χ y • !₂[M i (2 * Real.arctan y) 0, 0,
    M i (2 * Real.arctan y) 2]
  have hW : ContDiff ℝ ∞ W := by
    have h1 : ContDiff ℝ ∞ fun y => 2 * Real.arctan y := contDiff_const.mul Real.contDiff_arctan
    have h2 (k : Fin 3) : ContDiff ℝ ∞ fun y => M i (2 * Real.arctan y) k :=
      (contDiff_euclidean.1 (M.contDiff i) k).comp h1
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).smul
      (contDiff_vec3 (h2 0) contDiff_const (h2 2))
  have hW1 (y : ℝ) : W y 1 = 0 := by simp [W]
  have hcoord1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 1 :=
    contDiff_euclidean.1 contDiff_id 1
  obtain ⟨l, hl, hlv⟩ := exists_isotopic_of_ambient M (fun u v => v - u • W (v 1))
    (fun u v => v + u • W (v 1))
    (contDiff_snd.sub (contDiff_fst.smul (hW.comp (hcoord1.comp contDiff_snd))))
    (fun u _ => (contDiff_id.add ((hW.comp hcoord1).const_smul u)).differentiable (by simp))
    (fun u _ v => by simp [hW1]) (fun v => by simp)
  have hl0 (j t) : l j t 0 = M j t 0 - χ (M j t 1) * M i (2 * Real.arctan (M j t 1)) 0 := by
    simp [hlv, W]
  have hl1 (j t) : l j t 1 = M j t 1 := by simp [hlv, hW1]
  have hM0 (j t) : M j t 0 ≤ 0 := by
    rw [hMc]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hle _ _)
  have hX (y : ℝ) (hy : |y| ≤ 2) : -(c * η / 2) ≤ M i (2 * Real.arctan y) 0 := by
    obtain ⟨h1, -⟩ := harc y hy
    rw [hMc]
    nlinarith [hnear (φ (2 * Real.arctan y)) ⟨by linarith [h1.1], by linarith [h1.2]⟩]
  refine ⟨l, i, hl.symm.trans (hM.symm.trans ((isotopic_reparam _ _ _ _ _).symm.trans hK)),
    fun y hy => ?_, fun j t => ?_, fun j t hj => ?_⟩
  · obtain ⟨-, h1⟩ := harc y (by linarith)
    ext k
    fin_cases k
    · simp [hl0, h1, hχ1 y hy]
    · simp [hl1, h1]
    · simp [hlv, W, h1, hχ1 y hy]
  · rw [hl0]
    by_cases hy : 2 ≤ |M j t 1|
    · rw [hχ0 _ hy, zero_mul, sub_zero]
      exact hM0 j t
    · obtain ⟨hχa, hχb⟩ := hχ (M j t 1)
      have h1 := hX _ (not_le.1 hy).le
      rcases hcase j t with ⟨y, rfl, h2, h3, -⟩ | h2 | h2
      · rw [h3, (harc y h2).2]
        nlinarith [hM0 j (2 * Real.arctan y), hχ y]
      · nlinarith [hM0 i (2 * Real.arctan (M j t 1))]
      · exact absurd h2.le hy
  · have hn0 := PiLp.norm_apply_le (l j t) 0
    have hn1 := PiLp.norm_apply_le (l j t) 1
    rw [Real.norm_eq_abs] at hn0 hn1
    rw [hl1] at hn1
    by_cases hy : 2 ≤ |M j t 1|
    · linarith
    · obtain ⟨hχa, hχb⟩ := hχ (M j t 1)
      have h1 := hX _ (not_le.1 hy).le
      rcases hcase j t with ⟨y, hji, h2, h3, h4⟩ | h2 | h2
      · have h5 := hj hji
        rw [h4, Real.cos_two_mul, Real.cos_sq_arctan] at h5
        have h6 : 1 < |y| := by
          by_contra h
          have : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y, not_lt.1 h]
          have : 1 / 2 ≤ 1 / (1 + y ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        rw [h3, (harc y h2).2] at hn1
        linarith
      · have h3 : l j t 0 ≤ -(3 / 2) := by
          rw [hl0]
          nlinarith [hM0 i (2 * Real.arctan (M j t 1))]
        have := neg_abs_le (l j t 0)
        linarith
      · exact absurd h2.le hy

/-- A link in the half-space `x ≤ 0` is isotopic to its image under the conformal map that bends
the second coordinate axis to the unit circle of the plane `z = 0`. -/
theorem exists_isotopic_capMap (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hK : ∀ j t, K j t 0 ≤ 0) : ∃ l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsotopicB l ∧ ∀ j t, l j t = StandardCap.capMap 1 (K j t) := by
  have hσ := Real.smoothTransition.nonneg
  let c (u : ℝ) (j : Fin n) (t : ℝ) := StandardCap.capMap (Real.smoothTransition u) (K j t)
  have hper (u j) : Function.Periodic (c u j) (2 * Real.pi) := fun t => by
    simp only [c, K.periodic j t]
  have hderiv (u j t) : deriv (c u j) t ≠ 0 :=
    StandardCap.deriv_capMap_comp_ne_zero (hσ u) (K.contDiff j) (hK j) (K.deriv_ne_zero j t)
  have hinj (u i j s t) (h : c u i s = c u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    refine K.injective ?_
    rw [← StandardCap.capInv_capMap (hσ u) (hK i s), ← StandardCap.capInv_capMap (hσ u) (hK j t)]
    exact congrArg _ h
  refine ⟨ofContDiff (c 1) (fun j => StandardCap.contDiff_capMap_curve (hσ 1) (K.contDiff j) (hK j))
    (hper 1) (hderiv 1) (hinj 1), isotopic_of_curveFamily K _ c
      (fun j => StandardCap.contDiff_capMap_comp Real.smoothTransition.contDiff hσ (K.contDiff j)
        (hK j)) (fun u _ => hper u) (fun u _ => hderiv u) (fun u _ => hinj u) (fun j t => ?_)
      fun j t => rfl, fun j t => ?_⟩
  · simp only [c, Real.smoothTransition.zero, StandardCap.capMap_zero]
  · simp only [c, ofContDiff_apply, Real.smoothTransition.one]

/-- **The cap of a link.**  Every link with a component is isotopic to one of which a component is
right-capped, with all others in the half-space `x < 0`. -/
theorem exists_isRightCapped (hn : 0 < n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n), l.IsotopicB L ∧
      IsRightCapped (l i) ∧ ∀ j, j ≠ i → ∀ t, l j t 0 < 0 := by
  obtain ⟨K, i, hK, harc, hle, hnorm⟩ := exists_flat hn L
  obtain ⟨l, hl, hlv⟩ := exists_isotopic_capMap K hle
  have h32 : Real.pi / 4 < Real.arctan (3 / 2) := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  refine ⟨l, i, hl.symm.trans hK, isRightCapped_of_forall_abs_lt (l.periodic i)
    (ε := 2 * Real.arctan (3 / 2) - Real.pi / 2) (by linarith) (fun t ht => ?_) fun t h1 h2 => ?_,
    fun j hj t => ?_⟩
  · have h1 : |t / 2| < Real.arctan (3 / 2) := by
      rw [abs_div, abs_two]
      linarith
    have h2 := Real.arctan_lt_pi_div_two (3 / 2)
    have h3 : Real.arctan (Real.tan (t / 2)) = t / 2 :=
      Real.arctan_tan (by linarith [(abs_lt.1 h1).1]) (by linarith [(abs_lt.1 h1).2])
    have h4 : |Real.tan (t / 2)| ≤ 3 / 2 := by
      refine abs_le.2 ⟨Real.arctan_strictMono.le_iff_le.1 ?_, Real.arctan_strictMono.le_iff_le.1 ?_⟩
      · rw [Real.arctan_neg, h3]
        exact (abs_le.1 h1.le).1
      · rw [h3]
        exact (abs_le.1 h1.le).2
    have h5 := harc _ h4
    rw [h3, mul_div_cancel₀ t two_ne_zero] at h5
    rw [hlv, h5, StandardCap.capMap_one_tan (by linarith)]
    rfl
  · rw [hlv]
    exact StandardCap.capMap_one_apply_zero_neg (hle i t) (hnorm i t fun _ =>
      Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith))
  · rw [hlv]
    exact StandardCap.capMap_one_apply_zero_neg (hle j t) (hnorm j t fun h => absurd h hj)

end Checks.PrimeLink
