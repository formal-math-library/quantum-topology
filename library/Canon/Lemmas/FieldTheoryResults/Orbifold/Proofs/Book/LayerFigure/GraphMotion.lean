/-
Small motions of space that make a map affine near finitely many points.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.RibbonGraph.AxisGerm
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Motions of diagrams and straight germs

A motion of the open cube with compact support that keeps the coupons upward at its end moves a
diagram without changing its value.  Such a motion, as near the identity as wanted with its first
derivatives, makes a map affine near finitely many points at which its derivative is bijective.

## Main results

* `FieldTheoryResults.Orbifold.exists_motionDiagram`: the moved diagram, with the same value.
* `FieldTheoryResults.Orbifold.eventually_exists_linearisedMotion`: the motion to the affine germs.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Metric RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

/-- **A motion of the open cube that ends upward keeps the value.** -/
theorem exists_motionDiagram {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A B : Boundary C}
    (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B)
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hKc : IsCompact K) (hK : K ⊆ openCube)
    (h0 : ∀ x, G 0 x = x) (hid : ∀ t, ∀ x ∉ K, G t x = x) (hinj : ∀ t, Function.Injective (G t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (G 1) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    ∃ E : Diagram A B, E.figure = D.figure.map (G 1) ∧
      E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  obtain ⟨E, hE, hfig⟩ := D.exists_isDeformableTo_of_motion hG hKc hK h0 hid hinj hdet hup
  exact ⟨E, hfig, (hE.presentedVal_eq hθ hA hB).symm⟩

/-- A linear map of space nearer than `1` to the identity keeps the orientation. -/
theorem det3_pos_of_norm_sub_id_lt {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (h : ‖L - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ < 1) :
    0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) := by
  set A := L - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)
  set M := fun s : ℝ => ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + s • A
  set d := fun s : ℝ => det3 (M s (1, 0, 0)) (M s (0, 1, 0)) (M s (0, 0, 1))
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, d s ≠ 0 := fun s hs h0 => by
    have hd : LinearMap.det (M s : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = 0 := (det3_eq_det _).symm.trans h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero hd).ne'
    have hle : ‖v‖ ≤ ‖A‖ * ‖v‖ := by
      have e : v = -(s • A v) := eq_neg_of_add_eq_zero_left (hv : v + s • A v = 0)
      calc ‖v‖ = s * ‖A v‖ := by
            rw [congrArg norm e, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ ‖A v‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
        _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    nlinarith [norm_pos_iff.2 hv0]
  have hcont : Continuous d := by simp only [d, M, det3]; fun_prop
  have h0 : (0 : ℝ) < d 0 := by simp [d, M, det3]
  have h1 : L = M 1 := by simp [M, A]
  rw [h1]
  by_contra hle
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (d 1) (d 0) from ⟨not_lt.1 hle, h0.le⟩)
  exact hne s hs hs0

variable {ι : Type*} [Finite ι] {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ι → ℝ × ℝ × ℝ}

/-- **A map of space is made affine near finitely many points by a small motion.**  The support is
as near the images of the points as wanted and the motion as near the identity as wanted, with its
first derivatives. -/
theorem eventually_exists_linearisedMotion (hf : ∀ i, ∀ᶠ x in 𝓝 (q i), ContDiffAt ℝ ∞ f x)
    (hb : ∀ i, Bijective (fderiv ℝ f (q i))) (hq : Function.Injective fun i => f (q i))
    {V : Set (ℝ × ℝ × ℝ)} (hV : ∀ i, V ∈ 𝓝 (f (q i))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, ‖G t x - x‖ ≤ ε ∧
        ‖fderiv ℝ (G t) x - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε) ∧
      (∀ t i, G t (f (q i)) = f (q i)) ∧
      ∀ i, ∀ x ∈ closedBall (q i) r, G 1 (f x) = f (q i) + fderiv ℝ f (q i) (x - q i) := by
  have := Fintype.ofFinite ι
  let β : ContDiffBump (0 : ℝ × ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨B, hB⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((β.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set η := min ε (1 / 2) / (1 + 2 * B)
  have hη : 0 < η := div_pos (lt_min hε (by norm_num)) (by positivity)
  set c := fun i => f (q i)
  -- the correction that carries the map to its affine germ
  have hloc : ∀ i, ∃ h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, h (c i) = 0 ∧
      (∀ᶠ y in 𝓝 (c i), ContDiffAt ℝ ∞ h y ∧ ‖h y‖ ≤ η * ‖y - c i‖ ∧ ‖fderiv ℝ h y‖ ≤ η) ∧
      ∀ᶠ x in 𝓝 (q i), f x + h (f x) = c i + fderiv ℝ f (q i) (x - q i) := fun i => by
    have hd := ((hf i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    obtain ⟨Φ, hqΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (hf i) hd (hb i)
    set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Φ.symm.toFun
    have hct : c i ∈ Φ.target := by
      show f (q i) ∈ _
      rw [hΦ hqΦ]
      exact Φ.map_source hqΦ
    have hgf : ∀ x ∈ Φ.source, g (f x) = x := fun x hx => by
      rw [hΦ hx]
      exact Φ.left_inv hx
    set h := fun y => c i + fderiv ℝ f (q i) (g y - q i) - y
    have hs : ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ h y := fun y hy => by
      have hg : ContDiffAt ℝ ∞ g y :=
        (contMDiffOn_iff_contDiffOn.1 Φ.symm.contMDiffOn_toFun).contDiffAt
          (Φ.open_target.mem_nhds hy)
      exact (contDiffAt_const.add (((fderiv ℝ f (q i)).contDiff.contDiffAt).comp y
        (hg.sub contDiffAt_const))).sub contDiffAt_id
    have h0 : h (c i) = 0 := by simp [h, c, hgf _ hqΦ]
    have hd0 : fderiv ℝ h (c i) = 0 := by
      have hgd : HasFDerivAt g (fderiv ℝ g (c i)) (c i) :=
        (((contMDiffOn_iff_contDiffOn.1 Φ.symm.contMDiffOn_toFun).contDiffAt
          (Φ.open_target.mem_nhds hct)).differentiableAt (by simp)).hasFDerivAt
      have hcomp : (fderiv ℝ f (q i)).comp (fderiv ℝ g (c i)) =
          ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
        refine (((show g (c i) = q i from hgf _ hqΦ) ▸ hd : HasFDerivAt f _ (g (c i))).comp (c i)
          hgd).unique ((hasFDerivAt_id (c i)).congr_of_eventuallyEq ?_)
        filter_upwards [Φ.open_target.mem_nhds hct] with y hy
        show f (g y) = y
        exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
      refine HasFDerivAt.fderiv (((((fderiv ℝ f (q i)).hasFDerivAt.comp (c i)
        (hgd.sub_const (q i))).const_add (c i)).sub (hasFDerivAt_id (c i))).congr_fderiv ?_)
      rw [hcomp, sub_self]
    have hder : ∀ᶠ y in 𝓝 (c i), ‖fderiv ℝ h y‖ ≤ η := by
      have hon : ContDiffOn ℝ ∞ h Φ.target := fun y hy => (hs y hy).contDiffWithinAt
      filter_upwards [((hon.continuousOn_fderiv_of_isOpen Φ.open_target (by simp)).continuousAt
        (Φ.open_target.mem_nhds hct)).eventually (closedBall_mem_nhds _ hη)] with y hy
      rwa [dist_eq_norm, hd0, sub_zero] at hy
    refine ⟨h, h0, ?_, ?_⟩
    · filter_upwards [Φ.open_target.mem_nhds hct, hder,
        (((hs _ hct).differentiableAt (by simp)).hasFDerivAt.isLittleO).bound hη]
        with y hy hy' hy''
      refine ⟨hs y hy, ?_, hy'⟩
      simpa [h0, hd0] using hy''
    · filter_upwards [Φ.open_source.mem_nhds hqΦ] with x hx
      simp [h, hgf x hx]
  choose h hh0 hh haff using hloc
  have hfd : ∀ i, HasFDerivAt f (fderiv ℝ f (q i)) (q i) := fun i =>
    ((hf i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨M, hM⟩ := (finite_range fun i => ‖fderiv ℝ f (q i)‖ + 1).bddAbove
  set R := max M 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ i, ∀ y ∈ closedBall (c i) (3 * (R * r)), y ∈ V ∧
      ContDiffAt ℝ ∞ (h i) y ∧ ‖h i y‖ ≤ η * ‖y - c i‖ ∧ ‖fderiv ℝ (h i) y‖ ≤ η) ∧
      (∀ i, ∀ x ∈ closedBall (q i) r, dist (f x) (c i) ≤ R * r ∧
        f x + h i (f x) = c i + fderiv ℝ f (q i) (x - q i)) ∧
      (∀ i j, i ≠ j → 6 * (R * r) < dist (c i) (c j)) ∧ R * r ≤ 1 / 2 := by
    refine (eventually_all.2 fun i => ?_).and ((eventually_all.2 fun i => ?_).and
      ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and ?_))
    · obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.eventually_iff.1
        (Filter.Eventually.and (hV i) (hh i))
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < δ / (3 * R) by positivity))]
        with r (hr : r ≤ δ / (3 * R)) y hy
      rw [le_div_iff₀ (by positivity)] at hr
      exact hball (closedBall_subset_closedBall (by linarith) hy)
    · have hlip : ∀ᶠ x in 𝓝 (q i), dist (f x) (c i) ≤ R * dist x (q i) := by
        filter_upwards [(hfd i).isLittleO.bound one_pos] with x hx
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖f x - c i‖ ≤ ‖f x - f (q i) - fderiv ℝ f (q i) (x - q i)‖ +
              ‖fderiv ℝ f (q i) (x - q i)‖ := norm_le_norm_sub_add _ _
          _ ≤ 1 * ‖x - q i‖ + ‖fderiv ℝ f (q i)‖ * ‖x - q i‖ :=
              add_le_add hx ((fderiv ℝ f (q i)).le_opNorm _)
          _ ≤ R * ‖x - q i‖ := by
              rw [← add_mul, add_comm]
              exact mul_le_mul_of_nonneg_right ((hM (mem_range_self i)).trans (le_max_left _ _))
                (norm_nonneg _)
      obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 (hlip.and (haff i))
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hδ)] with r (hr : r ≤ δ) x hx
      obtain ⟨h₁, h₂⟩ := hball (closedBall_subset_closedBall hr hx)
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) hR.le), h₂⟩
    · by_cases hij : i = j
      · exact Eventually.of_forall fun r h => absurd hij h
      · have hd := dist_pos.2 fun e => hij (hq e)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds
          (show (0 : ℝ) < dist (c i) (c j) / (6 * R) by positivity))]
          with r (hr : r < dist (c i) (c j) / (6 * R)) _
        rw [lt_div_iff₀ (by positivity)] at hr
        linarith
    · filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / (2 * R) by positivity))]
        with r (hr : r ≤ 1 / (2 * R))
      rw [le_div_iff₀ (by positivity)] at hr
      linarith
  filter_upwards [hsmall, self_mem_nhdsWithin] with r ⟨hin, himg, hapart, hρ1⟩ (hr : 0 < r)
  set ρ := R * r
  have hρ : 0 < ρ := mul_pos hR hr
  set χ : ι → ℝ × ℝ × ℝ → ℝ := fun i y => β (ρ⁻¹ • (y - c i))
  set w : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun i y => χ i y • h i y
  have hscale : ∀ (y : ℝ × ℝ × ℝ) i, ‖ρ⁻¹ • (y - c i)‖ = dist y (c i) / ρ := fun y i => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), dist_eq_norm, inv_mul_eq_div]
  have hout : ∀ i y, 2 * ρ ≤ dist y (c i) → w i y = 0 := fun i y hy => by
    simp [w, χ, β.zero_of_le_dist (x := ρ⁻¹ • (y - c i))
      (by rwa [dist_zero_right, hscale, le_div_iff₀ hρ])]
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i =>
    β.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)
  have hsub : ∀ i, closedBall (c i) (2 * ρ) ⊆ closedBall (c i) (3 * ρ) := fun i =>
    closedBall_subset_closedBall (by linarith)
  have hflat : ∀ i y, y ∉ closedBall (c i) (2 * ρ) → w i =ᶠ[𝓝 y] 0 := fun i y hy => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with x hx
    exact hout i x (le_of_lt (not_le.1 fun h => hx (mem_closedBall.2 h)))
  have hws : ∀ i, ContDiff ℝ ∞ (w i) := fun i => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ closedBall (c i) (2 * ρ)
    · exact (hχs i).contDiffAt.smul (hin i y (hsub i hy)).2.1
    · exact (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq (hflat i y hy)
  -- each correction is small with its derivative
  have hwd : ∀ i y, ‖w i y‖ ≤ ε ∧ ‖fderiv ℝ (w i) y‖ ≤ min ε (1 / 2) := fun i y => by
    by_cases hy : y ∈ closedBall (c i) (2 * ρ)
    · obtain ⟨-, hsm, hval, hder⟩ := hin i y (hsub i hy)
      have hval' : ‖h i y‖ ≤ η * (2 * ρ) :=
        hval.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) hη.le)
      have hη' : η ≤ ε := (div_le_self (le_min hε.le (by norm_num)) (by linarith)).trans
        (min_le_left _ _)
      refine ⟨?_, ?_⟩
      · calc ‖w i y‖ ≤ 1 * ‖h i y‖ := by
              rw [norm_smul, Real.norm_of_nonneg β.nonneg]
              exact mul_le_mul_of_nonneg_right β.le_one (norm_nonneg _)
          _ ≤ η * 1 := by
              rw [one_mul]
              exact hval'.trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
          _ ≤ ε := by rw [mul_one]; exact hη'
      · have hχd : HasFDerivAt (χ i) ((fderiv ℝ β (ρ⁻¹ • (y - c i))).comp
            (ρ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) y :=
          ((β.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp y
            (((hasFDerivAt_id y).sub_const (c i)).const_smul ρ⁻¹)
        rw [show fderiv ℝ (w i) y = _ from
          (hχd.smul (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg β.nonneg, ContinuousLinearMap.norm_smulRight_apply]
        have h₁ : χ i y * ‖fderiv ℝ (h i) y‖ ≤ 1 * η :=
          mul_le_mul β.le_one hder (norm_nonneg _) zero_le_one
        have h₂ : ‖(fderiv ℝ β (ρ⁻¹ • (y - c i))).comp
            (ρ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))‖ ≤ B * ρ⁻¹ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hB _) ?_ (norm_nonneg _) hB0)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
          exact mul_le_of_le_one_right (inv_nonneg.2 hρ.le) ContinuousLinearMap.norm_id_le
        refine (add_le_add h₁ (mul_le_mul h₂ hval' (norm_nonneg _) (by positivity))).trans_eq ?_
        rw [show B * ρ⁻¹ * (η * (2 * ρ)) = η * (2 * B) by field_simp, one_mul]
        exact (show η + η * (2 * B) = η * (1 + 2 * B) by ring).trans
          (div_mul_cancel₀ _ (by positivity))
    · rw [(hflat i y hy).eq_of_nhds, (hflat i y hy).fderiv_eq]
      simp [hε.le]
  -- at most one correction acts at a point
  set W := fun y => ∑ i, w i y
  have hone : ∀ y, ∃ j : Option ι, (∀ i, j ≠ some i → y ∉ closedBall (c i) (2 * ρ)) := fun y => by
    by_cases hy : ∃ i, y ∈ closedBall (c i) (2 * ρ)
    · obtain ⟨i, hi⟩ := hy
      refine ⟨some i, fun k hk hk' => ?_⟩
      have := hapart k i fun e => hk (e ▸ rfl)
      linarith [dist_triangle_left (c k) (c i) y, mem_closedBall.1 hi, mem_closedBall.1 hk']
    · exact ⟨none, fun k _ hk => hy ⟨k, hk⟩⟩
  have hWs : ContDiff ℝ ∞ W := ContDiff.sum fun i _ => hws i
  have hWd : ∀ y, ‖W y‖ ≤ ε ∧ ‖fderiv ℝ W y‖ ≤ min ε (1 / 2) := fun y => by
    rw [show fderiv ℝ W y = ∑ i, fderiv ℝ (w i) y from
      fderiv_fun_sum fun i _ => (hws i).differentiable (by simp) y]
    obtain ⟨j, hj⟩ := hone y
    rcases j with _ | i <;> simp only [W]
    · rw [Finset.sum_eq_zero fun i _ => (hflat i y (hj i nofun)).eq_of_nhds,
        Finset.sum_eq_zero fun i _ =>
          ((hflat i y (hj i nofun)).fderiv_eq.trans (fderiv_const_apply 0))]
      simp [hε.le]
    · rw [show ∑ k, w k y = w i y from Finset.sum_eq_single i (fun k _ hk =>
          (hflat k y (hj k fun e => hk (Option.some_injective _ e).symm)).eq_of_nhds) (by simp),
        Finset.sum_eq_single i (fun k _ hk =>
          ((hflat k y (hj k fun e => hk (Option.some_injective _ e).symm)).fderiv_eq.trans
            (fderiv_const_apply 0))) (by simp)]
      exact hwd i y
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t y => y + Real.smoothTransition t • W y
  have hGd : ∀ t y, HasFDerivAt (G t) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) +
      Real.smoothTransition t • fderiv ℝ W y) y := fun t y =>
    (hasFDerivAt_id y).add
      ((hWs.differentiable (by simp) y).hasFDerivAt.const_smul (Real.smoothTransition t))
  have hT : ∀ t {a : ℝ}, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E),
      ‖v‖ ≤ a → ‖Real.smoothTransition t • v‖ ≤ a := fun t a E _ _ v hv => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans hv
  have hmid : ∀ i, c i ∈ closedBall (c i) ρ := fun i => mem_closedBall_self hρ.le
  have hsingle : ∀ i y, y ∈ closedBall (c i) ρ → W y = h i y := fun i y hy => by
    have hβ : χ i y = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, hscale, div_le_iff₀ hρ, one_mul]
      exact mem_closedBall.1 hy)
    refine (Finset.sum_eq_single i (fun k _ hk => hout k y ?_) (by simp)).trans ?_
    · linarith [hapart k i hk, dist_triangle_left (c k) (c i) y, mem_closedBall.1 hy]
    · simp [w, hβ]
  refine ⟨G, ⋃ i, closedBall (c i) (2 * ρ), ?_, isCompact_iUnion fun i => isCompact_closedBall _ _,
    iUnion_subset fun i y hy => (hin i y (hsub i hy)).1, fun x => by simp [G], fun t x hx => ?_,
    fun t x x' e => ?_, fun t x => det3_pos_of_norm_sub_id_lt ?_,
    fun t x => ⟨?_, ?_⟩, fun t i => ?_, fun i x hx => ?_⟩
  · exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hWs.comp contDiff_snd))
  · rw [mem_iUnion, not_exists] at hx
    simp [G, W, fun i => hout i x (le_of_lt (not_le.1 fun h => hx i (mem_closedBall.2 h)))]
  · have hlip : ‖W x - W x'‖ ≤ 1 / 2 * ‖x - x'‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hWs.differentiable (by simp) y)
        (fun y _ => (hWd y).2.trans (min_le_right _ _)) (mem_univ x') (mem_univ x)
    have e' : x - x' = Real.smoothTransition t • (W x' - W x) := by
      simp only [G] at e
      rw [smul_sub, sub_eq_sub_iff_add_eq_add, e, add_comm]
    have hle := hT t _ (W x' - W x) ((norm_sub_rev _ _).trans_le hlip)
    rw [← e'] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · rw [(hGd t x).fderiv, add_sub_cancel_left]
    exact (hT t _ _ ((hWd x).2.trans (min_le_right _ _))).trans_lt (by norm_num)
  · simp only [G, add_sub_cancel_left]
    exact hT t _ _ (hWd x).1
  · rw [(hGd t x).fderiv, add_sub_cancel_left]
    exact hT t _ _ ((hWd x).2.trans (min_le_left _ _))
  · simp only [G]
    rw [show W (f (q i)) = 0 from (hsingle i _ (hmid i)).trans (hh0 i), smul_zero, add_zero]
  · obtain ⟨hd, ha⟩ := himg i x hx
    simp only [G, Real.smoothTransition.one, one_smul]
    rw [hsingle i _ (mem_closedBall.2 hd)]
    exact ha

end FieldTheoryResults.Orbifold

end
