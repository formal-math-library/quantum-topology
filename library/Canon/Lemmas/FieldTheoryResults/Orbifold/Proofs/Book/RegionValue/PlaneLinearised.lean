/-
Maps of the plane that keep the depth, made affine near finitely many points.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Recentring
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A map of the plane made affine near finitely many points

A smooth map of an open set of the plane that keeps the depth and grows across follows a path of
such maps, constant outside small squares about finitely many points, at whose end it is affine on
smaller squares.  On the way the image of every square stays, and so does injectivity.

## Main results

* `FieldTheoryResults.Orbifold.eventually_exists_linearisedPath`: the path.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {ι : Type*} [Finite ι] {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ}

/-- **A map that keeps the depth is made affine near finitely many points** along a path of such
maps, for all small radii. -/
theorem eventually_exists_linearisedPath (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hfst : ∀ p ∈ U, (f p).1 = p.1) (hpos : ∀ p ∈ U, 0 < (fderiv ℝ f p (0, 1)).2)
    {q : ι → ℝ × ℝ} (hq : ∀ i, q i ∈ U) (hqi : Function.Injective q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ P : ℝ → ℝ × ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => P z.1 z.2) (univ ×ˢ U) ∧
      (∀ p, P 0 p = f p) ∧
      (∀ t, ∀ p ∈ U, (P t p).1 = p.1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
        0 < (fderiv ℝ (P t) p (0, 1)).2 ∧ 0 < (fderiv ℝ (P t) p).det) ∧
      (∀ t p, (∀ i, 2 * r ≤ dist p (q i)) → P t p = f p) ∧
      (∀ i, ∀ p ∈ closedBall (q i) r, P 1 p = f (q i) + fderiv ℝ f (q i) (p - q i)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ closedBall (q i) (2 * r),
        P t p ∈ f '' closedBall (q i) (2 * r)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (P t) U (f '' U) ∧ (InjOn f U → InjOn (P t) U) := by
  have := Fintype.ofFinite ι
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨B, hB⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((β.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hd : ∀ p ∈ U, HasFDerivAt f (fderiv ℝ f p) p := fun p hp =>
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  -- the derivatives keep the depth
  have hdfst : ∀ p ∈ U, ∀ v, (fderiv ℝ f p v).1 = v.1 := fun p hp v => by
    have h := ((hd p hp).fst.congr_of_eventuallyEq ((hU.eventually_mem hp).mono
      fun x hx => (hfst x hx).symm)).unique hasFDerivAt_fst
    exact DFunLike.congr_fun h v
  -- one radius for every point
  set ε : ι → ℝ := fun i => (fderiv ℝ f (q i) (0, 1)).2 / (4 * (1 + B))
  have hε : ∀ i, 0 < ε i := fun i => div_pos (hpos _ (hq i)) (by positivity)
  have hnear : ∀ i, ∀ᶠ p in 𝓝 (q i), p ∈ U ∧
      ‖f p - f (q i) - fderiv ℝ f (q i) (p - q i)‖ ≤ ε i * ‖p - q i‖ ∧
      ‖fderiv ℝ f p - fderiv ℝ f (q i)‖ ≤ ε i := fun i =>
    (hU.eventually_mem (hq i)).and ((((hd _ (hq i)).isLittleO).bound (hε i)).and
      ((((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
        (hU.mem_nhds (hq i))).eventually (closedBall_mem_nhds _ (hε i))).mono
          fun p hp => mem_closedBall_iff_norm.1 hp))
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ i, ∀ p ∈ closedBall (q i) (3 * r), p ∈ U ∧
      ‖f p - f (q i) - fderiv ℝ f (q i) (p - q i)‖ ≤ ε i * ‖p - q i‖ ∧
      ‖fderiv ℝ f p - fderiv ℝ f (q i)‖ ≤ ε i) ∧
      ∀ i j, i ≠ j → 6 * r < dist (q i) (q j) := by
    refine (eventually_all.2 fun i => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    · obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 (hnear i)
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < δ / 3 by linarith))]
        with r (hr : r ≤ δ / 3) p hp
      exact hball (closedBall_subset_closedBall (by linarith) hp)
    · by_cases hij : i = j
      · exact Eventually.of_forall fun r h => absurd hij h
      · have h := dist_pos.2 fun e => hij (hqi e)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds
          (show (0 : ℝ) < dist (q i) (q j) / 6 by linarith))]
          with r (hr : r < dist (q i) (q j) / 6) _
        linarith
  filter_upwards [hsmall, self_mem_nhdsWithin] with r ⟨hin, hapart⟩ (hr : 0 < r)
  set χ : ι → ℝ × ℝ → ℝ := fun i p => β (r⁻¹ • (p - q i))
  set H : ι → ℝ × ℝ → ℝ × ℝ := fun i p => f (q i) + fderiv ℝ f (q i) (p - q i) - f p
  set P : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => f p + ∑ i, (t * χ i p) • H i p
  have hscale : ∀ (p : ℝ × ℝ) i, ‖r⁻¹ • (p - q i)‖ = dist p (q i) / r := fun p i => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), dist_eq_norm, inv_mul_eq_div]
  have hχout : ∀ i p, 2 * r ≤ dist p (q i) → χ i p = 0 := fun i p h =>
    β.zero_of_le_dist (by rwa [dist_zero_right, hscale, le_div_iff₀ hr])
  have hχone : ∀ i p, p ∈ closedBall (q i) r → χ i p = 1 := fun i p h =>
    β.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, hscale, div_le_iff₀ hr, one_mul]
      exact mem_closedBall.1 h)
  have hsingle : ∀ t i p, p ∈ closedBall (q i) (3 * r) →
      P t p = f p + (t * χ i p) • H i p := fun t i p hp => by
    show f p + ∑ k, (t * χ k p) • H k p = _
    refine congrArg (f p + ·) (Finset.sum_eq_single i (fun k _ hk => ?_) (by simp))
    rw [hχout k p ?_, mul_zero, zero_smul]
    linarith [hapart k i hk, dist_triangle_left (q k) (q i) p, mem_closedBall.1 hp]
  have hout : ∀ t p, (∀ i, 2 * r ≤ dist p (q i)) → P t p = f p := fun t p hp => by
    simp [P, fun i => hχout i p (hp i)]
  have hsub : ∀ i, closedBall (q i) (2 * r) ⊆ closedBall (q i) (3 * r) := fun i =>
    closedBall_subset_closedBall (by linarith)
  have hfirst : ∀ t, ∀ p ∈ U, (P t p).1 = p.1 := fun t p hp => by
    simp [P, H, Prod.fst_sum, hfst _ hp, hfst _ (hq _), hdfst _ (hq _)]
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i =>
    β.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => P z.1 z.2) (univ ×ˢ U) := by
    have hf2 : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => f z.2) (univ ×ˢ U) :=
      hf.comp contDiffOn_snd fun z hz => hz.2
    exact hf2.add (ContDiffOn.sum fun i _ =>
      (contDiffOn_fst.mul ((hχs i).comp contDiff_snd).contDiffOn).smul
        ((contDiff_const.add ((fderiv ℝ f (q i)).contDiff.comp
          (contDiff_snd.sub contDiff_const))).contDiffOn.sub hf2))
  have hPd : ∀ t, ∀ p ∈ U, DifferentiableAt ℝ (P t) p := fun t p hp =>
    ((hsm.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hp⟩)).comp p
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  -- the path grows across
  have hgrow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, 0 < (fderiv ℝ (P t) p (0, 1)).2 := fun t ht p hp => by
    by_cases hball : ∃ i, p ∈ closedBall (q i) (2 * r)
    · obtain ⟨i, hi⟩ := hball
      obtain ⟨-, hval, hder⟩ := hin i p (hsub i hi)
      have hχd : HasFDerivAt (χ i)
          ((fderiv ℝ β (r⁻¹ • (p - q i))).comp (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
        ((β.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp p
          (((hasFDerivAt_id p).sub_const (q i)).const_smul r⁻¹)
      have hPi : HasFDerivAt (P t) (fderiv ℝ f p + ((t * χ i p) •
          (fderiv ℝ f (q i) - fderiv ℝ f p) + (t • (fderiv ℝ β (r⁻¹ • (p - q i))).comp
            (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))).smulRight (H i p))) p := by
        refine ((hd p hp).add ((hχd.const_mul t).smul ((((fderiv ℝ f (q i)).hasFDerivAt.comp p
          ((hasFDerivAt_id p).sub_const (q i))).const_add (f (q i))).sub (hd p hp))
          )).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds p (show 0 < r from hr)] with x hx
        exact hsingle t i x (mem_closedBall.2 (by
          linarith [dist_triangle x p (q i), mem_ball.1 hx, mem_closedBall.1 hi]))
      rw [hPi.fderiv]
      set A := fderiv ℝ f p (0, 1)
      set A₀ := fderiv ℝ f (q i) (0, 1)
      set b := fderiv ℝ β (r⁻¹ • (p - q i)) (r⁻¹ • ((0 : ℝ), (1 : ℝ)))
      show 0 < A.2 + (t * χ i p * (A₀.2 - A.2) + t * b * (H i p).2)
      have hA : |A.2 - A₀.2| ≤ ε i := by
        refine le_trans ((norm_snd_le _).trans ((fderiv ℝ f p - fderiv ℝ f (q i)).le_opNorm _)) ?_
        simpa [Prod.norm_def] using hder
      have hb : |b| ≤ B / r := by
        refine le_trans ((fderiv ℝ β _).le_opNorm _) ((mul_le_mul_of_nonneg_right (hB _)
          (norm_nonneg _)).trans_eq ?_)
        simp [Prod.norm_def, hr.le, div_eq_mul_inv]
      have hH : |(H i p).2| ≤ ε i * (2 * r) := by
        refine le_trans (norm_snd_le (H i p)) ?_
        rw [show H i p = -(f p - f (q i) - fderiv ℝ f (q i) (p - q i)) by simp only [H]; abel,
          norm_neg]
        exact hval.trans (mul_le_mul_of_nonneg_left
          ((dist_eq_norm _ _).symm.trans_le (mem_closedBall.1 hi)) (hε i).le)
      have hw : |t * χ i p * (A₀.2 - A.2)| ≤ ε i := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg ht.1 β.nonneg), abs_sub_comm]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (mul_le_one₀ ht.2 β.nonneg β.le_one)).trans hA
      have hbH : |t * b * (H i p).2| ≤ B * (ε i * 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht.1, mul_assoc]
        refine (mul_le_of_le_one_left (by positivity) ht.2).trans
          ((mul_le_mul hb hH (abs_nonneg _) (by positivity)).trans_eq ?_)
        field_simp
      have he : ε i * (4 * (1 + B)) = A₀.2 := div_mul_cancel₀ _ (by positivity)
      nlinarith [abs_le.1 hA, abs_le.1 hw, abs_le.1 hbH, hε i, mul_nonneg hB0 (hε i).le]
    · rw [show fderiv ℝ (P t) p = fderiv ℝ f p from Filter.EventuallyEq.fderiv_eq ?_]
      · exact hpos p hp
      · filter_upwards [(isOpen_biInter_finset fun (i : ι) (_ : i ∈ Finset.univ) =>
          isClosed_closedBall.isOpen_compl).mem_nhds (show p ∈ ⋂ i ∈ Finset.univ,
            (closedBall (q i) (2 * r))ᶜ by simpa using hball)] with x hx
        simp only [mem_iInter, mem_compl_iff, mem_closedBall, Finset.mem_univ, true_implies,
          not_le] at hx
        exact hout t x fun i => (hx i).le
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ a, |a - (q i).1| ≤ 2 * r →
      StrictMonoOn (fun y => (P t (a, y)).2) (Icc ((q i).2 - 2 * r) ((q i).2 + 2 * r)) ∧
      ∀ y ∈ Icc ((q i).2 - 2 * r) ((q i).2 + 2 * r), (a, y) ∈ closedBall (q i) (2 * r) :=
    fun t ht i a ha => by
    have hbox : ∀ y ∈ Icc ((q i).2 - 2 * r) ((q i).2 + 2 * r),
        (a, y) ∈ closedBall (q i) (2 * r) := fun y hy => by
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le ha (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hder : ∀ y ∈ Icc ((q i).2 - 2 * r) ((q i).2 + 2 * r),
        HasDerivAt (fun y => (P t (a, y)).2) (fderiv ℝ (P t) (a, y) (0, 1)).2 y := fun y hy =>
      ((hPd t _ (hin i _ (hsub i (hbox y hy))).1).hasFDerivAt.snd).comp_hasDerivAt y
        ((hasDerivAt_const y a).prodMk (hasDerivAt_id y))
    refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y hy => (hder y hy).continuousAt.continuousWithinAt) (fun y hy => ?_), hbox⟩
    rw [(hder y (interior_subset hy)).deriv]
    exact hgrow t ht _ (hin i _ (hsub i (hbox y (interior_subset hy)))).1
  have hcoord : ∀ (i : ι) (p : ℝ × ℝ), p ∈ closedBall (q i) (2 * r) →
      |p.1 - (q i).1| ≤ 2 * r ∧ p.2 ∈ Icc ((q i).2 - 2 * r) ((q i).2 + 2 * r) := fun i p hp => by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hp
    exact ⟨hp.1, by linarith [(abs_le.1 hp.2).1], by linarith [(abs_le.1 hp.2).2]⟩
  have himage : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ closedBall (q i) (2 * r),
      P t p ∈ f '' closedBall (q i) (2 * r) := fun t ht i p hp => by
    obtain ⟨ha, hy⟩ := hcoord i p hp
    obtain ⟨hmono, hbox⟩ := hline t ht i p.1 ha
    have hend : ∀ y ∈ Icc ((q i).2 - 2 * r) ((q i).2 + 2 * r), 2 * r ≤ |y - (q i).2| →
        P t (p.1, y) = f (p.1, y) := fun y hy' h => by
      rw [hsingle t i _ (hsub i (hbox y hy')), hχout i _ (h.trans ?_), mul_zero, zero_smul,
        add_zero]
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    have hle : (q i).2 - 2 * r ≤ (q i).2 + 2 * r := by linarith
    have hlo := hend _ (left_mem_Icc.2 hle)
      (by rw [sub_sub_cancel_left, abs_neg]; exact le_abs_self _)
    have hhi := hend _ (right_mem_Icc.2 hle) (by rw [add_sub_cancel_left]; exact le_abs_self _)
    have hcont : ContinuousOn (fun y => (f (p.1, y)).2)
        (Icc ((q i).2 - 2 * r) ((q i).2 + 2 * r)) :=
      continuous_snd.comp_continuousOn (hf.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun y hy' => (hin i _ (hsub i (hbox y hy'))).1)
    obtain ⟨y, hy', e⟩ := intermediate_value_Icc hle hcont
      (show (P t p).2 ∈ Icc (f (p.1, (q i).2 - 2 * r)).2 (f (p.1, (q i).2 + 2 * r)).2 by
        rw [← hlo, ← hhi]
        exact ⟨hmono.monotoneOn (left_mem_Icc.2 hle) hy hy.1,
          hmono.monotoneOn hy (right_mem_Icc.2 hle) hy.2⟩)
    exact ⟨(p.1, y), hbox y hy', Prod.ext ((hfst _ (hin i _ (hsub i (hbox y hy'))).1).trans
      (hfirst t p (hin i p (hsub i hp)).1).symm) e⟩
  refine ⟨P, hsm, fun p => by simp [P], hfirst, fun t ht p hp => ⟨hgrow t ht p hp, ?_⟩, hout,
    fun i p hp => ?_, himage, fun t ht => ⟨fun p hp => ?_, fun hinj p hp p' hp' e => ?_⟩⟩
  · have hg : DifferentiableAt ℝ (fun x => (P t x).2) p := (hPd t p hp).snd
    rw [Filter.EventuallyEq.fderiv_eq ((hU.eventually_mem hp).mono fun x hx =>
        Prod.ext (hfirst t x hx) rfl : P t =ᶠ[𝓝 p] fun x => (x.1, (P t x).2)),
      det_fderiv_keep_fst hg (show HasDerivAt (fun y => (P t (p.1, y)).2)
        (fderiv ℝ (P t) p (0, 1)).2 p.2 from HasFDerivAt.comp_hasDerivAt (f := fun y => (p.1, y))
          (l := fun x : ℝ × ℝ => (P t x).2) p.2 (hPd t p hp).hasFDerivAt.snd
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))]
    exact hgrow t ht p hp
  · rw [hsingle 1 i p (closedBall_subset_closedBall (by linarith) hp), hχone i p hp, mul_one,
      one_smul, add_sub_cancel]
  · by_cases hball : ∃ i, p ∈ closedBall (q i) (2 * r)
    · obtain ⟨i, hi⟩ := hball
      obtain ⟨x, hx, ex⟩ := himage t ht i p hi
      exact ⟨x, (hin i x (hsub i hx)).1, ex⟩
    · push Not at hball
      exact ⟨p, hp, (hout t p fun i => (not_le.1 (hball i)).le).symm⟩
  · -- two points with one image lie on one segment across
    have key : ∀ x ∈ U, ∀ x' ∈ U, P t x = P t x' →
        ∀ i, x ∈ closedBall (q i) (2 * r) → x' ∈ closedBall (q i) (2 * r) → x = x' :=
      fun x hx x' hx' e i hi hi' => by
        have e₁ : x.1 = x'.1 := (hfirst t x hx).symm.trans ((congrArg Prod.fst e).trans
          (hfirst t x' hx'))
        refine Prod.ext e₁ ((hline t ht i x.1 (hcoord i x hi).1).1.injOn (hcoord i x hi).2
          (hcoord i x' hi').2 ?_)
        show (P t (x.1, x.2)).2 = (P t (x.1, x'.2)).2
        exact (congrArg Prod.snd e).trans (by rw [e₁])
    have hmove : ∀ x ∈ U, ∀ x' ∈ U, P t x = P t x' →
        ∀ i, x ∈ closedBall (q i) (2 * r) → x' ∈ closedBall (q i) (2 * r) :=
      fun x hx x' hx' e i hi => by
        obtain ⟨z, hz, ez⟩ := himage t ht i x hi
        by_cases hball : ∃ j, x' ∈ closedBall (q j) (2 * r)
        · obtain ⟨j, hj⟩ := hball
          obtain ⟨z', hz', ez'⟩ := himage t ht j x' hj
          obtain rfl := hinj (hin i z (hsub i hz)).1 (hin j z' (hsub j hz')).1
            (ez.trans (e.trans ez'.symm))
          by_contra hne
          have := hapart i j fun h => hne (h ▸ hj)
          linarith [dist_triangle_left (q i) (q j) z, mem_closedBall.1 hz, mem_closedBall.1 hz']
        · push Not at hball
          rwa [← hinj (hin i z (hsub i hz)).1 hx'
            ((ez.trans e).trans (hout t x' fun j => (not_le.1 (hball j)).le))]
    by_cases hball : ∃ i, p ∈ closedBall (q i) (2 * r)
    · obtain ⟨i, hi⟩ := hball
      exact key p hp p' hp' e i hi (hmove p hp p' hp' e i hi)
    · push Not at hball
      have hball' : ∀ i, p' ∉ closedBall (q i) (2 * r) := fun i hi =>
        hball i (hmove p' hp' p hp e.symm i hi)
      exact hinj hp hp' ((hout t p fun i => (not_le.1 (hball i)).le).symm.trans
        (e.trans (hout t p' fun i => (not_le.1 (hball' i)).le)))

end FieldTheoryResults.Orbifold

end
