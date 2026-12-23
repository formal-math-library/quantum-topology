/-
Changing the degree of a field on a triangle by pushing a zero across it.
-/
import Canon.Lemmas.EulerStructure.Vect.FingerLocal

/-!
# Fingers

Let a closed set `K` with connected complement contain an embedded framed disc, near whose centre
it is the disc, and let a field have a radial zero off `K`.  Pushing the zero across the disc and
on to any point off `K` changes the pole degree on the disc by `1` or `-1`, as one chooses, and
changes the field on `K` only inside the disc; the push is made of pushes in balls which fix the
other zeros.

## Main results

* `EulerVect.exists_finger`
-/

open Set Metric Function Filter PoleDegree
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

/-- Reversal of the first coordinate of `ℝ × ℂ`. -/
def flipFst : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The determinant of the reversal is negative. -/
theorem det_flipFst_neg : LinearMap.det (flipFst.toLinearEquiv : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) < 0 := by
  have h : (flipFst.toLinearEquiv : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap (-LinearMap.id) LinearMap.id := by
    ext x <;> simp [flipFst]
  rw [h, LinearMap.det_prodMap, ← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id]
  simp

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold 𝓘(ℝ, E3) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

omit [T2Space M] in
/-- The image of a continuous field is continuous. -/
theorem continuous_push (hι : IsImmersion E3 ι) {u : M → E3}
    (hu : Continuous fun x => ambient ι x (u x)) (k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M) :
    Continuous fun x => ambient ι x (push k u x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := hι.continuousWithinAt_ambient_mfderiv k (s := univ) (z := x)
    (p := fun y => k.symm y) (u := fun y => u (k.symm y)) k.symm.continuous.continuousWithinAt
    (hu.comp k.symm.continuous).continuousWithinAt
  rw [continuousWithinAt_univ] at h
  simpa [push, k.apply_symm_apply] using h

/-- **Fingers.**  A radial zero `z` of `u` off a closed set `K` with connected complement is
pushed across a framed disc in `K` to a point `w` off `K`; the field changes on `K` only inside
the disc, and its degree there changes by `s`. -/
theorem exists_finger [CompactSpace M] (hι : IsImmersion E3 ι) (d : FramedDisc ι)
    (P₀ : E3 ≃L[ℝ] ℝ × ℂ)
    (hcone : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
      a • (P₀ (extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun ζ) -
        extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun 0))).2 + b • ζ ≠ 0)
    {K : Set M} (hK : IsClosed K) (hdK : d.toFun '' closedBall 0 1 ⊆ K)
    (hKd : ∀ᶠ x in 𝓝 (d.toFun 0), x ∈ K → x ∈ d.toFun '' closedBall 0 1)
    (hKc : IsPreconnected Kᶜ) {u : M → E3} (hu : Continuous fun x => ambient ι x (u x))
    {Z : Set M} (hZ : Z.Finite) (hZK : Disjoint Z K) (hu0 : ∀ x ∉ Z, u x ≠ 0) {z : M}
    (hz : z ∈ Z) (hzr : IsRadialZero u z) {w : M} (hwK : w ∉ K) (hwZ : w ∉ Z \ {z}) {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hrim : ∀ θ, len (d.coord u (rim θ)) + (d.coord u (rim θ)).1 ≠ 0) :
    ∃ k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M, k z = w ∧ (∀ x ∈ Z \ {z}, ∀ᶠ y in 𝓝 x, k y = y) ∧
      (∀ x ∈ K, x ∉ d.toFun '' ball 0 1 → push k u x = u x) ∧
      (∀ n, HasPoleDegree (d.coord u) n → HasPoleDegree (d.coord (push k u)) (n + s)) ∧
      IsBallPush (Z \ {z}) k := by
  classical
  set p := d.toFun 0 with hp
  set c := extChartAt 𝓘(ℝ, E3) p
  have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hpK : p ∈ K := hdK ⟨0, h0b, rfl⟩
  have hpc : p ∈ c.source := mem_extChartAt_source p
  set Z' := Z \ {z} with hZ'
  have hZ'f : Z'.Finite := hZ.sdiff
  have hZ'K : ∀ x ∈ Z', x ∉ K := fun x hx => disjoint_left.1 hZK hx.1
  -- a neighbourhood of the centre
  have hev : ∀ᶠ x in 𝓝 p, (x ∈ K → x ∈ d.toFun '' closedBall 0 1) ∧ x ∈ Z'ᶜ :=
    hKd.and (hZ'f.isClosed.isOpen_compl.mem_nhds fun h => hZ'K p h hpK)
  have hsy : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have h : ContinuousAt c.symm (c p) := (continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds (c.map_source hpc))
    rwa [ContinuousAt, c.left_inv hpc] at h
  have hev' : ∀ᶠ y in 𝓝 (c p), y ∈ c.target ∧
      (c.symm y ∈ K → c.symm y ∈ d.toFun '' closedBall 0 1) ∧ c.symm y ∈ Z'ᶜ := by
    exact ((isOpen_extChartAt_target p).eventually_mem (c.map_source hpc)).and
      (hsy.eventually hev)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev'
  set r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcl : ∀ y ∈ closedBall (c p) r, y ∈ c.target ∧
      (c.symm y ∈ K → c.symm y ∈ d.toFun '' closedBall 0 1) ∧ c.symm y ∈ Z'ᶜ := fun y hy =>
    hball y (closedBall_subset_ball (half_lt_self hr₀) hy)
  -- the parameter disc
  have hVo : IsOpen (c.source ∩ c ⁻¹' ball (c p) r) :=
    isOpen_extChartAt_preimage' p isOpen_ball
  have hdV : ∀ᶠ ζ in 𝓝 (0 : ℂ), d.toFun ζ ∈ c.source ∩ c ⁻¹' ball (c p) r :=
    (d.continuousOn.continuousAt (closedBall_mem_nhds _ one_pos)).preimage_mem_nhds
      (hVo.mem_nhds ⟨hpc, mem_ball_self hr⟩)
  obtain ⟨ρ₀, hρ₀, hρball⟩ := Metric.eventually_nhds_iff_ball.1 (hdV.and hcone)
  set ρ := min (ρ₀ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hρ₀) one_half_pos
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hsub : closedBall (0 : ℂ) ρ ⊆ closedBall 0 1 := closedBall_subset_closedBall hρ1
  have hsmall : ∀ ζ ∈ closedBall (0 : ℂ) ρ, (d.toFun ζ ∈ c.source ∧ c (d.toFun ζ) ∈ ball (c p) r) ∧
      (ζ ≠ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
        a • (P₀ (c (d.toFun ζ) - c p)).2 + b • ζ ≠ 0) := fun ζ hζ =>
    hρball ζ (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)) hζ)
  have hmul : ∀ ζ ∈ closedBall (0 : ℂ) 1, (ρ : ℂ) * ζ ∈ closedBall (0 : ℂ) ρ := fun ζ hζ => by
    rw [mem_closedBall_zero_iff] at hζ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le hζ
  -- the support of the push
  have hfar : IsClosed (d.toFun '' (closedBall 0 1 \ ball 0 ρ)) :=
    ((((isCompact_closedBall (0 : ℂ) 1).inter_right isOpen_ball.isClosed_compl) :
      IsCompact (closedBall (0 : ℂ) 1 \ ball 0 ρ)).image_of_continuousOn
      (d.continuousOn.mono fun x hx => hx.1)).isClosed
  have hpfar : p ∉ d.toFun '' (closedBall 0 1 \ ball 0 ρ) := by
    rintro ⟨ζ, hζ, hζp⟩
    exact hζ.2 (by rw [d.injOn hζ.1 h0b hζp]; exact mem_ball_self hρ)
  have hev'' : ∀ᶠ y in 𝓝 (c p), c.symm y ∉ d.toFun '' (closedBall 0 1 \ ball 0 ρ) :=
    hsy.eventually (hfar.isOpen_compl.mem_nhds hpfar)
  obtain ⟨R₀, hR₀, hRball⟩ := Metric.eventually_nhds_iff_ball.1 hev''
  set R := min (R₀ / 2) r
  have hR : 0 < R := lt_min (half_pos hR₀) hr
  have hRr : closedBall (c p) R ⊆ closedBall (c p) r :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hsupp : ∀ ζ ∈ closedBall (0 : ℂ) 1, ρ ≤ ‖ζ‖ →
      d.toFun ζ ∉ c.symm '' closedBall (c p) R := by
    rintro ζ hζ hρζ ⟨y, hy, hyζ⟩
    refine hRball y (closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₀)) hy) ⟨ζ, ⟨hζ, ?_⟩, hyζ.symm⟩
    simpa using hρζ
  have hsuppK : ∀ x ∈ K, x ∉ d.toFun '' ball 0 1 → x ∉ c.symm '' closedBall (c p) R := by
    rintro _ hxK hxd ⟨y, hy, rfl⟩
    obtain ⟨ζ, hζ, hζy⟩ := (hcl y (hRr hy)).2.1 hxK
    rcases lt_or_ge ‖ζ‖ ρ with h | h
    · exact hxd ⟨ζ, mem_ball_zero_iff.2 (lt_of_lt_of_le h hρ1), hζy⟩
    · exact hsupp ζ hζ h ⟨y, hy, hζy.symm⟩
  obtain ⟨B, C, hC, hBs, hB1, hB0, hBk⟩ := exists_chartPush p hR fun y hy => (hcl y (hRr hy)).1
  -- the side
  set Ac : ℂ → (ℝ × ℂ) →L[ℝ] E3 := fun ζ => chartDeriv p (d.toFun ζ) ∘L d.frame ζ
  have hAcc : ContinuousOn Ac (closedBall 0 ρ) :=
    continuousOn_chartDeriv_apply hι (d.continuousOn.mono hsub) (fun ζ hζ => (hsmall ζ hζ).1.1)
      (d.continuousOn_frame.mono hsub)
  have hAcb : ∀ ζ ∈ closedBall (0 : ℂ) ρ, Bijective (Ac ζ) := fun ζ hζ =>
    (bijective_chartDeriv (hsmall ζ hζ).1.1).comp (d.bijective ζ (hsub hζ))
  obtain ⟨P, hP2, hdet⟩ : ∃ P : E3 ≃L[ℝ] ℝ × ℂ, (∀ v, (P v).2 = (P₀ v).2) ∧
      0 < LinearMap.det ((P : E3 →L[ℝ] ℝ × ℂ) ∘L Ac 0).toLinearMap := by
    have hne : LinearMap.det ((P₀ : E3 →L[ℝ] ℝ × ℂ) ∘L Ac 0).toLinearMap ≠ 0 :=
      (LinearEquiv.ofBijective ((P₀ : E3 →L[ℝ] ℝ × ℂ) ∘L Ac 0).toLinearMap
        (P₀.bijective.comp (hAcb 0 (mem_closedBall_self hρ.le)))).isUnit_det'.ne_zero
    rcases hne.lt_or_gt with h | h
    · refine ⟨P₀.trans flipFst, fun v => by simp [flipFst], ?_⟩
      rw [show ((P₀.trans flipFst : E3 ≃L[ℝ] ℝ × ℂ) : E3 →L[ℝ] ℝ × ℂ) ∘L Ac 0 =
        (flipFst : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) ∘L ((P₀ : E3 →L[ℝ] ℝ × ℂ) ∘L Ac 0) from rfl,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos_of_neg_of_neg det_flipFst_neg h
    · exact ⟨P₀, fun v => rfl, h⟩
  set N : ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun ζ => (P : E3 →L[ℝ] ℝ × ℂ) ∘L Ac ζ
  have hNc : ContinuousOn N (closedBall 0 ρ) := continuousOn_const.clm_comp hAcc
  have hNu : ∀ ζ ∈ closedBall (0 : ℂ) ρ, IsUnit (N ζ) := fun ζ hζ =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (P.bijective.comp (hAcb ζ hζ))
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := exists_path_of_det_pos (N 0) hdet
  -- the points
  set e : E3 := P.symm (1, 0)
  set a : ℝ := min (C / 4) (R / 8) / (‖e‖ + 1)
  have ha : 0 < a := div_pos (lt_min (by linarith) (by linarith)) (by positivity)
  have hae : a * ‖e‖ < min (C / 4) (R / 8) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have := lt_min (show 0 < C / 4 by linarith) (show 0 < R / 8 by linarith)
    nlinarith
  have hsR : ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := by rcases hs with rfl | rfl <;> simp
  have hsabs : |(s : ℝ)| = 1 := by rcases hsR with h | h <;> simp [h]
  set q : E3 := c p + ((s : ℝ) * a) • e with hqdef
  set dv : E3 := (-2 * (s : ℝ) * a) • e with hdv
  have hdvn : ‖dv‖ = 2 * (a * ‖e‖) := by
    rw [hdv, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hsabs, abs_of_pos ha]
    norm_num
    ring
  have hqn : ‖q - c p‖ = a * ‖e‖ := by
    rw [hqdef, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hsabs, abs_of_pos ha,
      one_mul]
  have hm1 := hae.trans_le (min_le_left _ _)
  have hm2 := hae.trans_le (min_le_right _ _)
  have hqR : q ∈ closedBall (c p) (R / 2) := by
    rw [mem_closedBall, dist_eq_norm, hqn]; linarith
  have hq' : q + dv ∈ closedBall (c p) (R / 2) := by
    rw [mem_closedBall, dist_eq_norm, show q + dv - c p = (q - c p) + dv by abel]
    refine (norm_add_le _ _).trans ?_
    rw [hqn, hdvn]
    linarith
  have hmd : c p - dv ∈ closedBall (c p) (R / 2) := by
    rw [mem_closedBall, dist_eq_norm, show c p - dv - c p = -dv by abel, norm_neg, hdvn]
    linarith
  have hRh : closedBall (c p) (R / 2) ⊆ closedBall (c p) R :=
    closedBall_subset_closedBall (by linarith)
  have hPe : ∀ t : ℝ, P (t • e) = (t, 0) := fun t => by
    simp [e, P.apply_symm_apply]
  have hoffK : ∀ y ∈ closedBall (c p) R, ∀ t : ℝ, y = c p + t • e → t ≠ 0 → c.symm y ∉ K := by
    intro y hy t hyt ht hyK
    obtain ⟨ζ, hζ, hζy⟩ := (hcl y (hRr hy)).2.1 hyK
    have hζρ : ζ ∈ closedBall (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hsupp ζ hζ (le_of_lt (not_le.1 h)) ⟨y, hy, hζy.symm⟩
    have hcy : c (d.toFun ζ) = y := by rw [hζy, c.right_inv (hcl y (hRr hy)).1]
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · rw [← hp, hyt, left_eq_add, smul_eq_zero] at hcy
      refine hcy.elim ht fun he0 => ?_
      simpa [e] using congrArg P he0
    · refine (hsmall ζ hζρ).2 hζ0 1 0 zero_le_one le_rfl (by norm_num) ?_
      rw [hcy, hyt, add_sub_cancel_left, ← hP2, hPe]
      simp
  obtain ⟨hBd, k₂, hk₂off, hk₂⟩ := hBk dv (by rw [hdvn]; linarith)
  have hqt : q ∈ c.target := (hcl q (hRr (hRh hqR))).1
  have hqs : c.symm q ∈ c.source := c.map_target hqt
  have hqK : c.symm q ∉ K :=
    hoffK q (hRh hqR) _ hqdef (mul_ne_zero (fun h => by simp [h] at hsabs) ha.ne')
  -- first push
  have hO : IsPreconnected (Kᶜ \ Z') := Manifold.isPreconnected_diff_finite
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) hK.isOpen_compl hKc
    (fun x _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E3))) hZ'f
  have hOo : IsOpen (Kᶜ \ Z') := hK.isOpen_compl.sdiff hZ'f.isClosed
  have hzO : z ∈ Kᶜ \ Z' := ⟨disjoint_left.1 hZK hz, fun h => h.2 rfl⟩
  obtain ⟨k₁, hk₁z, hk₁, hk₁B⟩ := exists_push_of_isPreconnected hOo hO hzO
    (show c.symm q ∈ Kᶜ \ Z' from ⟨hqK, (hcl q (hRr (hRh hqR))).2.2⟩)
  set u₁ := push k₁ u
  have hu₁K : ∀ x ∈ K, u₁ x = u x := fun x hx =>
    push_eq_of_eventually_eq_id k₁ u (hk₁ x fun h => h.1 hx)
  have hu₁c : Continuous fun x => ambient ι x (u₁ x) := continuous_push hι hu k₁
  have hu₁r : IsRadialZero u₁ (c.symm q) := hk₁z ▸ hzr.push k₁
  have hu₁0 : ∀ x ∉ Z', x ≠ c.symm q → u₁ x ≠ 0 := by
    intro x hx hxq h
    rw [push_eq_zero_iff] at h
    have hxZ : k₁.symm x ∈ Z := by
      by_contra h'
      exact hu0 _ h' h
    rcases eq_or_ne (k₁.symm x) z with h' | h'
    · exact hxq (by rw [← hk₁z, ← h', k₁.apply_symm_apply])
    · have h1 : k₁ (k₁.symm x) = k₁.symm x := (hk₁ _ fun h'' => h''.2 ⟨hxZ, h'⟩).self_of_nhds
      rw [k₁.apply_symm_apply] at h1
      exact hx (h1 ▸ ⟨hxZ, h'⟩)
  -- second push
  set u₂ := push k₂ u₁
  have hsuppc : IsClosed (c.symm '' closedBall (c p) R) :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm p).mono
      fun y hy => (hcl y (hRr hy)).1)).isClosed
  have hk₂near : ∀ x ∉ c.symm '' closedBall (c p) R, ∀ᶠ y in 𝓝 x, k₂ y = y := fun x hx =>
    Filter.mem_of_superset (hsuppc.isOpen_compl.mem_nhds hx) fun y hy => hk₂off y hy
  have hZ'supp : ∀ x ∈ Z', x ∉ c.symm '' closedBall (c p) R := by
    rintro _ hx ⟨y, hy, rfl⟩
    exact (hcl y (hRr hy)).2.2 hx
  set q' := k₂ (c.symm q) with hq'def
  have hcq' : c q' = q + dv := by
    rw [hq'def, (hk₂ _ hqs).2.1, c.right_inv hqt, hB1 q hqR, one_smul]
  have hq'K : q' ∉ K := by
    rw [← c.left_inv (show q' ∈ c.source from (hk₂ _ hqs).1), hcq']
    refine hoffK _ (hRh hq') (-((s : ℝ) * a)) ?_ (neg_ne_zero.2
      (mul_ne_zero (fun h => by simp [h] at hsabs) ha.ne'))
    rw [hqdef, hdv]
    module
  have hq'Z : q' ∉ Z' := by
    rw [← c.left_inv (show q' ∈ c.source from (hk₂ _ hqs).1), hcq']
    exact (hcl _ (hRr (hRh hq'))).2.2
  obtain ⟨k₃, hk₃q, hk₃, hk₃B⟩ := exists_push_of_isPreconnected hOo hO
    (show q' ∈ Kᶜ \ Z' from ⟨hq'K, hq'Z⟩) (show w ∈ Kᶜ \ Z' from ⟨hwK, hwZ⟩)
  have hkK : ∀ x ∈ K, push (k₁.trans (k₂.trans k₃)) u x = u₂ x := fun x hx => by
    rw [push_trans, push_trans]
    exact push_eq_of_eventually_eq_id k₃ u₂ (hk₃ x fun h => h.1 hx)
  have hkB : IsBallPush Z' (k₁.trans (k₂.trans k₃)) := by
    obtain ⟨φ, hφ, hφsub, -⟩ := exists_openEmbedding_closedBall p hr₀ fun y hy => (hball y hy).1
    have hk₂B : IsBallPush Z' k₂ := .of_eqOn_compl φ hφ
      (fun x hx => hk₂off x fun ⟨y, hy, hyx⟩ => hx (hφsub ⟨y, hRr hy, hyx⟩))
      fun x hx => hk₂off x (hZ'supp x hx)
    exact (hk₁B.mono fun x hx h => h.2 hx).trans
      (hk₂B.trans (hk₃B.mono fun x hx h => h.2 hx))
  refine ⟨k₁.trans (k₂.trans k₃), ?_, fun x hx => ?_, fun x hx hxd => ?_, fun n hn => ?_, hkB⟩
  · show k₃ (k₂ (k₁ z)) = w
    rw [hk₁z, hk₃q]
  · filter_upwards [hk₁ x fun h => h.2 hx, hk₂near x (hZ'supp x hx), hk₃ x fun h => h.2 hx]
      with y h1 h2 h3
    show k₃ (k₂ (k₁ y)) = y
    rw [h1, h2, h3]
  · rw [hkK x hx, ← hu₁K x hx]
    exact push_eq_of_eventually_eq_id k₂ u₁ (hk₂near x (hsuppK x hx hxd))
  -- the degree
  set f := d.coord u
  set f' := d.coord (push (k₁.trans (k₂.trans k₃)) u)
  have hdmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, d.toFun ζ ∈ K := fun ζ hζ => hdK ⟨ζ, hζ, rfl⟩
  have hfne : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0 := fun ζ hζ =>
    d.coord_ne_zero hι hζ (hu0 _ (disjoint_right.1 hZK (hdmem ζ hζ)))
  have hne₂ : ∀ x ∈ K, u₂ x ≠ 0 := by
    intro x hx h
    rw [push_eq_zero_iff] at h
    by_cases h' : k₂.symm x ∈ Z'
    · have h2 := (hk₂near _ (hZ'supp _ h')).self_of_nhds
      rw [k₂.apply_symm_apply] at h2
      exact hZ'K _ h' (h2 ▸ hx)
    · refine hu₁0 _ h' (fun h'' => hq'K ?_) h
      rw [hq'def, ← h'', k₂.apply_symm_apply]
      exact hx
  have hf'ne : ∀ ζ ∈ closedBall (0 : ℂ) 1, f' ζ ≠ 0 := fun ζ hζ =>
    d.coord_ne_zero hι hζ (by rw [hkK _ (hdmem ζ hζ)]; exact hne₂ _ (hdmem ζ hζ))
  have heqρ : ∀ ζ ∈ closedBall (0 : ℂ) 1, ρ ≤ ‖ζ‖ → f' ζ = f ζ := fun ζ hζ hρζ => by
    refine d.coord_eq hι hζ ?_
    rw [d.frame_coord hι u hζ, hkK _ (hdmem ζ hζ), ← hu₁K _ (hdmem ζ hζ)]
    exact (push_eq_of_eventually_eq_id k₂ u₁ (hk₂near _ (hsupp ζ hζ hρζ))).symm
  have hf'c : ContinuousOn f' (closedBall 0 1) := d.continuousOn_coord hι
    ((continuous_push hι hu _).comp_continuousOn d.continuousOn)
  obtain ⟨n', hn'⟩ := exists_hasPoleDegree_of_not_south_rim hf'c hf'ne fun θ => by
    rw [heqρ _ (rim_mem θ) (by rw [norm_rim]; exact hρ1)]
    exact hrim θ
  have hqS : q ∈ closedBall (c p) r := hRr (hRh hqR)
  obtain ⟨U, hUc, hU0, hUe⟩ := exists_scaling hι hu₁c (fun y hy => (hcl y hy).1)
    (convex_closedBall _ _) hqS hu₁r fun y hy hyq =>
      hu₁0 _ (hcl y hy).2.2 fun h => hyq <| by
        rw [← c.right_inv (hcl y hy).1, h, c.right_inv hqt]
  set D₀ : ℂ → E3 := fun ζ => c (d.toFun ((ρ : ℂ) * ζ))
  set D₁ : ℂ → E3 := fun ζ => c (k₂.symm (d.toFun ((ρ : ℂ) * ζ)))
  have hsrc : ∀ ζ ∈ closedBall (0 : ℂ) 1, d.toFun ((ρ : ℂ) * ζ) ∈ c.source := fun ζ hζ =>
    (hsmall _ (hmul ζ hζ)).1.1
  have hback : ∀ x ∈ c.source, k₂.symm x ∈ c.source := fun x hx => by
    by_contra h
    have h1 : k₂ (k₂.symm x) = k₂.symm x := hk₂off _ fun ⟨y, hy, hy'⟩ =>
      h (hy' ▸ c.map_target (hcl y (hRr hy)).1)
    rw [k₂.apply_symm_apply] at h1
    exact h (h1 ▸ hx)
  have hD₀m : ∀ ζ ∈ closedBall (0 : ℂ) 1, D₀ ζ ∈ closedBall (c p) r := fun ζ hζ =>
    ball_subset_closedBall (hsmall _ (hmul ζ hζ)).1.2
  have hD₁D₀ : ∀ ζ ∈ closedBall (0 : ℂ) 1, D₁ ζ + B (D₁ ζ) • dv = D₀ ζ := fun ζ hζ => by
    have h := (hk₂ _ (hback _ (hsrc ζ hζ))).2.1
    rw [k₂.apply_symm_apply] at h
    exact h.symm
  have hD₁m : ∀ ζ ∈ closedBall (0 : ℂ) 1, D₁ ζ ∈ closedBall (c p) r := fun ζ hζ => by
    by_cases h : D₁ ζ ∈ closedBall (c p) R
    · exact hRr h
    · have := hD₁D₀ ζ hζ
      rw [hB0 _ h, zero_smul, add_zero] at this
      rw [this]
      exact hD₀m ζ hζ
  have hmc : Continuous fun ζ : ℂ => (ρ : ℂ) * ζ := by fun_prop
  have hdc : ContinuousOn (fun ζ => d.toFun ((ρ : ℂ) * ζ)) (closedBall 0 1) :=
    d.continuousOn.comp hmc.continuousOn fun ζ hζ => hsub (hmul ζ hζ)
  have hD₀c : ContinuousOn D₀ (closedBall 0 1) := (continuousOn_extChartAt p).comp hdc hsrc
  have hD₁c : ContinuousOn D₁ (closedBall 0 1) := (continuousOn_extChartAt p).comp
    (k₂.symm.continuous.comp_continuousOn hdc) fun ζ hζ => hback _ (hsrc ζ hζ)
  have hqD₀ : ∀ ζ ∈ closedBall (0 : ℂ) 1, D₀ ζ ≠ q := fun ζ hζ h => hqK <| by
    rw [← h, c.left_inv (hsrc ζ hζ)]
    exact hdmem _ (hsub (hmul ζ hζ))
  have hqD₁ : ∀ ζ ∈ closedBall (0 : ℂ) 1, D₁ ζ ≠ q := fun ζ hζ h => hq'K <| by
    rw [hq'def, ← h, c.left_inv (hback _ (hsrc ζ hζ)), k₂.apply_symm_apply]
    exact hdmem _ (hsub (hmul ζ hζ))
  set G : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun x =>
    (γ x.1 ∘L (Ring.inverse (N 0) ∘L N ((x.1 : ℂ) * ((ρ : ℂ) * x.2)))) ∘L
      Ring.inverse (N ((ρ : ℂ) * x.2))
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      (x.1 : ℂ) * ((ρ : ℂ) * x.2) ∈ closedBall (0 : ℂ) ρ := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx.1.1]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hx.1.2)
      (mem_closedBall_zero_iff.1 (hmul _ hx.2))
  have h0ρ : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ.le
  have hGc : ContinuousOn G (Icc 0 1 ×ˢ closedBall 0 1) := by
    refine ((hγ.comp continuous_fst).continuousOn.clm_comp (continuousOn_const.clm_comp
      (hNc.comp (Continuous.continuousOn (by fun_prop)) hmem))).clm_comp ?_
    intro x hx
    obtain ⟨U', hU'⟩ := hNu _ (hmul _ hx.2)
    have h1 : ContinuousAt Ring.inverse (N ((ρ : ℂ) * x.2)) := by
      rw [← hU']; exact NormedRing.inverse_continuousAt U'
    exact ContinuousAt.comp_continuousWithinAt (f := fun y : ℝ × ℂ => N ((ρ : ℂ) * y.2)) h1
      ((hNc.comp (hmc.comp continuous_snd).continuousOn fun y hy => hmul _ hy.2) x hx)
  have hGi : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, Injective (G x) := fun x hx =>
    ((hγi x.1).comp ((ContinuousLinearMap.isUnit_iff_bijective.1 (hNu 0 h0ρ).ringInverse).1.comp
      (ContinuousLinearMap.isUnit_iff_bijective.1 (hNu _ (hmem x hx))).1)).comp
      (ContinuousLinearMap.isUnit_iff_bijective.1 (hNu _ (hmul _ hx.2)).ringInverse).1
  set F : ℝ × ℂ → ℝ × ℂ := fun x => G x (P (U x.1 (D₀ x.2))) with hF
  set F' : ℝ × ℂ → ℝ × ℂ := fun x => G x (P (U x.1 (D₁ x.2) +
    ((1 - x.1) * fderiv ℝ B (D₁ x.2) (U x.1 (D₁ x.2))) • dv)) with hF'
  have hUD : ∀ {D : ℂ → E3}, ContinuousOn D (closedBall 0 1) →
      MapsTo D (closedBall 0 1) (closedBall (c p) r) →
      ContinuousOn (fun x : ℝ × ℂ => U x.1 (D x.2)) (Icc 0 1 ×ˢ closedBall 0 1) :=
    fun {D} hD hDm => hUc.comp (continuousOn_fst.prodMk (hD.comp continuousOn_snd fun x hx => hx.2))
      fun x hx => ⟨hx.1, hDm hx.2⟩
  have hFc : ContinuousOn F (Icc 0 1 ×ˢ closedBall 0 1) :=
    hGc.clm_apply (P.continuous.comp_continuousOn (hUD hD₀c hD₀m))
  have hF'c : ContinuousOn F' (Icc 0 1 ×ˢ closedBall 0 1) := by
    refine hGc.clm_apply (P.continuous.comp_continuousOn ((hUD hD₁c hD₁m).add
      (((continuous_const.sub continuous_fst).continuousOn.mul
        (((hBs.continuous_fderiv (by simp)).comp_continuousOn
          (hD₁c.comp continuousOn_snd fun x hx => hx.2)).clm_apply (hUD hD₁c hD₁m))).smul
            continuousOn_const)))
  have hF0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, F x ≠ 0 := fun x hx h =>
    hU0 x.1 hx.1 _ (hD₀m _ hx.2) (hqD₀ _ hx.2)
      (P.map_eq_zero_iff.1 ((map_eq_zero_iff _ (hGi x hx)).1 h))
  have hF'0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, F' x ≠ 0 := fun x hx h => by
    have h1 := P.map_eq_zero_iff.1 ((map_eq_zero_iff _ (hGi x hx)).1 h)
    set v := U x.1 (D₁ x.2) with hv
    set L := fderiv ℝ B (D₁ x.2)
    have hv' : v = -(((1 - x.1) * L v) • dv) := eq_neg_of_add_eq_zero_left h1
    have h2 : ‖v‖ ≤ ‖L‖ * ‖dv‖ * ‖v‖ := by
      conv_lhs => rw [hv']
      rw [norm_neg, norm_smul, norm_mul, Real.norm_eq_abs (1 - x.1),
        abs_of_nonneg (sub_nonneg.2 hx.1.2)]
      calc (1 - x.1) * ‖L v‖ * ‖dv‖ ≤ 1 * (‖L‖ * ‖v‖) * ‖dv‖ := by
            gcongr
            · linarith [hx.1.1]
            · exact L.le_opNorm v
        _ = ‖L‖ * ‖dv‖ * ‖v‖ := by ring
    have h3 : v ≠ 0 := hU0 x.1 hx.1 _ (hD₁m _ hx.2) (hqD₁ _ hx.2)
    nlinarith [hBd (D₁ x.2), norm_pos_iff.2 h3]
  have hrimD : ∀ θ, D₁ (rim θ) = D₀ (rim θ) ∧ fderiv ℝ B (D₁ (rim θ)) = 0 := fun θ => by
    have hns : d.toFun ((ρ : ℂ) * rim θ) ∉ c.symm '' closedBall (c p) R := by
      refine hsupp _ (hsub (hmul _ (rim_mem θ))) ?_
      simp [norm_rim, abs_of_pos hρ]
    have h1 : k₂.symm (d.toFun ((ρ : ℂ) * rim θ)) = d.toFun ((ρ : ℂ) * rim θ) := by
      conv_lhs => rw [← hk₂off _ hns]
      exact k₂.symm_apply_apply _
    have h2 : D₁ (rim θ) = D₀ (rim θ) := by simp only [D₀, D₁, h1]
    refine ⟨h2, ?_⟩
    have h3 : D₁ (rim θ) ∉ closedBall (c p) R := fun h => hns ⟨_, h, by
      rw [h2]; exact c.left_inv (hsrc _ (rim_mem θ))⟩
    have hev : B =ᶠ[𝓝 (D₁ (rim θ))] fun _ => 0 :=
      Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds h3) fun y hy => hB0 y hy
    rw [hev.fderiv_eq, fderiv_fun_const]
    rfl
  have hG0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, G (0, ζ) = Ring.inverse (N ((ρ : ℂ) * ζ)) := fun ζ hζ => by
    have h1 : Ring.inverse (N 0) ∘L N 0 = ContinuousLinearMap.id ℝ (ℝ × ℂ) :=
      Ring.inverse_mul_cancel _ (hNu 0 h0ρ)
    simp [G, hγ0, h1]
  have hG1 : ∀ ζ ∈ closedBall (0 : ℂ) 1, G (1, ζ) = ContinuousLinearMap.id ℝ (ℝ × ℂ) :=
      fun ζ hζ => by
    have h1 : N 0 ∘L Ring.inverse (N 0) = ContinuousLinearMap.id ℝ (ℝ × ℂ) :=
      Ring.mul_inverse_cancel _ (hNu 0 h0ρ)
    have h2 : N ((ρ : ℂ) * ζ) ∘L Ring.inverse (N ((ρ : ℂ) * ζ)) =
        ContinuousLinearMap.id ℝ (ℝ × ℂ) := Ring.mul_inverse_cancel _ (hNu _ (hmul ζ hζ))
    simp only [G, hγ1, Complex.ofReal_one, one_mul]
    rw [← ContinuousLinearMap.comp_assoc (N 0), h1, ContinuousLinearMap.id_comp, h2]
  have hkey : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ v : M → E3,
      G (0, ζ) (P (chartDeriv p (d.toFun ((ρ : ℂ) * ζ)) (v (d.toFun ((ρ : ℂ) * ζ))))) =
        d.coord v ((ρ : ℂ) * ζ) := fun ζ hζ v => by
    rw [hG0 ζ hζ, ← d.frame_coord hι v (hsub (hmul ζ hζ))]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hNu _ (hmul ζ hζ))) _
  have hFf : ∀ ζ ∈ closedBall (0 : ℂ) 1, F (0, ζ) = f ((ρ : ℂ) * ζ) := fun ζ hζ => by
    show _ = d.coord u _
    rw [← hkey ζ hζ u]
    simp only [hF, (hUe _ (hD₀m ζ hζ)).1, chartField, D₀]
    rw [c.left_inv (hsrc ζ hζ), hu₁K _ (hdmem _ (hsub (hmul ζ hζ)))]
  have hF'f : ∀ ζ ∈ closedBall (0 : ℂ) 1, F' (0, ζ) = f' ((ρ : ℂ) * ζ) := fun ζ hζ => by
    show _ = d.coord (push (k₁.trans (k₂.trans k₃)) u) _
    rw [← hkey ζ hζ, hkK _ (hdmem _ (hsub (hmul ζ hζ)))]
    simp only [hF', (hUe _ (hD₁m ζ hζ)).1, sub_zero, one_mul]
    congr 2
    have h := (hk₂ _ (hback _ (hsrc ζ hζ))).2.2 (u₁ (k₂.symm (d.toFun ((ρ : ℂ) * ζ))))
    rw [k₂.apply_symm_apply] at h
    simp only [chartField, D₁]
    rw [show (extChartAt 𝓘(ℝ, E3) p).symm (c (k₂.symm (d.toFun ((ρ : ℂ) * ζ)))) =
      k₂.symm (d.toFun ((ρ : ℂ) * ζ)) from c.left_inv (hback _ (hsrc ζ hζ))]
    exact h.symm
  -- the models
  have h2D : ∀ ζ ∈ closedBall (0 : ℂ) 1, (P (D₀ ζ - q)).2 = (P₀ (D₀ ζ - c p)).2 ∧
      (P (D₁ ζ - q)).2 = (P₀ (D₀ ζ - c p)).2 := fun ζ hζ => by
    have e1 : D₀ ζ - q = (D₀ ζ - c p) - ((s : ℝ) * a) • e := by rw [hqdef]; abel
    have e2 : D₁ ζ - q = (D₀ ζ - c p) - (B (D₁ ζ) * (-2 * (s : ℝ) * a)) • e -
        ((s : ℝ) * a) • e := by
      rw [hqdef, ← hD₁D₀ ζ hζ, hdv, smul_smul]; abel
    constructor
    · rw [e1, map_sub, hPe, Prod.snd_sub, ← hP2]; simp
    · rw [e2, map_sub, map_sub, hPe, hPe, Prod.snd_sub, Prod.snd_sub, ← hP2]; simp
  set κ : ℂ → ℂ := fun ζ => (P₀ (D₀ ζ - c p)).2
  have hκc : ContinuousOn κ (closedBall 0 1) :=
    (P₀.continuous.comp_continuousOn (hD₀c.sub continuousOn_const)).snd
  have hκ : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t : ℝ) : ℂ) * κ ζ + (t : ℂ) * ζ ≠ 0 := by
    intro ζ hζ hζ0 t ht
    have hρζ0 : (ρ : ℂ) * ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') hζ0
    have h0t : 0 ≤ t / ρ := div_nonneg ht.1 hρ.le
    have hpos : 0 < (1 - t) + t / ρ := by
      rcases ht.1.lt_or_eq with h | h
      · have := div_pos h hρ
        linarith [ht.2]
      · rw [← h]; simp
    have := (hsmall _ (hmul ζ hζ)).2 hρζ0 (1 - t) (t / ρ) (sub_nonneg.2 ht.2) h0t hpos
    rw [Complex.real_smul, Complex.real_smul] at this
    refine fun h => this (Eq.trans ?_ h)
    have e3 : ((t / ρ : ℝ) : ℂ) * ((ρ : ℂ) * ζ) = (t : ℂ) * ζ := by
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ t hρ.ne']
    rw [e3]
  have hmodel : ∀ D : ℂ → E3, ContinuousOn D (closedBall 0 1) →
      (∀ ζ ∈ closedBall (0 : ℂ) 1, (P (D ζ - q)).2 = κ ζ) → (P (D 0 - q)).1 ≠ 0 →
      HasPoleDegree (fun ζ => P (D ζ - q)) (if 0 < (P (D 0 - q)).1 then 0 else -1) := by
    intro D hD h2 h1
    have h := hasPoleDegree_model (m := fun ζ => (P (D ζ - q)).1) (k := κ)
      (P.continuous.comp_continuousOn (hD.sub continuousOn_const)).fst hκc hκ h1
    obtain ⟨S, hS, hSx, hw⟩ := h
    exact ⟨S, hS, fun ζ hζ => ⟨by
      have e := (hSx ζ hζ).1
      dsimp only at e
      rwa [show ((P (D ζ - q)).1, κ ζ) = P (D ζ - q) from Prod.ext rfl (h2 ζ hζ).symm] at e,
      (hSx ζ hζ).2⟩, hw⟩
  have hD₀0 : D₀ 0 = c p := by simp [D₀, ← hp]
  have hP₀0 : (P (D₀ 0 - q)).1 = -((s : ℝ) * a) := by
    rw [hD₀0, hqdef, show c p - (c p + ((s : ℝ) * a) • e) = (-((s : ℝ) * a)) • e by module, hPe]
  have hP₁0 : (P (D₁ 0 - q)).1 = (s : ℝ) * a := by
    have hmt : c p - dv ∈ c.target := (hcl _ (hRr (hRh hmd))).1
    have hk : k₂ (c.symm (c p - dv)) = p := by
      refine c.injOn (hk₂ _ (c.map_target hmt)).1 hpc ?_
      rw [(hk₂ _ (c.map_target hmt)).2.1, c.right_inv hmt, hB1 _ hmd, one_smul, sub_add_cancel]
    have hD : D₁ 0 = c p - dv := by
      simp only [D₁, mul_zero, ← hp]
      rw [show k₂.symm p = c.symm (c p - dv) by
        conv_lhs => rw [← hk]
        exact k₂.symm_apply_apply _, c.right_inv hmt]
    rw [hD, hqdef, hdv, show c p - (-2 * (s : ℝ) * a) • e - (c p + ((s : ℝ) * a) • e) =
      ((s : ℝ) * a) • e by module, hPe]
  have hsa : (s : ℝ) * a ≠ 0 := mul_ne_zero (fun h => by simp [h] at hsabs) ha.ne'
  have hm₀ := hmodel D₀ hD₀c (fun ζ hζ => (h2D ζ hζ).1) (by rw [hP₀0]; exact neg_ne_zero.2 hsa)
  have hm₁ := hmodel D₁ hD₁c (fun ζ hζ => (h2D ζ hζ).2) (by rw [hP₁0]; exact hsa)
  rw [hP₀0] at hm₀
  rw [hP₁0] at hm₁
  have hend : ∀ {g g' : ℂ → ℝ × ℂ} {m : ℤ}, (∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ = g' ζ) →
      HasPoleDegree g m → HasPoleDegree g' m := fun hg ⟨S, hS, hSx, hw⟩ =>
    ⟨S, hS, fun ζ hζ => ⟨hg ζ hζ ▸ (hSx ζ hζ).1, (hSx ζ hζ).2⟩, hw⟩
  have hcount := hasPoleDegree_excision (f := f) (f' := f') (F := F) (F' := F') hρ hρ1 hfne heqρ
    hFc hF'c hF0 hF'0 (fun t _ θ => by
      obtain ⟨e1, e2⟩ := hrimD θ
      rw [e1] at e2
      simp [hF, hF', e1, e2])
    hFf hF'f hn hn'
    (hend (fun ζ hζ => by simp [hF, hG1 ζ hζ, (hUe _ (hD₀m ζ hζ)).2]) hm₀)
    (hend (fun ζ hζ => by simp [hF', hG1 ζ hζ, (hUe _ (hD₁m ζ hζ)).2]) hm₁)
  have he : n' = n + s := by
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, one_mul, Left.neg_pos_iff, not_lt.2 ha.le, ha, if_true, if_false]
        at hcount
      omega
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg, ha, Left.neg_pos_iff,
        not_lt.2 ha.le, if_true, if_false] at hcount
      omega
  exact he ▸ hn'

end EulerVect
