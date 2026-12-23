/-
A gradient-like field with a bend inserted in a chart where its function is flat.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Blend
import Canon.Bridge.Proofs.Heegaard.Stable.Move
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.BendModel

/-!
# The field of an inserted bend

Let the function of a field be a multiple of the flat model plus a constant on a ball of radius
`128` in a chart, and let the field have no zero there.  Blended in the chart with the field of the
bend it is gradient-like for the function with the model of the bend in place of the flat one: it
gains the two standard zeros of index one and two, and the trajectories that leave the lower one,
or end in the upper one, meet the new level exactly in the two ovals.

## Main results

* `FloerAnalysis.SpinClass.exists_bendField`: the field and the function.
* `FloerAnalysis.SpinClass.hasStandardZero_axisPoint`: the two zeros are standard.
* `FloerAnalysis.SpinClass.image_ovalLoop_eq`: the ovals are the new circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer.IsGeneratorSpinClass Canon Canon.BirthModel
  FloerAnalysis.BendLevel

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {ψ : OpenPartialHomeomorph M Space}

/-- **The blended field.** -/
theorem exists_bendField (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall (0 : Space) 128 ⊆ ψ.target) {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hinc : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))
    {a c : ℝ} (ha : 0 < a)
    (hflat : ∀ y ∈ closedBall (0 : Space) 128, f (ψ.symm y) = c + a * flat 1 (-1) y)
    (hne : ∀ q ∈ ψ.symm '' closedBall (0 : Space) 128, w q ≠ 0) :
    ∃ (Y : ∀ q : M, TangentSpace (𝓡 3) q) (f' : M → ℝ),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 3) M)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧ (∀ q ∉ ψ.symm '' closedBall (0 : Space) 100, Y q = w q) ∧
      (∀ q ∉ ψ.symm '' closedBall (0 : Space) 46, f' q = f q) ∧
      (∀ y ∈ closedBall (0 : Space) 46,
        (mfderiv (𝓡 3) (𝓡 3) ψ (ψ.symm y) (Y (ψ.symm y)) : Space) = climb y) ∧
      (∀ y ∈ closedBall (0 : Space) 128, f' (ψ.symm y) = c + a * height 1 (-1) 0 y) ∧
      (∀ q, Y q = 0 ↔ w q = 0 ∨ q = ψ.symm (axisPoint 1) ∨ q = ψ.symm (axisPoint (-1))) ∧
      ∀ q, Y q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' q (Y q)) := by
  classical
  have hball' : ∀ r ≤ (128 : ℝ), closedBall (0 : Space) r ⊆ ψ.target := fun r hr =>
    (closedBall_subset_closedBall hr).trans hball
  have hcl : ∀ r ≤ (128 : ℝ), IsClosed (ψ.symm '' closedBall (0 : Space) r) := fun r hr =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono (hball' r hr))).isClosed
  have hKs : ∀ r ≤ (128 : ℝ), ψ.symm '' closedBall (0 : Space) r ⊆ ψ.source := fun r hr =>
    image_subset_iff.2 fun y hy => ψ.map_target (hball' r hr hy)
  have hmem : ∀ {q} {r : ℝ}, q ∈ ψ.source → ‖ψ q‖ ≤ r → q ∈ ψ.symm '' closedBall (0 : Space) r :=
    fun {q r} hq hr => ⟨ψ q, mem_closedBall_zero_iff.2 hr, ψ.left_inv hq⟩
  obtain ⟨V, hV, hVd⟩ := exists_chartField hψ (v := climb) contDiff_climb
  let b : ContDiffBump (0 : Space) := ⟨47, 100, by norm_num, by norm_num⟩
  set χ : M → ℝ := ψ.source.indicator fun x => b (ψ x)
  have hχout : ∀ q ∉ ψ.symm '' closedBall (0 : Space) 100, χ q = 0 := fun q hq => by
    by_cases hqs : q ∈ ψ.source
    · simp only [χ, indicator_of_mem hqs]
      refine b.zero_of_le_dist ?_
      rw [dist_zero_right]
      exact le_of_not_ge fun h => hq (hmem hqs h)
    · exact indicator_of_notMem hqs _
  have hsupp : tsupport χ ⊆ ψ.symm '' closedBall (0 : Space) 100 :=
    closure_minimal (fun q hq => by_contra fun h => hq (hχout q h)) (hcl 100 (by norm_num))
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_of_tsupport fun x hx => by
    have hxs := hKs 100 (by norm_num) (hsupp hx)
    refine ((b.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas hψ hxs))).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_source.mem_nhds hxs] with y hy
    simp [χ, indicator_of_mem hy]
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    by_cases hx : x ∈ ψ.source
    · simp only [χ, indicator_of_mem hx]
      exact ⟨b.nonneg, b.le_one⟩
    · simp [χ, indicator_of_notMem hx]
  set E : M → ℝ := ψ.source.indicator fun x =>
    a * (height 1 (-1) 0 (ψ x) - flat 1 (-1) (ψ x))
  have hEout : ∀ q ∉ ψ.symm '' closedBall (0 : Space) 46, E q = 0 := fun q hq => by
    by_cases hqs : q ∈ ψ.source
    · simp only [E, indicator_of_mem hqs]
      rw [height_zero_eq_flat 1 (-1) (by nlinarith [not_le.1 fun h => hq (hmem hqs h)]),
        sub_self, mul_zero]
    · exact indicator_of_notMem hqs _
  have hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ E := fun x => by
    by_cases hx : x ∈ ψ.source
    · refine ((((contDiff_const (c := a)).mul ((contDiff_height 1 (-1) 0).sub
        (contDiff_flat 1 (-1)))).contMDiff.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas hψ hx))).congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hcl 46 (by norm_num)).isOpen_compl.mem_nhds fun h =>
        hx (hKs 46 (by norm_num) h)] with y hy
      exact hEout y hy
  set f' : M → ℝ := fun x => f x + E x
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' := hf.add hE
  have hf'y : ∀ y ∈ closedBall (0 : Space) 128, f' (ψ.symm y) = c + a * height 1 (-1) 0 y :=
    fun y hy => by
      simp only [f', E, indicator_of_mem (ψ.map_target (hball hy)), ψ.right_inv (hball hy),
        hflat y hy]
      ring
  set Y : ∀ q : M, TangentSpace (𝓡 3) q := fun q => (1 - χ q) • w q + χ q • V q
  have hYout : ∀ q ∉ ψ.symm '' closedBall (0 : Space) 100, Y q = w q := fun q hq => by
    simp [Y, hχout q hq]
  have hone : ∀ y ∈ closedBall (0 : Space) 46, χ (ψ.symm y) = 1 := fun y hy => by
    have hyt := hball' 46 (by norm_num) hy
    simp only [χ, indicator_of_mem (ψ.map_target hyt), ψ.right_inv hyt]
    exact b.one_of_mem_closedBall (closedBall_subset_closedBall (by norm_num [b]) hy)
  have hY46 : ∀ y ∈ closedBall (0 : Space) 46, Y (ψ.symm y) = V (ψ.symm y) := fun y hy => by
    simp [Y, hone y hy]
  -- along the model field the new function increases off the two points
  have hVrate : ∀ q ∈ ψ.symm '' ball (0 : Space) 128,
      differential (𝓡 3) 𝓘(ℝ, ℝ) f' q (V q) =
        a * fderiv ℝ (height 1 (-1) 0) (ψ q) (climb (ψ q)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyt := hball (ball_subset_closedBall hy)
    have hd : DifferentiableAt ℝ (height 1 (-1) 0) y :=
      (contDiff_height 1 (-1) 0).differentiable (by simp) y
    rw [(hVd _ (ψ.map_target hyt)).2 f' (hf'.mdifferentiableAt (by simp)), ψ.right_inv hyt]
    have hev : f' ∘ ψ.symm =ᶠ[𝓝 y] fun z => c + a * height 1 (-1) 0 z :=
      eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => hf'y z (ball_subset_closedBall hz)
    rw [hev.fderiv_eq, fderiv_const_add, fderiv_const_mul hd]
    simp
  have hax : ∀ σ : ℝ, σ ^ 2 = 1 → axisPoint σ ∈ closedBall (0 : Space) 46 := fun σ hσ => by
    have h : ‖axisPoint σ‖ ^ 2 = 1 := by
      simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hσ]
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (axisPoint σ)]
  have hzero : ∀ σ : ℝ, σ ^ 2 = 1 → Y (ψ.symm (axisPoint σ)) = 0 := fun σ hσ => by
    have ht := hball' 46 (by norm_num) (hax σ hσ)
    rw [hY46 _ (hax σ hσ)]
    have h := (hVd _ (ψ.map_target ht)).1
    rw [ψ.right_inv ht, climb_axisPoint hσ] at h
    have h' := MorseDynamics.mfderiv_symm_differential hψ (ψ.map_target ht)
      (V (ψ.symm (axisPoint σ)))
    rw [h, map_zero] at h'
    exact h'.symm
  have hne' : ∀ σ : ℝ, σ ^ 2 = 1 → w (ψ.symm (axisPoint σ)) ≠ 0 := fun σ hσ =>
    hne _ ⟨_, closedBall_subset_closedBall (by norm_num) (hax σ hσ), rfl⟩
  have hpos : ∀ q, w q ≠ 0 → q ≠ ψ.symm (axisPoint 1) → q ≠ ψ.symm (axisPoint (-1)) →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' q (Y q) := by
    intro q hq h1 h2
    have hVpos : q ∈ ψ.symm '' ball (0 : Space) 128 →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' q (V q) := fun hqb => by
      rw [hVrate q hqb]
      obtain ⟨y, hy, rfl⟩ := hqb
      rw [ψ.right_inv (hball (ball_subset_closedBall hy))]
      exact mul_pos ha (fderiv_height_climb_pos (fun e => h1 (e ▸ rfl)) fun e => h2 (e ▸ rfl))
    by_cases h46 : q ∈ ψ.symm '' closedBall (0 : Space) 46
    · obtain ⟨y, hy, rfl⟩ := h46
      have hVp := hVpos ⟨y, closedBall_subset_ball (by norm_num) hy, rfl⟩
      rwa [← hY46 y hy] at hVp
    · have hev : f' =ᶠ[𝓝 q] f := by
        filter_upwards [(hcl 46 (by norm_num)).isOpen_compl.mem_nhds h46] with y hy
        simp [f', hEout y hy]
      have hwpos : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' q (w q) :=
        lt_of_lt_of_eq (hinc q hq) (Canon.differential_congr hev (w q)).symm
      rcases (hχ01 q).1.eq_or_lt with h0 | h0
      · simpa [Y, ← h0] using hwpos
      · have hq100 : q ∈ ψ.symm '' closedBall (0 : Space) 100 :=
          by_contra fun h => h0.ne' (hχout q h)
        obtain ⟨y, hy, rfl⟩ := hq100
        have hVp := hVpos ⟨y, closedBall_subset_ball (by norm_num) hy, rfl⟩
        have hlin : ∀ (u v : Space) (s t : ℝ),
            differential (𝓡 3) 𝓘(ℝ, ℝ) f' (ψ.symm y) (s • u + t • v) =
              s * differential (𝓡 3) 𝓘(ℝ, ℝ) f' (ψ.symm y) u +
                t * differential (𝓡 3) 𝓘(ℝ, ℝ) f' (ψ.symm y) v := fun u v s t => by
          rw [map_add, map_smul, map_smul]
          rfl
        have hsum : differential (𝓡 3) 𝓘(ℝ, ℝ) f' (ψ.symm y) (Y (ψ.symm y)) =
            (1 - χ (ψ.symm y)) * differential (𝓡 3) 𝓘(ℝ, ℝ) f' (ψ.symm y) (w (ψ.symm y)) +
              χ (ψ.symm y) * differential (𝓡 3) 𝓘(ℝ, ℝ) f' (ψ.symm y) (V (ψ.symm y)) :=
          hlin (w (ψ.symm y)) (V (ψ.symm y)) _ _
        rw [hsum]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 (hχ01 _).2) hwpos.le) (mul_pos h0 hVp)
  have hzeros : ∀ q, Y q = 0 ↔
      w q = 0 ∨ q = ψ.symm (axisPoint 1) ∨ q = ψ.symm (axisPoint (-1)) := fun q => by
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hq
      push Not at hq
      exact (hpos q hq.1 hq.2.1 hq.2.2).ne' ((congrArg _ h).trans (map_zero _))
    · rintro (h | rfl | rfl)
      · rw [hYout q fun hm => hne q (image_mono (closedBall_subset_closedBall (by norm_num)) hm) h]
        exact h
      · exact hzero 1 (one_pow 2)
      · exact hzero (-1) (by norm_num)
  refine ⟨Y, f', ?_, hf', hYout, fun q hq => by simp [f', hEout q hq], fun y hy => ?_, hf'y,
    hzeros, fun q hq => ?_⟩
  · exact (((contMDiff_const (c := (1 : ℝ))).sub hχ).smul_section hw).add_section
      (ContMDiffOn.smul_section_of_tsupport hχ.contMDiffOn ψ.open_source
        (hsupp.trans (hKs 100 (by norm_num))) hV)
  · have hyt := hball' 46 (by norm_num) hy
    rw [hY46 y hy]
    exact ((hVd _ (ψ.map_target hyt)).1).trans (congrArg climb (ψ.right_inv hyt))
  · have h := mt (hzeros q).2 hq
    push Not at h
    exact hpos q h.1 h.2.1 h.2.2

omit [T2Space M] in
/-- The two critical points are standard zeros. -/
theorem hasStandardZero_axisPoint (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall (0 : Space) 46 ⊆ ψ.target) {Y : ∀ q : M, TangentSpace (𝓡 3) q}
    (hread : ∀ y ∈ closedBall (0 : Space) 46,
      (mfderiv (𝓡 3) (𝓡 3) ψ (ψ.symm y) (Y (ψ.symm y)) : Space) = climb y) :
    HasStandardZero Y (ψ.symm (axisPoint 1)) 1 ∧ HasStandardZero Y (ψ.symm (axisPoint (-1))) 2 := by
  -- coordinates of the sign `σ`, with the axes numbered by `π`
  have key : ∀ (σ : ℝ) (k : ℕ) (π : Equiv.Perm (Fin 3)), σ ^ 2 = 1 →
      (∀ y : Space, (WithLp.toLp 2 fun i => (!₂[σ * y 0, y 1, -y 2] : Space) (π i) : Space) =
        WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * y (π i)) →
      HasStandardZero Y (ψ.symm (axisPoint σ)) k := by
    intro σ k π hσ hπ
    obtain ⟨m, hm, hm0, hmc, hmc', hlin⟩ := exists_axisChart hσ
    set P : Space ≃L[ℝ] Space :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm).toContinuousLinearEquiv
    have hP : ∀ (y : Space) i, P y i = y (π i) := fun y i => by
      simp [P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    set m' := (m.restrOpen (ball 0 46) isOpen_ball).trans P.toHomeomorph.toOpenPartialHomeomorph
    set e := ψ.trans m'
    have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := e.mem_maximalAtlas_of_contMDiffOn
      ((P.contDiff.comp_contDiffOn hmc).contMDiffOn.comp
        ((contMDiffOn_of_mem_maximalAtlas hψ).mono fun x hx => hx.1) fun x hx => hx.2.1.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
        ((hmc'.comp P.symm.contDiff.contDiffOn fun y hy => hy.1.2.1).contMDiffOn)
        fun y hy => hy.2)
    have hax : axisPoint σ ∈ ball (0 : Space) 46 := by
      have h : ‖axisPoint σ‖ ^ 2 = 1 := by
        simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hσ]
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg (axisPoint σ)]
    have hat := hball (ball_subset_closedBall hax)
    refine ⟨e, he, ⟨ψ.map_target hat, ?_⟩, ?_, fun q hq => ?_⟩
    · show ψ (ψ.symm (axisPoint σ)) ∈ (m.source ∩ ball 0 46) ∩ univ
      rw [ψ.right_inv hat]
      exact ⟨⟨hm, hax⟩, trivial⟩
    · show P (m (ψ (ψ.symm (axisPoint σ)))) = 0
      rw [ψ.right_inv hat, hm0, map_zero]
    have hqs : q ∈ ψ.source := hq.1
    obtain ⟨⟨hqm, hqb⟩, -⟩ : (ψ q ∈ m.source ∧ ψ q ∈ ball (0 : Space) 46) ∧ True := hq.2
    have hmd : DifferentiableAt ℝ (P ∘ m) (ψ q) :=
      P.differentiableAt.comp _
        ((hmc.contDiffAt (m.open_source.mem_nhds hqm)).differentiableAt (by simp))
    have hψd := mdifferentiableAt_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) hψ) hqs
    have hchain : ∀ v : Space, (mfderiv (𝓡 3) (𝓡 3) ((P ∘ m) ∘ ψ) q v : Space) =
        P (fderiv ℝ m (ψ q) (mfderiv (𝓡 3) (𝓡 3) ψ q v)) := fun v => by
      rw [mfderiv_comp q hmd.mdifferentiableAt hψd, mfderiv_eq_fderiv,
        fderiv_comp _ P.differentiableAt
          ((hmc.contDiffAt (m.open_source.mem_nhds hqm)).differentiableAt (by simp)), P.fderiv]
      rfl
    refine (hchain (Y q)).trans ?_
    have hr := hread (ψ q) (ball_subset_closedBall hqb)
    rw [ψ.left_inv hqs] at hr
    erw [hr]
    rw [hlin _ hqm]
    refine Eq.trans ?_ ((hπ (m (ψ q))).trans (PiLp.ext fun i => ?_))
    · exact PiLp.ext fun i => hP _ i
    · show _ * m (ψ q) (π i) = _ * P (m (ψ q)) i
      rw [hP]
  refine ⟨key 1 1 ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) (one_pow 2) fun y => ?_,
    key (-1) 2 (Equiv.swap 1 2) (by norm_num) fun y => ?_⟩
  all_goals
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]

variable [CompactSpace M] {Z : ∀ q : M, TangentSpace (𝓡 3) q} {σ : ℝ}

/-- A trajectory follows a curve of the model that stays in the ball of radius `46`. -/
theorem eq_symm_of_model (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall (0 : Space) 46 ⊆ ψ.target)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, Z q⟩ : TangentBundle (𝓡 3) M))
    (hread : ∀ y ∈ closedBall (0 : Space) 46,
      (mfderiv (𝓡 3) (𝓡 3) ψ (ψ.symm y) (Z (ψ.symm y)) : Space) = σ • climb y)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ Z) {p : ℝ → Space} {a b : ℝ} (hab : a ≤ b)
    (hp : ∀ t ∈ Icc a b, ‖p t‖ ≤ 46 ∧ HasDerivAt p (σ • climb (p t)) t) :
    γ a = ψ.symm (p a) ↔ γ b = ψ.symm (p b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  obtain ⟨Θ, -, hΘ0, hint, -, -⟩ := exists_flow hZ
  set t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
  set η : ℝ → M := fun t => Θ (t + -t₀) (ψ.symm (p t₀))
  have hη : IsMIntegralCurve η Z := (hint _).comp_add (-t₀)
  have hmem : ∀ t ∈ Icc a b, p t ∈ ψ.target := fun t ht =>
    hball (mem_closedBall_zero_iff.2 (hp t ht).1)
  have hcurve : IsMIntegralCurveOn (I := 𝓡 3) (fun t => ψ.symm (p t)) Z (Ioo a b) :=
    MorseDynamics.isMIntegralCurveOn_symm_comp hψ (X := Z) (W := fun y => σ • climb y)
      (fun t ht => hmem t (Ioo_subset_Icc_self ht))
      (fun t ht => hread _ (mem_closedBall_zero_iff.2 (hp t (Ioo_subset_Icc_self ht)).1))
      fun t ht => (hp t (Ioo_subset_Icc_self ht)).2.hasDerivWithinAt
  have heq : EqOn η (fun t => ψ.symm (p t)) (Icc a b) := by
    have h1 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ (hZ.of_le (by simp))
      (hη.isMIntegralCurveOn _) hcurve (by simp [η, hΘ0])
    refine h1.of_subset_closure hη.continuous.continuousOn
      (ψ.continuousOn_symm.comp (fun t ht => (hp t ht).2.continuousAt.continuousWithinAt) hmem)
      Ioo_subset_Icc_self ?_
    rw [closure_Ioo hab.ne]
  have ha := heq (left_mem_Icc.2 hab.le)
  have hb := heq (right_mem_Icc.2 hab.le)
  constructor <;> intro h
  · rw [isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := a) (hZ.of_le (by simp)) hγ hη
      (h.trans ha.symm)]
    exact hb
  · rw [isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := b) (hZ.of_le (by simp)) hγ hη
      (h.trans hb.symm)]
    exact ha

/-- **The new circle.**  For a field which reads in the chart as `σ` times the field of the bend
and a function which increases along it with the value `c` on the level of the model, the oval of
the sign `σ` is the set of points of that value whose trajectories come from the critical point. -/
theorem image_ovalLoop_eq (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall (0 : Space) 46 ⊆ ψ.target)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, Z q⟩ : TangentBundle (𝓡 3) M))
    (hread : ∀ y ∈ closedBall (0 : Space) 46,
      (mfderiv (𝓡 3) (𝓡 3) ψ (ψ.symm y) (Z (ψ.symm y)) : Space) = σ • climb y)
    {i : Fin 3} (hσi : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {f : M → ℝ} {c : ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hinc : ∀ q, Z q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (Z q)))
    (hlev : ∀ q, f q = c → Z q ≠ 0)
    (hfy : ∀ y ∈ closedBall (0 : Space) 32, f (ψ.symm y) = c ↔ height 1 (-1) 0 y = 0) :
    ψ.symm '' range (ovalLoop σ i) = {q | f q = c ∧ ∃ γ : ℝ → M, IsMIntegralCurve γ Z ∧ γ 0 = q ∧
      Tendsto γ atBot (𝓝 (ψ.symm (axisPoint σ)))} := by
  have hσ : σ ^ 2 = 1 := by rcases hσi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  obtain ⟨Θ, -, hΘ0, hint, -, -⟩ := exists_flow hZ
  have hax : ‖axisPoint σ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hσ]
  have hat : axisPoint σ ∈ ψ.target := hball (mem_closedBall_zero_iff.2 (by rw [hax]; norm_num))
  ext q
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨p, hp0, hlim, hp⟩ := exists_curve_from_ovalLoop hσi u
    have hp32 : ‖ovalLoop σ i u‖ ≤ 32 := hp0 ▸ (hp 0 le_rfl).1
    refine ⟨(hfy _ (mem_closedBall_zero_iff.2 hp32)).2 (ovalLoop_spec hσi u).1,
      fun t => Θ t _, hint _, hΘ0 _, ?_⟩
    refine ((ψ.symm.continuousAt hat).tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact ((eq_symm_of_model hψ hball hZ hread (hint (ψ.symm (ovalLoop σ i u))) ht
      fun r hr => ⟨(hp r hr.2).1.trans (by norm_num), (hp r hr.2).2⟩).2 (by rw [hΘ0, hp0])).symm
  · rintro ⟨hqc, γ, hγ, rfl, hlim⟩
    -- far back the trajectory is in the plane of the oval near the critical point
    have hev : ∀ᶠ t in atBot, γ t ∈ ψ.source ∧ ‖ψ (γ t) - axisPoint σ‖ ≤ 1 / 10 := by
      refine hlim.eventually (p := fun x => x ∈ ψ.source ∧ ‖ψ x - axisPoint σ‖ ≤ 1 / 10)
        ((ψ.open_source.eventually_mem (ψ.map_target hat)).and ?_)
      have hc := (ψ.continuousAt (ψ.map_target hat)).tendsto
      rw [ψ.right_inv hat] at hc
      filter_upwards [hc (closedBall_mem_nhds _ (show (0 : ℝ) < 1 / 10 by norm_num))] with x hx
      simpa [dist_eq_norm] using hx
    obtain ⟨T, hT⟩ := eventually_atBot.1 hev
    have hd : ∀ t ≤ T, HasDerivAt (fun t => ψ (γ t)) (σ • climb (ψ (γ t))) t := fun t ht => by
      obtain ⟨hs, hn⟩ := hT t ht
      have hd' := mdifferentiableAt_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) hψ) hs
      refine (hasDerivAt_of_hasMFDerivAt (hd'.hasMFDerivAt.comp t (hγ t))).congr_deriv ?_
      show mfderiv (𝓡 3) (𝓡 3) ψ (γ t) ((1 : ℝ) • Z (γ t)) = _
      rw [one_smul]
      have h46 : ψ (γ t) ∈ closedBall (0 : Space) 46 := mem_closedBall_zero_iff.2 (by
        linarith [norm_le_norm_add_norm_sub' (ψ (γ t)) (axisPoint σ)])
      have := hread _ h46
      rwa [ψ.left_inv hs] at this
    have hlimψ : Tendsto (fun t => ψ (γ t)) atBot (𝓝 (axisPoint σ)) := by
      have hc := (ψ.continuousAt (ψ.map_target hat)).tendsto
      rw [ψ.right_inv hat] at hc
      exact hc.comp hlim
    have hj : ∀ j, j ≠ 0 → j ≠ i → ψ (γ T) j = 0 := fun j h0 hji =>
      eq_zero_of_tendsto_atBot hσi hd hlimψ le_rfl h0 hji
    have hne : ψ (γ T) ≠ axisPoint σ := fun h => by
      have hfix : ∀ t, γ t = ψ.symm (axisPoint σ) := fun t => by
        have h0 : Z (ψ.symm (axisPoint σ)) = 0 := by
          have hr := hread (axisPoint σ) (mem_closedBall_zero_iff.2 (by rw [hax]; norm_num))
          rw [climb_axisPoint hσ, smul_zero] at hr
          exact (MorseDynamics.mdifferentiable_chart hψ).mfderiv_injective (ψ.map_target hat)
            (hr.trans (map_zero _).symm)
        have hT' : γ T = ψ.symm (axisPoint σ) := by rw [← h, ψ.left_inv (hT T le_rfl).1]
        rw [eq_const_of_zero hZ hγ (t₀ := T) (by rw [hT']; exact h0) t, hT']
      refine hlev _ hqc ?_
      have hr := hread (axisPoint σ) (mem_closedBall_zero_iff.2 (by rw [hax]; norm_num))
      rw [climb_axisPoint hσ, smul_zero] at hr
      rw [hfix 0]
      exact (MorseDynamics.mdifferentiable_chart hψ).mfderiv_injective (ψ.map_target hat)
        (hr.trans (map_zero _).symm)
    obtain ⟨p, τ, hτ, hp0, hpτ, hp⟩ := exists_curve_to_ovalLoop hσi hj (hT T le_rfl).2 hne
    have hend : γ (T + τ) = ψ.symm (p τ) := by
      have := (eq_symm_of_model hψ hball hZ hread (hγ.comp_add T) hτ
        fun t ht => ⟨(hp t ht).1.trans (by norm_num), (hp t ht).2⟩).1
          (by simp [hp0, ψ.left_inv (hT T le_rfl).1])
      rwa [comp_apply, add_comm] at this
    obtain ⟨u, hu⟩ := hpτ
    have hfτ : f (γ (T + τ)) = c := by
      rw [hend, ← hu]
      exact (hfy _ (mem_closedBall_zero_iff.2 (hu ▸ (hp τ ⟨hτ, le_rfl⟩).1))).2
        (ovalLoop_spec hσi u).1
    have hmono := strictMono_comp (hf.mdifferentiable (by simp)) hinc hγ fun t h0 => hlev _ hqc (by
      rw [eq_const_of_zero hZ hγ (t₀ := t) h0 0]; exact h0)
    have h0 : T + τ = 0 := hmono.injective (hfτ.trans hqc.symm)
    exact ⟨p τ, ⟨u, hu⟩, by rw [← hend, h0]⟩

end FloerAnalysis.SpinClass
