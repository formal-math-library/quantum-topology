import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.PuncturedSphere
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model.Sanity
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for the standard punctured spheres

* The disc, the annulus and the pair of pants.
* For every `n ≥ 1` the model is compact and connected, and its frontier consists of `n` pairwise
  disjoint round circles.
* Every standard extended surface with `n` circles is homeomorphic to the model.
* A point in a hole, and a point outside the outer circle, are not in the model.
-/

namespace ModularFunctor

open Set Metric Complex

/-- Apart from the annulus the model is the chart range of the standard extended surfaces. -/
theorem puncturedSphere_eq_modelSurface {n : ℕ} (h : n ≠ 2) :
    puncturedSphere n = modelSurface n := by
  ext z
  simp [puncturedSphere, h, modelSurface, modelRadius, modelCentre]

theorem puncturedSphere_one : puncturedSphere 1 = closedBall (0 : ℂ) 1 := by
  ext z
  simp [puncturedSphere]

theorem puncturedSphere_two : puncturedSphere 2 = {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  simp [puncturedSphere]

theorem puncturedSphere_three :
    puncturedSphere 3 = {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 6 ≤ ‖z + 1 / 3‖ ∧ 1 / 6 ≤ ‖z - 1 / 3‖} := by
  ext z
  simp [puncturedSphere, Fin.forall_fin_succ]
  norm_num

theorem zero_notMem_puncturedSphere_two : (0 : ℂ) ∉ puncturedSphere 2 := by
  simp [puncturedSphere_two]

theorem three_notMem_puncturedSphere (n : ℕ) : (3 : ℂ) ∉ puncturedSphere n := by
  rw [puncturedSphere]
  split_ifs with h
  · simp
    norm_num
  · intro h3
    have := h3.1
    norm_num at this

/-- Every standard extended surface with `n` circles is homeomorphic to the fixed model. -/
theorem nonempty_homeomorph_puncturedSphere {n : ℕ} (Q : StandardSurface n) :
    Nonempty (Q.carrier ≃ₜ puncturedSphere n) := by
  by_cases h : n = 2
  · subst h
    exact (StandardSurface.nonempty_homeomorph_annulus Q).map fun e =>
      e.trans (Homeomorph.setCongr puncturedSphere_two.symm)
  · exact ⟨Q.chart.trans (Homeomorph.setCongr (puncturedSphere_eq_modelSurface h).symm)⟩

/-- The centre of the `j`-th boundary circle of the model. -/
noncomputable def testCentre (n : ℕ) (j : Fin n) : ℂ :=
  if n = 2 then 0 else if (j : ℕ) = 0 then 0 else modelCentre n j

/-- The radius of the `j`-th boundary circle of the model. -/
noncomputable def testRadius (n : ℕ) (j : Fin n) : ℝ :=
  if n = 2 then (if (j : ℕ) = 0 then 2 else 1) else if (j : ℕ) = 0 then 1 else modelRadius n

theorem testRadius_pos {n : ℕ} (j : Fin n) : 0 < testRadius n j := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  have : 0 < modelRadius n := by rw [modelRadius]; positivity
  unfold testRadius
  split_ifs <;> linarith

theorem testCentre_zero {n : ℕ} (hn : 0 < n) : testCentre n ⟨0, hn⟩ = 0 := by
  simp [testCentre]

/-- A hole, with its edge, lies inside the outer circle. -/
theorem hole_inside {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : (i : ℕ) ≠ 0) {y : ℂ}
    (hy : ‖y - testCentre n i‖ ≤ testRadius n i) : ‖y‖ < testRadius n ⟨0, hn⟩ := by
  by_cases h2 : n = 2
  · simp [testCentre, testRadius, h2, hi] at hy ⊢
    linarith
  · simp [testCentre, testRadius, h2, hi] at hy ⊢
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    have h3 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have hc : ‖modelCentre n i‖ * n + 2 ≤ n := by
      rw [modelCentre, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hnR,
        div_mul_cancel₀ _ hnR.ne']
      rcases abs_cases (2 * ((i : ℕ) : ℝ) - n) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
    have hrn : modelRadius n * n = 1 / 2 := by
      rw [modelRadius]
      field_simp
    have := norm_le_norm_add_norm_sub' y (modelCentre n i)
    nlinarith

/-- Two different holes, with their edges, are disjoint. -/
theorem holes_apart {n : ℕ} {i j : Fin n} (hi : (i : ℕ) ≠ 0) (hj : (j : ℕ) ≠ 0) (hne : i ≠ j)
    {z : ℂ} (hz : ‖z - testCentre n j‖ ≤ testRadius n j) :
    testRadius n i < ‖z - testCentre n i‖ := by
  have hne' : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
  by_cases h2 : n = 2
  · omega
  · simp only [testCentre, testRadius, if_neg h2, if_neg hi, if_neg hj] at hz ⊢
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
    have hij : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := by
      have : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (i : ℕ)| := Int.one_le_abs
        (sub_ne_zero.2 (by exact_mod_cast hne'.symm))
      exact_mod_cast this
    have hc : 2 ≤ ‖modelCentre n j - modelCentre n i‖ * n := by
      rw [modelCentre, modelCentre, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hnR, div_mul_cancel₀ _ hnR.ne',
        show 2 * ((j : ℕ) : ℝ) - n - (2 * ((i : ℕ) : ℝ) - n) =
          2 * (((j : ℕ) : ℝ) - (i : ℕ)) by ring, abs_mul]
      norm_num
      linarith
    have hrn : modelRadius n * n = 1 / 2 := by
      rw [modelRadius]
      field_simp
    have := norm_sub_le_norm_sub_add_norm_sub (modelCentre n j) z (modelCentre n i)
    rw [norm_sub_rev (modelCentre n j) z] at this
    nlinarith

/-- The boundary circles are pairwise disjoint. -/
theorem sphere_disjoint {n : ℕ} :
    Pairwise fun i j : Fin n =>
      Disjoint (sphere (testCentre n i) (testRadius n i))
        (sphere (testCentre n j) (testRadius n j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  rw [mem_sphere, dist_eq_norm] at hi hj
  by_cases h0 : (i : ℕ) = 0
  · have hn : 0 < n := i.pos
    obtain rfl : i = ⟨0, hn⟩ := Fin.ext h0
    have hj0 : (j : ℕ) ≠ 0 := fun h => hij (Fin.ext h.symm)
    rw [testCentre_zero, sub_zero] at hi
    linarith [hole_inside hn hj0 hj.le]
  · by_cases hj0 : (j : ℕ) = 0
    · have hn : 0 < n := j.pos
      obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj0
      rw [testCentre_zero, sub_zero] at hj
      linarith [hole_inside hn h0 hi.le]
    · linarith [holes_apart h0 hj0 hij hj.le]

theorem mem_puncturedSphere_iff {n : ℕ} (hn : 0 < n) (z : ℂ) :
    z ∈ puncturedSphere n ↔ ‖z‖ ≤ testRadius n ⟨0, hn⟩ ∧
      ∀ j : Fin n, (j : ℕ) ≠ 0 → testRadius n j ≤ ‖z - testCentre n j‖ := by
  by_cases h : n = 2
  · subst h
    simp [puncturedSphere_two, testCentre, testRadius, Fin.forall_fin_two, and_comm]
  · rw [puncturedSphere_eq_modelSurface h]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by simpa [testRadius, h] using h₁,
        fun j hj => by simpa [testCentre, testRadius, h, hj] using h₂ j hj⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by simpa [testRadius, h] using h₁,
        fun j hj => by simpa [testCentre, testRadius, h, hj] using h₂ j hj⟩

theorem isClosed_puncturedSphere (n : ℕ) : IsClosed (puncturedSphere n) := by
  by_cases h : n = 2
  · subst h
    rw [puncturedSphere_two]
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · rw [puncturedSphere_eq_modelSurface h]
    have h : IsClosed {z : ℂ | ∀ j : Fin n, (j : ℕ) ≠ 0 →
        modelRadius n ≤ ‖z - modelCentre n j‖} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    exact (isClosed_le continuous_norm continuous_const).inter h

theorem isCompact_puncturedSphere (n : ℕ) : IsCompact (puncturedSphere n) := by
  refine isCompact_of_isClosed_isBounded (isClosed_puncturedSphere n)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_)
  rw [puncturedSphere] at hz
  rw [mem_closedBall, dist_zero_right]
  split_ifs at hz with h
  · exact hz.2
  · linarith [hz.1]

/-- The frontier of the model consists of `n` circles. -/
theorem frontier_puncturedSphere {n : ℕ} (hn : 0 < n) :
    frontier (puncturedSphere n) = ⋃ j : Fin n, sphere (testCentre n j) (testRadius n j) := by
  have hcl := isClosed_puncturedSphere n
  ext z
  rw [hcl.frontier_eq, Set.mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro ⟨hzA, hint⟩
    by_contra hne
    push Not at hne
    obtain ⟨h₀, h₁⟩ := (mem_puncturedSphere_iff hn z).1 hzA
    have hopen : IsOpen (ball (0 : ℂ) (testRadius n ⟨0, hn⟩) ∩
        ⋂ j ∈ {j : Fin n | (j : ℕ) ≠ 0}, (closedBall (testCentre n j) (testRadius n j))ᶜ) :=
      isOpen_ball.inter
        ((Set.toFinite _).isOpen_biInter fun j _ => isClosed_closedBall.isOpen_compl)
    refine hint (mem_interior.2 ⟨_, fun y hy => ?_, hopen, ?_, ?_⟩)
    · simp only [Set.mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, Set.mem_iInter,
        Set.mem_compl_iff, mem_closedBall, not_le, Set.mem_ofPred_eq] at hy
      exact (mem_puncturedSphere_iff hn y).2 ⟨hy.1.le, fun j hj => (hy.2 j hj).le⟩
    · rw [mem_ball, dist_zero_right]
      refine lt_of_le_of_ne h₀ fun h => hne ⟨0, hn⟩ ?_
      rw [mem_sphere, dist_eq_norm, testCentre_zero, sub_zero, h]
    · simp only [Set.mem_iInter, Set.mem_compl_iff, mem_closedBall, not_le, Set.mem_ofPred_eq,
        dist_eq_norm]
      intro j hj
      exact lt_of_le_of_ne (h₁ j hj) fun h => hne j (by rw [mem_sphere, dist_eq_norm, h])
  · rintro ⟨j, hj⟩
    have hr := (testRadius_pos j).ne'
    have hjn : ‖z - testCentre n j‖ = testRadius n j := by rwa [mem_sphere, dist_eq_norm] at hj
    by_cases h0 : (j : ℕ) = 0
    · obtain rfl : j = ⟨0, hn⟩ := Fin.ext h0
      rw [testCentre_zero, sub_zero] at hjn
      refine ⟨(mem_puncturedSphere_iff hn z).2 ⟨hjn.le, fun i hi => ?_⟩, fun h => ?_⟩
      · by_contra hlt
        linarith [hole_inside hn hi (not_le.1 hlt).le]
      · have hsub : puncturedSphere n ⊆ closedBall (0 : ℂ) (testRadius n ⟨0, hn⟩) := fun y hy => by
          rw [mem_closedBall, dist_zero_right]
          exact ((mem_puncturedSphere_iff hn y).1 hy).1
        have := interior_mono hsub h
        rw [interior_closedBall _ hr, mem_ball, dist_zero_right] at this
        linarith
    · refine ⟨(mem_puncturedSphere_iff hn z).2 ⟨(hole_inside hn h0 hjn.le).le, fun i hi => ?_⟩,
        fun h => ?_⟩
      · rcases eq_or_ne i j with rfl | hne
        · exact hjn.ge
        · exact (holes_apart hi h0 hne hjn.le).le
      · have hsub : puncturedSphere n ⊆ (ball (testCentre n j) (testRadius n j))ᶜ := fun y hy => by
          rw [Set.mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
          exact ((mem_puncturedSphere_iff hn y).1 hy).2 j h0
        have := interior_mono hsub h
        rw [interior_compl, closure_ball _ hr] at this
        exact this (sphere_subset_closedBall hj)

/-- The model is connected: every point is joined to the outer circle by a vertical segment. -/
theorem isConnected_puncturedSphere {n : ℕ} (hn : 0 < n) : IsConnected (puncturedSphere n) := by
  set R : ℝ := testRadius n ⟨0, hn⟩ with hR
  have hRpos : 0 < R := testRadius_pos _
  have hout : sphere (0 : ℂ) R ⊆ puncturedSphere n := by
    intro z hz
    have : z ∈ frontier (puncturedSphere n) := by
      rw [frontier_puncturedSphere hn]
      refine Set.mem_iUnion.2 ⟨⟨0, hn⟩, ?_⟩
      rwa [testCentre_zero]
    exact (isClosed_puncturedSphere n).frontier_subset this
  have hS : IsConnected (sphere (0 : ℂ) R) :=
    isConnected_sphere (by simp [Complex.rank_real_complex]) 0 hRpos.le
  refine ⟨hS.nonempty.mono hout, ?_⟩
  refine isPreconnected_of_forall (R : ℂ) fun z hz => ?_
  obtain ⟨hzR, hzh⟩ := (mem_puncturedSphere_iff hn z).1 hz
  set ε : ℝ := if 0 ≤ z.im then 1 else -1 with hε
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hεim : ε * z.im = |z.im| := by
    rw [hε]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  set T : ℝ := Real.sqrt (R ^ 2 - z.re ^ 2) - |z.im| with hT
  have hzsq : z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) hzR 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  have hT0 : 0 ≤ T := by
    rw [hT, sub_nonneg]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  let f : ℝ → ℂ := fun t => z + ((t * ε : ℝ) : ℂ) * Complex.I
  have fre : ∀ t, (f t).re = z.re := fun t => by simp [f]
  have fim : ∀ t, (f t).im = z.im + t * ε := fun t => by simp [f]
  have key : ∀ t : ℝ, (z.im + t * ε) * (z.im + t * ε) = (|z.im| + t) ^ 2 := fun t => by
    linear_combination (2 * t) * hεim + t ^ 2 * hε2 - sq_abs z.im
  have far : ∀ t, 0 ≤ t → ∀ c : ℝ, ‖z - c‖ ≤ ‖f t - c‖ := by
    intro t ht c
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, fre, fim, sub_zero, key]
    nlinarith [mul_nonneg ht (abs_nonneg z.im), sq_abs z.im]
  have real : ∀ j : Fin n, ∃ c : ℝ, testCentre n j = c := fun j => by
    unfold testCentre
    split_ifs
    exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨_, rfl⟩]
  have near : ∀ t, 0 ≤ t → t ≤ T → ‖f t‖ ≤ R := by
    intro t ht htT
    rw [Complex.norm_def, Real.sqrt_le_left hRpos.le, Complex.normSq_apply, fre, fim, key]
    have h1 : 0 ≤ |z.im| + t := by positivity
    have h2 : (|z.im| + t) ^ 2 ≤ R ^ 2 - z.re ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ R ^ 2 - z.re ^ 2 by nlinarith)]
      exact pow_le_pow_left₀ h1 (by linarith [hT]) 2
    nlinarith
  have hf : Continuous f := by fun_prop
  refine ⟨f '' Icc 0 T ∪ sphere 0 R, Set.union_subset ?_ hout, Or.inr ?_,
    Or.inl ⟨0, ⟨le_rfl, hT0⟩, by simp [f]⟩, ?_⟩
  · rintro _ ⟨t, ⟨ht, htT⟩, rfl⟩
    refine (mem_puncturedSphere_iff hn _).2 ⟨near t ht htT, fun j hj => ?_⟩
    obtain ⟨c, hc⟩ := real j
    have := hzh j hj
    rw [hc] at this ⊢
    exact this.trans (far t ht c)
  · simp [abs_of_pos hRpos]
  · have hend : f T ∈ sphere (0 : ℂ) R := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_iff_eq_sq
        (Complex.normSq_nonneg _) hRpos.le, Complex.normSq_apply, fre, fim, key]
      have h2 : (|z.im| + T) ^ 2 = R ^ 2 - z.re ^ 2 := by
        rw [hT, add_sub_cancel, Real.sq_sqrt (by nlinarith)]
      nlinarith
    exact (isPreconnected_Icc.image f hf.continuousOn).union (f T) ⟨T, ⟨hT0, le_rfl⟩, rfl⟩ hend
      hS.isPreconnected

end ModularFunctor
