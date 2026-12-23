import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.FiberwiseBoundary

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)

namespace DiskBundle.FultonMacPhersonBundleCore

open Set Manifold SphereConfigurationSpace

/-- A point of `EC̄_n(π)` whose fibre coordinate is a genuine configuration `c` of `C_n(S^d, ∞)`
(written out as its Fulton–MacPherson coordinates) is not on `∂^fib EC̄_n(π)`.

Catalogue: ht-con-vertical-tangent-bundle. -/
theorem conf_not_mem_fiberwiseBoundaryFM :
    ∀ (d n : ℕ) (Z : DiskBundle 𝓘(ℝ, ℝ) ℝ d) (F : Z.FultonMacPhersonBundleCore n) (b : ℝ)
      (c : SphereConfigurationSpace d n),
      (⟨b, (show FultonMacPherson d n from
          ⟨fmCoord (withInfty c), subset_closure ⟨c, rfl⟩⟩)⟩ : F.TotalSpace) ∉
        F.fiberwiseBoundaryFM := by
  intro d n Z F b c h
  apply h
  rintro (_ | i) (_ | j) hij
  · rfl
  · exact absurd hij.symm (c.1 j).2
  · exact absurd hij (c.1 i).2
  · exact congrArg some (c.2 (Subtype.ext hij))

variable {d n : ℕ} {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Z : DiskBundle J B d}

/-- In `C̄_n(S^d, ∞)` the label `∞` always sits at the north pole. -/
theorem position_none' (p : FultonMacPherson d n) : p.1.1 none = EuclideanSpace.northPole d := by
  have : closure (range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c)) ⊆
      {q | q.1 none = EuclideanSpace.northPole d} :=
    closure_minimal (by rintro _ ⟨c, rfl⟩; exact rfl)
      (isClosed_eq ((continuous_apply none).comp continuous_fst) continuous_const)
  exact this p.2

/-- `stereoEquator` is a left inverse of `stereoEquatorSymm`. -/
theorem stereo_stereoSymm (y : 𝔼 d) :
    EuclideanSpace.stereoEquator d (EuclideanSpace.stereoEquatorSymm d y) = y := by
  have hs : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have h1 : 1 - (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) = 2 / (‖y‖ ^ 2 + 1) := by
    field_simp
    ring
  ext i
  simp only [EuclideanSpace.stereoEquator, EuclideanSpace.stereoEquatorSymm, PiLp.smul_apply,
    PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
  rw [h1]
  field_simp

/-- Points of the open disk go to the open lower hemisphere. -/
theorem stereoSymm_last_neg {y : 𝔼 d} (hy : ‖y‖ < 1) :
    (EuclideanSpace.stereoEquatorSymm d y : 𝔼 (d + 1)) (Fin.last d) < 0 := by
  simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_last]
  exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg y]) (by positivity)

/-- On the open lower hemisphere, `stereoEquator` has norm `< 1` and `stereoEquatorSymm` undoes
it. -/
theorem stereo_lower {x : Metric.sphere (0 : 𝔼 (d + 1)) 1}
    (hx : (x : 𝔼 (d + 1)) (Fin.last d) < 0) :
    ‖EuclideanSpace.stereoEquator d x‖ < 1 ∧
      EuclideanSpace.stereoEquatorSymm d (EuclideanSpace.stereoEquator d x) = x := by
  set a := (x : 𝔼 (d + 1)) (Fin.last d) with ha
  have h1a : 0 < 1 - a := by linarith
  have hx1 : ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 + a ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : 𝔼 (d + 1))
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_castSucc] at h
    linarith
  have hy : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 = (1 - a ^ 2) / (1 - a) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [EuclideanSpace.stereoEquator, PiLp.smul_apply, smul_eq_mul,
      mul_pow, ← Finset.mul_sum, ← ha]
    rw [show ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 = 1 - a ^ 2 by
      linarith, inv_pow, div_eq_inv_mul]
  have hne : 1 - a ≠ 0 := h1a.ne'
  have hy' : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 = (1 + a) / (1 - a) := by
    rw [hy, show 1 - a ^ 2 = (1 + a) * (1 - a) by ring, pow_two, mul_div_mul_right _ _ hne]
  refine ⟨?_, ?_⟩
  · have hlt : (1 + a) / (1 - a) < 1 := (div_lt_one h1a).2 (by linarith)
    nlinarith [norm_nonneg (EuclideanSpace.stereoEquator d x)]
  have hp : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1 = 2 / (1 - a) := by
    rw [hy', div_add_one hne]
    ring
  have hm : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 - 1 = 2 * a / (1 - a) := by
    rw [hy', div_sub_one hne]
    ring
  have hs : 2 / (‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1) = 1 - a := by
    rw [hp, div_div_eq_mul_div, mul_div_assoc]
    ring
  have hl : (‖EuclideanSpace.stereoEquator d x‖ ^ 2 - 1) /
      (‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1) = a := by
    rw [hp, hm, div_div_div_cancel_right₀ hne, mul_div_assoc]
    ring
  apply Subtype.ext
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_last]
    exact hl
  | cast j =>
    simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_castSucc]
    rw [hs]
    simp only [EuclideanSpace.stereoEquator, PiLp.smul_apply, smul_eq_mul, ← ha]
    field_simp

/-- An element of `Diff(D^d, ∂)` maps the open unit ball into itself. -/
theorem norm_apply_lt_one (σ : diffDiskBoundary d) {y : 𝔼 d} (hy : ‖y‖ < 1) :
    ‖(σ : Equiv.Perm (𝔼 d)) y‖ < 1 := by
  by_contra h
  have hw : (σ : Equiv.Perm (𝔼 d)) y ∈ (Metric.ball 0 1)ᶜ := by
    rw [mem_compl_iff, mem_ball_zero_iff]
    exact h
  have h2 := σ.2.2.self_of_nhdsSet _ hw
  rw [(σ : Equiv.Perm (𝔼 d)).injective h2] at h
  exact h hy

/-- `σ⁻¹` undoes the action of `σ ∈ Diff(D^d, ∂)` on `S^d`. -/
theorem sphereAct_inv_sphereAct (σ : diffDiskBoundary d)
    (x : Metric.sphere (0 : 𝔼 (d + 1)) 1) :
    diffDiskBoundary.sphereAct σ⁻¹ (diffDiskBoundary.sphereAct σ x) = x := by
  by_cases hx : (x : 𝔼 (d + 1)) (Fin.last d) < 0
  · obtain ⟨hn, hinv⟩ := stereo_lower hx
    have hlt := norm_apply_lt_one σ hn
    unfold diffDiskBoundary.sphereAct
    rw [if_pos hx, if_pos (stereoSymm_last_neg hlt), stereo_stereoSymm]
    change EuclideanSpace.stereoEquatorSymm d
      (((σ : Equiv.Perm (𝔼 d))⁻¹)
        ((σ : Equiv.Perm (𝔼 d)) (EuclideanSpace.stereoEquator d x))) = x
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, hinv]
  · unfold diffDiskBoundary.sphereAct
    rw [if_neg hx, if_neg hx]

/-- The transitions of `EC̄^n(π)` preserve `∂C̄_n(S^d, ∞)`: they move the positions by an
injective map of `S^d` fixing `∞`. -/
theorem coordChange_mem_boundary_iff (F : Z.FultonMacPhersonBundleCore n) (i j : Z.ι) (b : B)
    (p : FultonMacPherson d n) :
    F.coordChange i j b p ∈ FultonMacPherson.boundary ↔ p ∈ FultonMacPherson.boundary := by
  have hpos : (F.coordChange i j b p).1.1 =
      diffDiskBoundary.sphereAct (Z.coordChange i j b) ∘ p.1.1 := by
    funext o
    cases o with
    | none =>
      rw [Function.comp_apply, position_none', position_none']
      unfold diffDiskBoundary.sphereAct
      rw [if_neg]
      simp only [EuclideanSpace.northPole, PiLp.single_eq_same, not_lt, zero_le_one]
    | some k => exact F.coordChange_position i j b p k
  have hinj : Function.Injective (diffDiskBoundary.sphereAct (Z.coordChange i j b)) :=
    Function.LeftInverse.injective (sphereAct_inv_sphereAct (Z.coordChange i j b))
  change ¬ Function.Injective (F.coordChange i j b p).1.1 ↔ ¬ Function.Injective p.1.1
  rw [hpos, Function.Injective.of_comp_iff hinj]

/-- `∂^fib EC̄_n(π)` does not depend on the chart: a point over the base set of chart `i` lies on
it iff its coordinate in chart `i` lies in `∂C̄_n(S^d, ∞)`.

Catalogue: ht-con-vertical-tangent-bundle. -/
theorem mem_fiberwiseBoundaryFM_iff (F : Z.FultonMacPhersonBundleCore n) (x : F.TotalSpace)
    (i : Z.ι) :
    x ∈ F.fiberwiseBoundaryFM ↔
      F.coordChange (F.indexAt x.1) i x.1 x.2 ∈ FultonMacPherson.boundary :=
  (coordChange_mem_boundary_iff F (F.indexAt x.1) i x.1 x.2).symm

/-- `C̄_n(S^d, ∞)` is compact. -/
theorem compactSpace_fm : CompactSpace (FultonMacPherson d n) := by
  have hb : ∀ v : 𝔼 (d + 1), ‖‖v‖⁻¹ • v‖ ≤ 1 := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [smul_zero, norm_zero]
      exact zero_le_one
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  let K : Set ((Option (Fin n) → Metric.sphere (0 : 𝔼 (d + 1)) 1) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ENNReal)) :=
    univ ×ˢ (univ.pi (fun _ => univ.pi fun _ => Metric.closedBall 0 1) ×ˢ univ)
  have hK : IsCompact K := isCompact_univ.prod
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1).prod
      isCompact_univ)
  have hKc : IsClosed K := isClosed_univ.prod
    ((isClosed_set_pi fun _ _ => isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).prod
      isClosed_univ)
  refine isCompact_iff_compactSpace.1 (hK.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ hKc))
  rintro _ ⟨c, rfl⟩
  exact ⟨trivial, fun i _ j _ => mem_closedBall_zero_iff.2 (hb _), trivial⟩

/-- `stereoEquatorSymm` never hits `∞`. -/
theorem stereoSymm_ne_northPole (y : 𝔼 d) :
    EuclideanSpace.stereoEquatorSymm d y ≠ EuclideanSpace.northPole d := by
  intro h
  have h' := congrArg (fun x : Metric.sphere (0 : 𝔼 (d + 1)) 1 =>
    (x : 𝔼 (d + 1)) (Fin.last d)) h
  simp only [EuclideanSpace.stereoEquatorSymm, EuclideanSpace.northPole, PiLp.toLp_apply,
    Fin.snoc_last, PiLp.single_apply, if_true] at h'
  rw [div_eq_one_iff_eq (by positivity)] at h'
  linarith

/-- The squared distance from `stereoEquatorSymm y` to `∞` is `4 / (‖y‖² + 1)`. -/
theorem norm_stereoSymm_sub_northPole_sq (y : 𝔼 d) :
    ‖(EuclideanSpace.stereoEquatorSymm d y : 𝔼 (d + 1)) -
      (EuclideanSpace.northPole d : 𝔼 (d + 1))‖ ^ 2 = 4 / (‖y‖ ^ 2 + 1) := by
  have ha : ‖(EuclideanSpace.stereoEquatorSymm d y : 𝔼 (d + 1))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (EuclideanSpace.stereoEquatorSymm d y).2
  have hN : ‖(EuclideanSpace.northPole d : 𝔼 (d + 1))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (EuclideanSpace.northPole d).2
  have hi : inner ℝ (EuclideanSpace.stereoEquatorSymm d y : 𝔼 (d + 1))
      (EuclideanSpace.northPole d : 𝔼 (d + 1)) =
        (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := by
    rw [EuclideanSpace.northPole, EuclideanSpace.inner_single_right]
    simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_last, one_mul,
      conj_trivial]
  rw [norm_sub_sq_real, ha, hN, hi]
  have hs : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  field_simp
  ring

/-- `∂C̄_{n+1}(S^{d+1}, ∞)` is nonempty: a limit of configurations whose first point runs to `∞`
(it exists by compactness) has that point at `∞`, colliding with the label `∞`. -/
theorem boundary_nonempty (d n : ℕ) :
    (FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) (n + 1))).Nonempty := by
  have := compactSpace_fm (d := d + 1) (n := n + 1)
  let e0 : 𝔼 (d + 1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by
    simp only [e0, PiLp.norm_single, norm_one]
  let pos : ℕ → Fin (n + 1) →
      ({EuclideanSpace.northPole (d + 1)}ᶜ : Set (Metric.sphere (0 : 𝔼 (d + 2)) 1)) :=
    fun k j => ⟨EuclideanSpace.stereoEquatorSymm (d + 1)
      ((((k : ℝ) + 1) * (((j : ℕ) : ℝ) + 1)) • e0),
      Set.mem_compl_singleton_iff.2 (stereoSymm_ne_northPole _)⟩
  have hinj : ∀ k, Function.Injective (pos k) := by
    intro k j j' h
    have h1 := congrArg (fun x : ({EuclideanSpace.northPole (d + 1)}ᶜ :
      Set (Metric.sphere (0 : 𝔼 (d + 2)) 1)) =>
        EuclideanSpace.stereoEquator (d + 1)
          (x : Metric.sphere (0 : 𝔼 (d + 2)) 1) 0) h
    simp only [pos, stereo_stereoSymm, e0, PiLp.smul_apply, PiLp.single_apply, if_true,
      smul_eq_mul, mul_one] at h1
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 := mul_left_cancel₀ hk h1
    exact Fin.ext (Nat.cast_injective (add_right_cancel h2))
  let u : ℕ → FultonMacPherson (d + 1) (n + 1) := fun k =>
    ⟨fmCoord (withInfty ⟨pos k, hinj k⟩), subset_closure ⟨_, rfl⟩⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_clusterPt (f := Filter.map u Filter.atTop)
    (by rw [Filter.principal_univ]; exact le_top)
  refine ⟨p, fun hinjp => ?_⟩
  let f : FultonMacPherson (d + 1) (n + 1) → 𝔼 (d + 2) :=
    fun q => (q.1.1 (some 0) : 𝔼 (d + 2))
  have hcont : Continuous f :=
    continuous_subtype_val.comp
      ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))
  have hcl := hp.map hcont.continuousAt (Filter.tendsto_map'_iff.2 Filter.tendsto_map)
  have hlim : Filter.Tendsto (f ∘ u) Filter.atTop
      (nhds (EuclideanSpace.northPole (d + 1) : 𝔼 (d + 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h0
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h0
    have hsq := norm_stereoSymm_sub_northPole_sq (d := d + 1)
      ((((k : ℝ) + 1) * ((((0 : Fin (n + 1)) : ℕ) : ℝ) + 1)) • e0)
    rw [norm_smul, he0, mul_one, Fin.val_zero, Nat.cast_zero, zero_add, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hsq
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle :
        ‖(f ∘ u) k - (EuclideanSpace.northPole (d + 1) : 𝔼 (d + 2))‖ ^ 2 ≤
        (2 * (1 / ((k : ℝ) + 1))) ^ 2 := by
      change ‖(EuclideanSpace.stereoEquatorSymm (d + 1)
        ((((k : ℝ) + 1) * ((((0 : Fin (n + 1)) : ℕ) : ℝ) + 1)) • e0) :
          𝔼 (d + 2)) -
        (EuclideanSpace.northPole (d + 1) : 𝔼 (d + 2))‖ ^ 2 ≤ _
      rw [Fin.val_zero, Nat.cast_zero, zero_add, mul_one, hsq, mul_one_div, div_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
        (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2) (by linarith)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle
  have hN : f p = (EuclideanSpace.northPole (d + 1) : 𝔼 (d + 2)) :=
    eq_of_nhds_neBot (hcl.mono hlim)
  have h0 : p.1.1 (some 0) = p.1.1 none := by
    rw [position_none']
    exact Subtype.ext hN
  exact Option.some_ne_none 0 (hinjp h0)

/-- The identity of `Diff(D^d, ∂)` acts trivially on `S^d`. -/
theorem sphereAct_one' (x : Metric.sphere (0 : 𝔼 (d + 1)) 1) : diffDiskBoundary.sphereAct 1 x = x := by
  unfold diffDiskBoundary.sphereAct
  split_ifs with h
  · exact (stereo_lower h).2
  · rfl

/-- `∂^fib EC̄_1(π)` is nonempty for some `(D^1, ∂)`-bundle over `ℝ` (proof: the product): some
associated `C̄_1(S^1, ∞)`-bundle has a point on its fibrewise boundary.

Catalogue: ht-con-vertical-tangent-bundle. -/
theorem exists_mem_fiberwiseBoundaryFM :
    ∃ (Z : DiskBundle 𝓘(ℝ, ℝ) ℝ 1) (F : Z.FultonMacPhersonBundleCore 1) (x : F.TotalSpace),
      x ∈ F.fiberwiseBoundaryFM := by
  let Z : DiskBundle 𝓘(ℝ, ℝ) ℝ 1 :=
    { ι := Unit
      baseSet := fun _ => Set.univ
      isOpen_baseSet := fun _ => isOpen_univ
      indexAt := fun _ => ()
      mem_baseSet_at := fun _ => trivial
      coordChange := fun _ _ _ => 1
      coordChange_self := fun _ _ _ => rfl
      coordChange_comp := fun _ _ _ _ _ => mul_one 1
      contMDiffOn_coordChange := fun _ _ => contMDiff_snd.contMDiffOn
      collarRadius := fun _ => 0
      collarRadius_lt_one := fun _ => zero_lt_one
      coordChange_collar := fun _ _ _ _ _ _ => rfl }
  let F : Z.FultonMacPhersonBundleCore 1 :=
    { baseSet := fun _ => Set.univ
      isOpen_baseSet := fun _ => isOpen_univ
      indexAt := fun _ => ()
      mem_baseSet_at := fun _ => trivial
      coordChange := fun _ _ _ p => p
      coordChange_self := fun _ _ _ _ => rfl
      continuousOn_coordChange := fun _ _ => continuous_snd.continuousOn
      coordChange_comp := fun _ _ _ _ _ _ => rfl
      baseSet_eq := rfl
      indexAt_eq := rfl
      coordChange_position := fun _ _ _ p k => (sphereAct_one' (p.1.1 (some k))).symm }
  obtain ⟨p, hp⟩ := boundary_nonempty 0 0
  exact ⟨Z, F, ⟨0, p⟩, hp⟩

end DiskBundle.FultonMacPhersonBundleCore
