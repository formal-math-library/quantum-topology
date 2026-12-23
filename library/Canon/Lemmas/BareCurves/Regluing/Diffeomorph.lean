/-
Lemmas only: a surface that contains a given one without small discs is diffeomorphic to it.
-/
import Canon.Lemmas.BareCurves.Regluing.Descent
import Canon.Lemmas.BareCurves.Regluing.Doubles
import Canon.Lemmas.BareCurves.Regluing.Glue
import Canon.Lemmas.BareCurves.Regluing.Reality
import Canon.Lemmas.BareCurves.Regluing.Tails

/-!
# A surface that contains a given one without small discs is diffeomorphic to it

The diffeomorphism of the doubles respects the copies, since it does off small discs.

## Main results

* `BareCurves.exists_diffeomorph_form`: a diffeomorphism that is holomorphic off the discs, and its
  form in the discs.
-/

open Filter Manifold Metric Set SkeinCount Topology
open StableMappingClass.Moduli (ring)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

open Double

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]

omit [BorderedRiemannSurface T] in
/-- A map of surfaces is complex linear for the structure that a holomorphic coordinate `F` of the
double gives. -/
theorem mfderiv_eq_turn {θ : T → S} {q : T} (hθ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) θ q)
    {F : Double S → ℂ} {C : Set (Double S)} (hC : IsOpen C) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F C)
    (hi : InjOn F C) (hq : upper (θ q) ∈ C) {g : T → ℂ} (hg : g =ᶠ[𝓝 q] fun t => F (upper (θ t)))
    {d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} (hd : d = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g q)
    {v w : EuclideanSpace ℝ (Fin 2)} (h : d w = Complex.I * d v) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) θ q w = turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ q v) := by
  have h1 := ((hF _ hq).mdifferentiableAt (hC.mem_nhds hq)).hasMFDerivAt
  set M : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) F (upper (θ q))
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (upper (θ q)) (M.restrictScalars ℝ) :=
    ⟨h1.1, h1.2.restrictScalars ℝ⟩
  have h3 := ((h2.comp (θ q) (hasMFDerivAt_upper (θ q))).comp q
    hθ.hasMFDerivAt).congr_of_eventuallyEq hg
  have h4 (v : EuclideanSpace ℝ (Fin 2)) :
      d v = M (StatementNotions.OpenModuli.toComplex (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ q v)) := by
    rw [hd, h3.mfderiv]
    rfl
  have h5 := StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn hC hF hi hq
  have hM : Function.Injective M := by
    have h6 := (h5.mfderivToContinuousLinearEquiv (by simp)).injective
    have h7 := h5.mfderivToContinuousLinearEquiv_coe (by simp)
    exact fun a b hab => h6 ((DFunLike.congr_fun h7 a).trans
      (hab.trans (DFunLike.congr_fun h7 b).symm))
  have h6 (a : EuclideanSpace ℝ (Fin 2)) : Complex.I * StatementNotions.OpenModuli.toComplex a =
      StatementNotions.OpenModuli.toComplex (turn a) := by
    rw [StatementNotions.OpenModuli.toComplex_apply, StatementNotions.OpenModuli.toComplex_apply]
    apply Complex.ext <;> simp [turn]
  refine StatementNotions.OpenModuli.toComplex.injective (hM ?_)
  rw [← h4, h, h4, ← smul_eq_mul, ← M.map_smul, smul_eq_mul]
  exact congrArg M (h6 _)

/-- Embeddings of doubles that respect the exchange of the copies, and respect the copies off small
discs, respect the copies. -/
theorem mem_range_upper_of_discs {P : Finset T} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hd : IsDiscs fun x : {x : Double T // fold x ∈ P} => disc ρ x.1)
    (hρ : ∀ x : Double T, fold x ∈ P → ∀ z ∈ ball (0 : ℂ) 1,
      chartAt ℂ x x + ρ * z ∈ (chartAt ℂ x).target) {Θ : Double T → Double S}
    (hΘ : Continuous Θ) (hΘi : Function.Injective Θ) (h : ∀ x, Θ (swap x) = swap (Θ x))
    (h' : ∀ t : T, upper t ∉ discs P ρ (7 / 8) → Θ (upper t) ∈ range upper) (t : T) :
    Θ (upper t) ∈ range upper := by
  by_cases ht : upper t ∈ discs P ρ (7 / 8)
  swap
  · exact h' t ht
  by_cases hb : t ∈ (𝓡∂ 2).boundary T
  · have h1 : Double.swap (upper t) = upper t := (upper_eq_lower_iff.2 ⟨rfl, hb⟩).symm
    have h2 := h (upper t)
    rw [h1] at h2
    exact (isHalf_upper.mem_or_mem _).elim id fun h3 => h2.symm ▸ h3
  obtain ⟨x, z, hz, hzt⟩ := mem_iUnion.1 ht
  replace hzt : disc ρ x.1 z = upper t := hzt
  rw [mem_ball_zero_iff] at hz
  set a := chartAt ℂ x.1 x.1
  have htar {w : ℂ} (hw : ‖w‖ < 1) := hρ x x.2 w (mem_ball_zero_iff.2 hw)
  have hup {w : ℂ} (h0 : 0 < (a + ρ * w).im) : ∃ s, disc ρ x.1 w = upper s :=
    ⟨_, point_of_nonneg _ h0.le⟩
  have hfix {w : ℂ} (hw : ‖w‖ < 1) (h0 : 0 < (a + ρ * w).im) :
      Double.swap (disc ρ x.1 w) ≠ disc ρ x.1 w := fun h1 => by
    have h2 := (chartAt_apply_swap x.1 ((chartAt ℂ x.1).map_target (htar hw))).2
    rw [show (chartAt ℂ x.1).symm (a + ρ * w) = disc ρ x.1 w from rfl, h1] at h2
    have h3 : chartAt ℂ x.1 (disc ρ x.1 w) = a + ρ * w := (chartAt ℂ x.1).right_inv (htar hw)
    rw [h3, eq_comm, Complex.conj_eq_iff_im] at h2
    exact h0.ne' h2
  have hz0 : 0 < (a + ρ * z).im := by
    have hz1 := htar (hz.trans (by norm_num))
    have h1 : chartAt ℂ x.1 (disc ρ x.1 z) = a + ρ * z := (chartAt ℂ x.1).right_inv hz1
    have h2 : disc ρ x.1 z ∈ (chartAt ℂ x.1).source := (chartAt ℂ x.1).map_target hz1
    rw [hzt] at h1 h2
    rw [← h1, show chartAt ℂ x.1 (upper t) = _ from coord_upper _ t]
    exact lt_of_le_of_ne (chartAt (EuclideanHalfSpace 2) (fold x.1) t).2 fun h3 => hb
      ((im_toComplex_eq_zero (chart_mem_atlas _ (fold x.1)) h2).1 h3.symm)
  -- a point higher up, off the smaller disc
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Icc (0 : ℝ) 2, ‖z + s * Complex.I‖ = 15 / 16 := by
    refine intermediate_value_Icc zero_le_two (f := fun s : ℝ => ‖z + s * Complex.I‖) (by fun_prop)
      ⟨?_, ?_⟩
    · simpa using by linarith
    · have h1 := norm_sub_le (z + (2 : ℝ) * Complex.I) z
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, Complex.norm_real] at h1
      norm_num at h1 ⊢
      linarith
  set w := z + s * Complex.I
  have hw0 : 0 < (a + ρ * w).im := by
    have h1 : (a + ρ * w).im = (a + ρ * z).im + ρ * s := by
      simp [w]
      ring
    rw [h1]
    have := mul_nonneg hρ0.le hs.1
    linarith
  have hw : Θ (disc ρ x.1 w) ∈ range upper := by
    obtain ⟨t', ht'⟩ := hup hw0
    refine ht' ▸ h' t' fun h1 => ?_
    obtain ⟨y, v, hv, hvt⟩ := mem_iUnion.1 h1
    have h2 := (hd.eq (ball_subset_ball (by norm_num) hv) (mem_ball_zero_iff.2 (hs'.trans_lt
      (by norm_num))) (hvt.trans ht'.symm : disc ρ y.1 v = disc ρ x.1 w)).2
    rw [h2, mem_ball_zero_iff, hs'] at hv
    norm_num at hv
  let Z : Set ℂ := ball 0 1 ∩ {v | -(a.im / ρ) < v.im}
  have hZ {v : ℂ} : v ∈ Z ↔ ‖v‖ < 1 ∧ 0 < (a + ρ * v).im := by
    have h1 : (a + ρ * v).im = ρ * (v.im + a.im / ρ) := by
      rw [Complex.add_im, Complex.im_ofReal_mul, mul_add, mul_div_cancel₀ _ hρ0.ne', add_comm]
    rw [h1, mul_pos_iff_of_pos_left hρ0, ← neg_lt_iff_pos_add]
    exact and_congr_left' mem_ball_zero_iff
  have hZc : IsPreconnected Z :=
    ((convex_ball 0 1).inter (convex_halfSpace_im_gt _)).isPreconnected
  have h1 : IsPreconnected ((fun v => Θ (disc ρ x.1 v)) '' Z) :=
    hZc.image _ (hΘ.comp_continuousOn
      ((hd.mdifferentiableOn x).continuousOn.mono inter_subset_left))
  have hcl := (isClosedEmbedding_upper (S := S)).isClosed_range
  have hno {v : ℂ} (hv : v ∈ Z) (h2 : Θ (disc ρ x.1 v) ∈ range upper) :
      Double.swap (Θ (disc ρ x.1 v)) ∉ range upper := fun h3 => by
    obtain ⟨y, hy⟩ := h2
    have h4 := isHalf_upper.apply_eq y (hy ▸ h3)
    rw [hy, ← h] at h4
    exact hfix (hZ.1 hv).1 (hZ.1 hv).2 (hΘi h4)
  have hwZ : w ∈ Z := hZ.2 ⟨hs'.trans_lt (by norm_num), hw0⟩
  have h2 : (fun v => Θ (disc ρ x.1 v)) '' Z ⊆ {y | Double.swap y ∈ (range upper)ᶜ} := by
    refine h1.subset_left_of_subset_union (hcl.isOpen_compl.preimage Double.continuous_swap)
      hcl.isOpen_compl (disjoint_left.2 fun y hy hy' => (isHalf_upper.mem_or_mem y).elim hy' hy) ?_
      ⟨_, ⟨w, hwZ, rfl⟩, hno hwZ hw⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (em _).elim (fun h2 => .inl (hno hv h2)) .inr
  have h3 := h2 ⟨z, hZ.2 ⟨hz.trans (by norm_num), hz0⟩, rfl⟩
  rw [← hzt]
  exact (isHalf_upper.mem_or_mem _).resolve_right h3

/-- **A surface that contains a given one without small discs** is diffeomorphic to it.  The
diffeomorphism `θ` is holomorphic off the discs, and in the discs for the structures which small
Laurent tails `f` near the rims give. -/
theorem exists_diffeomorph_form [CompactSpace T] (P : Finset T) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {S : Type} [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
      (ψ : T → S), IsAlmostAll (⋃ p ∈ P, chartDisc p r) (⋃ p ∈ P, chartDisc p ρ) ψ →
        ∃ (θ : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (f : T → Series × Series),
          EqOn θ ψ (⋃ p ∈ P, chartDisc p ρ)ᶜ ∧ ∀ p ∈ P, ‖f p‖ < ε ∧
            (p ∈ (𝓡∂ 2).boundary T → (f p).2 = 0) ∧ ∀ q ∈ chartDisc p ρ,
              let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
                mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (tailChange (f p) ∘ chartDiscCoord p ρ) q
              ∀ v w, d w = Complex.I * d v →
                mfderiv (𝓡∂ 2) (𝓡∂ 2) θ q w = turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ q v) := by
  have : Finite {x : Double T // fold x ∈ P} := (finite_fold_mem P).to_subtype
  obtain ⟨K, hK, hKt⟩ := exists_forall_tail_eq
  filter_upwards [eventually_isDiscs P, self_mem_nhdsWithin] with ρ ⟨hd, hρ⟩ hρ0 ε hε
  replace hρ0 : 0 < ρ := hρ0
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), K * (1284 * s) < ε := by
    refine nhdsWithin_le_nhds ?_
    have h1 : ContinuousAt (fun s : ℝ => K * (1284 * s)) 0 := by fun_prop
    exact h1.eventually_lt continuousAt_const (by simpa using hε)
  have hdiv : Tendsto (fun r => r / ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun r : ℝ => r / ρ) 0 := by fun_prop
      simpa [ContinuousAt] using h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr hρ0
  filter_upwards [hdiv.eventually ((eventually_exists_diffeomorph_plane 1284).and (hev.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))))] with r₀ ⟨hplane, hrε, hr⟩ S _ _ _ _ ψ h
  rw [← mul_div_cancel₀ r₀ hρ0.ne'] at h
  set r := r₀ / ρ
  have hr1 : r < 1 := hr.2.trans (by norm_num)
  obtain ⟨h1, h2⟩ := h.isMost hρ0 hρ hr1
  obtain ⟨C, F, k, hC⟩ := h1.exists_isFilled hd hr.1 hr1
  choose f hf hfk hfr using fun x => hKt r (1284 * r) (k x) hr.1 hr.2.le
    (hC.isEndCoordinate x).differentiableOn (hC.isEndCoordinate x).apply_zero (hC.norm_le x)
  choose H hH using fun x => hplane (k x) (hC.isEndCoordinate x).differentiableOn (hC.norm_le x)
  obtain ⟨Θ, hΘ, hΘ'⟩ := hC.exists_diffeomorph hd h1 hr.1 (hr.2.trans (by norm_num)) H hH
  have hball {x : Double T} {s : ℝ} (hs : s ≤ 1) (hx : x ∉ discs P ρ 1) : x ∉ discs P ρ s :=
    fun h3 => hx (iUnion_mono (fun x => image_mono (ball_subset_ball hs)) h3)
  -- the exchange of the copies
  let σ (x : {x : Double T // fold x ∈ P}) : {x : Double T // fold x ∈ P} :=
    ⟨swap x.1, (fold_swap x.1).symm ▸ x.2⟩
  have hσ (x : {x : Double T // fold x ∈ P}) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      swap (disc ρ x.1 z) = disc ρ (σ x).1 (conj z) := (disc_swap (hρ x x.2 z hz)).symm
  have hσ' (x : {x : Double T // fold x ∈ P}) (z : ℂ) (hz : z ∈ ring r 1) :
      map ψ (disc ρ (σ x).1 (conj z)) = swap (map ψ (disc ρ x.1 z)) := by
    rw [← hσ x z (mem_ball_zero_iff.2 hz.2)]
    refine h2 _ fun h3 => ?_
    obtain ⟨y, w, hw, hwz⟩ := mem_iUnion.1 h3
    have h4 := (hd.eq (ball_subset_ball hr1.le hw) (mem_ball_zero_iff.2 hz.2) hwz).2
    exact hz.1.not_gt (mem_ball_zero_iff.1 (h4 ▸ hw))
  have hψ (x : Double T) (hx : x ∉ discs P ρ 1) := h2 x (hball hr1.le hx)
  have hsw (x : Double T) : Θ (swap x) = swap (Θ x) := by
    refine hC.comp_conj hr.1 hr1 swap_swap isRealStructure_swap hσ hψ hσ' (hr.2.trans (by norm_num))
      (fun x hx => hΘ x (hball (by norm_num) hx)) (fun p z hz => ?_) x
    rw [← hH p z]
    exact hΘ' p z hz
  obtain ⟨θ, hθ⟩ := exists_diffeomorph Θ hsw (mem_range_upper_of_discs hρ0 hd hρ Θ.continuous
    Θ.injective hsw fun t ht => by
      rw [hΘ _ ht, map_upper]
      exact mem_range_self _)
  classical
  let f' (p : T) : Series × Series := if hp : p ∈ P then f ⟨upper p, hp⟩ else 0
  have hf' {p : T} (hp : p ∈ P) : f' p = f ⟨upper p, hp⟩ := dif_pos hp
  refine ⟨θ, f', fun t ht => isClosedEmbedding_upper.injective ?_, fun p hp => ?_⟩
  · rw [hθ, hΘ, map_upper]
    exact hball (by norm_num) fun h3 => ht (mul_one ρ ▸ (discs_eq hρ0 hρ le_rfl).le h3)
  rw [hf' hp]
  set x : {x : Double T // fold x ∈ P} := ⟨upper p, hp⟩
  have hHt (z : ℂ) : H x z = tailChange (f x) z := by
    rw [hH, tailChange]
    by_cases hz : ‖z‖ ≤ 5 / 8
    · rw [tailCutoff_of_le hz, zero_smul, zero_smul]
    · rw [hfk x z (by linarith)]
  refine ⟨(hf x).trans_lt hrε, fun hpb => hfr x fun u hu hu' => ?_, fun q hq v w hvw => ?_⟩
  · have h3 : σ x = x := Subtype.ext (upper_eq_lower_iff.2 ⟨rfl, hpb⟩).symm
    have h4 := hC.tail_conj hr.1 hr1 swap_swap isRealStructure_swap hσ hψ hσ' x ⟨hu, hu'⟩
    rwa [h3] at h4
  · have h3 {t : T} (ht : t ∈ chartDisc p ρ) : upper (θ t) ∈ C x ∧
        F x (upper (θ t)) = tailChange (f x) (chartDiscCoord p ρ t) := by
      have h4 : chartDiscCoord p ρ t ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, chartDiscCoord, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le,
          inv_mul_lt_iff₀ hρ0, mul_one]
        exact ht.2
      rw [hθ, ← disc_chartDiscCoord hρ0.ne' ht.1, ← hHt]
      exact hΘ' x _ h4
    refine mfderiv_eq_turn (θ.mdifferentiable (by simp) q) (hC.isOpen x) (fun y hy =>
      ((hC.isEndCoordinate x).mdifferentiableAt y hy).mdifferentiableWithinAt) (hC.injOn x)
      (h3 hq).1 ?_ rfl hvw
    filter_upwards [(isOpen_chartDisc p ρ).mem_nhds hq] with t ht using (h3 ht).2.symm

end BareCurves
