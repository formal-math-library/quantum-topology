/-
Lemmas only: the closed ring and the closed disc as surfaces with boundary.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions
import Canon.Lemmas.BareCurves.Node.Euler
import Canon.Lemmas.BareCurves.PatchImage
import Canon.Lemmas.Manifold.AlmostComplexShear

/-!
# Rings

The closed rings and discs about the origin are compact surfaces with boundary.

## Main result

* `BareCurves.exists_ringSurface`: the rings and the discs.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The complex structure of the plane. -/
private def planeStructure : EndoField ℂ ℂ := fun _ =>
  (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private theorem isAlmostComplexStructure_planeStructure :
    IsAlmostComplexStructure planeStructure where
  comp_self _ := ContinuousLinearMap.ext fun v : ℂ => by
    show Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 contDiffAt_const

variable {Z : Set ℂ} {B : Set Z} {g : ℂ → ℂ} {a : ℂ} {ε : ℝ}

private theorem fderiv_apply_eq_mul (hg : Differentiable ℂ g) (ζ v : ℂ) :
    fderiv ℝ g ζ v = deriv g ζ * v := by
  rw [(hg ζ).hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
  simp [mul_comm]

/-- A holomorphic coordinate of the plane gives a patch of a part of the plane. -/
private theorem exists_isPatch (hε : 0 < ε) (ha : 0 ≤ a.im) (hg : Differentiable ℂ g)
    (hg' : ∀ ζ, deriv g ζ ≠ 0) (hi : InjOn g (ball a ε))
    (hZ : ∀ ζ ∈ ball a ε, g ζ ∈ Z ↔ 0 ≤ ζ.im)
    (hB : ∀ ζ ∈ ball a ε, ∀ h : g ζ ∈ Z, ⟨g ζ, h⟩ ∈ B ↔ ζ.im = 0) :
    ∃ κ : ℂ → Z, IsPatch planeStructure Subtype.val B a ε κ ∧
      ∀ ζ ∈ halfBall a ε, (κ ζ : ℂ) = g ζ := by
  have hb {ζ : ℂ} (h : ζ ∈ halfBall a ε) : ζ ∈ ball a ε := mem_ball_iff_norm.2 h.2
  have haZ : g a ∈ Z := (hZ a (mem_ball_self hε)).2 ha
  classical
  let κ (ζ : ℂ) : Z := if h : g ζ ∈ Z then ⟨g ζ, h⟩ else ⟨g a, haZ⟩
  have hκ {ζ : ℂ} (h : ζ ∈ halfBall a ε) : κ ζ = ⟨g ζ, (hZ ζ (hb h)).2 h.1⟩ :=
    dif_pos ((hZ ζ (hb h)).2 h.1)
  have hκ' {ζ : ℂ} (h : ζ ∈ halfBall a ε) : (κ ζ : ℂ) = g ζ := congrArg Subtype.val (hκ h)
  have ho : IsOpenMap g := isOpenMap_iff_nhds_le.2 fun ζ =>
    ((hg.contDiff (n := 1)).contDiffAt.hasStrictDerivAt (by simp)).map_nhds_eq (hg' ζ) |>.ge
  have hgd {ζ : ℂ} (h : ζ ∈ halfBall a ε) (h0 : 0 < ζ.im) (v : ℂ) :
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun ζ => (κ ζ : ℂ)) ζ v) = deriv g ζ * v := by
    have h1 : (fun ζ => (κ ζ : ℂ)) =ᶠ[𝓝 ζ] g :=
      eventually_of_mem (halfBall_mem_nhds h h0) fun ζ hζ => hκ' hζ
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv]
    exact fderiv_apply_eq_mul hg ζ v
  refine ⟨κ, ⟨hε, ha, .of_continuous_injective_isOpenMap ?_ ?_ ?_, fun ζ hζ => ?_, ?_,
    fun ζ hζ h0 (v w : ℂ) h => ?_, fun ζ hζ h0 => ?_⟩, fun ζ hζ => hκ' hζ⟩
  · exact continuous_induced_rng.2 ((hg.continuous.comp continuous_subtype_val).congr fun ζ =>
      (hκ' ζ.2).symm)
  · exact fun ζ ζ' h => Subtype.ext (hi (hb ζ.2) (hb ζ'.2)
      ((hκ' ζ.2).symm.trans ((congrArg Subtype.val h).trans (hκ' ζ'.2))))
  · rintro _ ⟨O, hO, rfl⟩
    refine ⟨g '' (O ∩ ball a ε), ho _ (hO.inter isOpen_ball), Set.ext fun z => ?_⟩
    constructor
    · rintro ⟨ζ, hζ, h⟩
      have h1 : ζ ∈ halfBall a ε :=
        ⟨(hZ ζ hζ.2).1 (h ▸ z.2), mem_ball_iff_norm.1 hζ.2⟩
      exact ⟨⟨ζ, h1⟩, hζ.1, Subtype.ext ((hκ' h1).trans h)⟩
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨ζ, ⟨hζ, hb ζ.2⟩, (hκ' ζ.2).symm⟩
  · rw [hκ hζ]
    exact hB ζ (hb hζ) _
  · exact ((hg.contDiff.restrict_scalars ℝ).contMDiff.contMDiffOn).congr fun ζ hζ => hκ' hζ
  · have h1 : deriv g ζ * (v : ℂ) = deriv g ζ * (w : ℂ) :=
      (hgd hζ h0 v).symm.trans (h.trans (hgd hζ h0 w))
    exact mul_left_cancel₀ (M₀ := ℂ) (hg' ζ) h1
  · refine (hgd hζ h0 Complex.I).trans ?_
    show _ = Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun ζ => (κ ζ : ℂ)) ζ (1 : ℂ))
    rw [hgd hζ h0, mul_one, mul_comm]

/-- The closed ring. -/
private abbrev closedRing (r R : ℝ) : Set ℂ := {w | ‖w‖ ∈ Icc r R}

/-- Its boundary. -/
private abbrev rim (r R : ℝ) : Set (closedRing r R) := {w | ‖(w : ℂ)‖ = R ∨ 0 < r ∧ ‖(w : ℂ)‖ = r}

/-- The points of the ring have patches. -/
private theorem exists_isPatch_ring {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (z : closedRing r R) :
    ∃ a ε κ, (IsPatch planeStructure Subtype.val (rim r R) a ε κ ∧ κ a = z) ∧
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ deriv g a ≠ 0 ∧ ∀ ζ ∈ halfBall a ε, (κ ζ : ℂ) = g ζ := by
  -- the coordinates near the circle of radius `ρ`, inside for `σ = 1` and outside for `σ = -1`
  have key (σ ρ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) {W : Set ℂ} (hW : IsOpen W)
      (hzW : (z : ℂ) ∈ W) (hz0 : (z : ℂ) ≠ 0) (hWZ : ∀ w ∈ W, w ∈ closedRing r R ↔ σ * ‖w‖ ≤ σ * ρ)
      (hWB : ∀ w ∈ W, ‖w‖ = R ∨ 0 < r ∧ ‖w‖ = r ↔ ‖w‖ = ρ) :
      ∃ a ε κ, (IsPatch planeStructure Subtype.val (rim r R) a ε κ ∧ κ a = z) ∧
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ deriv g a ≠ 0 ∧ ∀ ζ ∈ halfBall a ε, (κ ζ : ℂ) = g ζ := by
    have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
    have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    let g (ζ : ℂ) : ℂ := ρ * Complex.exp (σ * Complex.I * ζ)
    have hgd (ζ : ℂ) : HasDerivAt g (ρ * (Complex.exp (σ * Complex.I * ζ) * (σ * Complex.I))) ζ :=
      (((hasDerivAt_id ζ).const_mul (σ * Complex.I)).cexp.congr_deriv (by simp)).const_mul _
    have hgn (ζ : ℂ) : ‖g ζ‖ = ρ * Real.exp (-σ * ζ.im) := by
      simp [g, Complex.norm_exp, abs_of_pos hρ]
    have hg' (ζ : ℂ) : deriv g ζ ≠ 0 := by
      rw [(hgd ζ).deriv]
      refine mul_ne_zero hρ0 (mul_ne_zero (Complex.exp_ne_zero _) (left_ne_zero_of_mul_eq_one
        (b := -(σ * Complex.I)) ?_))
      linear_combination hσ2 - σ * σ * Complex.I_mul_I
    let a : ℂ := -(σ * Complex.I) * Complex.log (z / ρ)
    have hga : g a = z := by
      have h1 : σ * Complex.I * a = Complex.log (z / ρ) := by
        simp only [a]
        linear_combination (Complex.log (z / ρ)) * (hσ2 - σ * σ * Complex.I_mul_I)
      simp only [g, h1]
      rw [Complex.exp_log (div_ne_zero hz0 hρ0), mul_div_cancel₀ _ hρ0]
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1
      (hW.preimage (continuous_iff_continuousAt.2 fun ζ => (hgd ζ).continuousAt)) a
      (show g a ∈ W from hga ▸ hzW)
    have hZ {ζ : ℂ} (h : g ζ ∈ W) : g ζ ∈ closedRing r R ↔ 0 ≤ ζ.im := by
      rw [hWZ _ h, hgn]
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul, mul_le_iff_le_one_right hρ, Real.exp_le_one_iff]
        constructor <;> intro h <;> linarith
      · rw [neg_one_mul, neg_one_mul, neg_le_neg_iff, le_mul_iff_one_le_right hρ,
          Real.one_le_exp_iff]
        constructor <;> intro h <;> linarith
    have hB {ζ : ℂ} (h : g ζ ∈ W) (h' : g ζ ∈ closedRing r R) : ⟨g ζ, h'⟩ ∈ rim r R ↔ ζ.im = 0 := by
      refine (hWB _ h).trans ?_
      rw [hgn, mul_eq_left₀ hρ.ne', Real.exp_eq_one_iff]
      rcases hσ with rfl | rfl <;> simp
    have ha : 0 ≤ a.im := (hZ (hga ▸ hzW)).1 (hga ▸ z.2)
    have hε : 0 < min δ Real.pi := lt_min hδ Real.pi_pos
    have hm {ζ : ℂ} (h : ζ ∈ ball a (min δ Real.pi)) : g ζ ∈ W :=
      hδW (ball_subset_ball (min_le_left _ _) h)
    have hi : InjOn g (ball a (min δ Real.pi)) := fun ζ hζ ζ' hζ' h => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hρ0 h)
      have h1 : dist ζ ζ' < 2 * Real.pi :=
        (dist_triangle_right ζ ζ' a).trans_lt (by
          have h2 := (mem_ball.1 hζ).trans_le (min_le_right _ _)
          have h3 := (mem_ball.1 hζ').trans_le (min_le_right _ _)
          linarith)
      have h2 : ζ - ζ' = σ * n * (2 * Real.pi) := by
        have h3 : Complex.I ≠ 0 := Complex.I_ne_zero
        refine mul_left_cancel₀ h3 ?_
        linear_combination (σ : ℂ) * hn - Complex.I * (ζ - ζ') * hσ2
      rw [dist_eq_norm, h2] at h1
      have h3 : n = 0 := by
        have h4 : |(n : ℝ)| < 1 := by
          have h5 : 0 < 2 * Real.pi := by positivity
          rcases hσ with rfl | rfl <;>
          · simp [abs_of_pos Real.pi_pos] at h1
            exact (mul_lt_iff_lt_one_left h5).1 h1
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [h3] at h2
      exact sub_eq_zero.1 (by simpa using h2)
    obtain ⟨κ, h1, h2⟩ := exists_isPatch (Z := closedRing r R) (B := rim r R) hε ha
      (fun ζ => (hgd ζ).differentiableAt) hg' hi (fun ζ hζ => hZ (hm hζ)) fun ζ hζ => hB (hm hζ)
    have h3 : a ∈ halfBall a (min δ Real.pi) := ⟨ha, by simpa using hε⟩
    exact ⟨a, _, κ, ⟨h1, Subtype.ext ((h2 a h3).trans hga)⟩, g,
      fun ζ => (hgd ζ).differentiableAt, hg' a, h2⟩
  rcases z.2.1.lt_or_eq with h | h
  · refine key 1 R (.inl rfl) (hr.trans_lt hrR) (W := {w | r < ‖w‖})
      (isOpen_lt continuous_const continuous_norm) h (norm_pos_iff.1 (hr.trans_lt h))
      (fun w hw => ?_) fun w hw => ?_
    · rw [one_mul, one_mul]
      exact ⟨fun h => h.2, fun h => ⟨le_of_lt hw, h⟩⟩
    · exact or_iff_left fun h => (ne_of_gt hw) h.2
  rcases hr.lt_or_eq with h0 | rfl
  · refine key (-1) r (.inr rfl) h0 (W := {w | ‖w‖ < R})
      (isOpen_lt continuous_norm continuous_const) (h.symm.trans_lt hrR)
      (norm_pos_iff.1 (h0.trans_eq h)) (fun w hw => ?_) fun w hw => ?_
    · rw [neg_one_mul, neg_one_mul, neg_le_neg_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hw⟩⟩
    · exact (or_iff_right (ne_of_lt hw)).trans (and_iff_right h0)
  have him {ζ : ℂ} (hζ : ζ ∈ ball (R * Complex.I) R) : ‖ζ - R * Complex.I‖ < R ∧ 0 < ζ.im := by
    have h1 := mem_ball_iff_norm.1 hζ
    have h2 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h1)).1
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    exact ⟨h1, by linarith⟩
  obtain ⟨κ, h1, h2⟩ := exists_isPatch (Z := closedRing 0 R) (B := rim 0 R) (a := R * Complex.I)
    (g := fun ζ => ζ - R * Complex.I) hrR (by simpa using hrR.le) (by fun_prop) (fun ζ => by simp)
    sub_left_injective.injOn
    (fun ζ hζ => iff_of_true ⟨norm_nonneg _, (him hζ).1.le⟩ (him hζ).2.le)
    fun ζ hζ h' => iff_of_false (fun h => h.elim (him hζ).1.ne fun h => h.1.false) (him hζ).2.ne'
  have h3 : (R : ℂ) * Complex.I ∈ halfBall (R * Complex.I) R :=
    ⟨by simpa using hrR.le, by simpa using hrR⟩
  refine ⟨_, _, κ, ⟨h1, Subtype.ext ((h2 _ h3).trans ?_)⟩, _, by fun_prop, by simp, h2⟩
  rw [norm_eq_zero.1 h.symm, sub_self]

/-- **The closed ring, for `r = 0` the closed disc, is a compact surface with boundary.** -/
theorem exists_ringSurface {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : BorderedRiemannSurface S) (f : S → ℂ), CompactSpace S ∧ IsHolomorphicFunction f ∧
        Function.Injective f ∧ range f = {w | ‖w‖ ∈ Icc r R} ∧
        (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)) ∧
        (∀ p, p ∈ (𝓡∂ 2).boundary S ↔ ‖f p‖ = R ∨ 0 < r ∧ ‖f p‖ = r) ∧
        eulerCharacteristic S = if r = 0 then 1 else 0 := by
  have hc : IsCompact (closedRing r R) :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      fun w hw => mem_closedBall_zero_iff.2 hw.2
  have := isCompact_iff_compactSpace.1 hc
  choose a ε κ h1 g hg hg' hκ using exists_isPatch_ring hr hrR
  obtain ⟨v, e, hv, hJ, hb, he⟩ := exists_bareMap_of_isPatch isAlmostComplexStructure_planeStructure
    (mapsTo_univ _ _) fun z => ⟨a z, ε z, κ z, h1 z⟩
  have hv' (z) : v.toFun (e z) = z := congrFun hv z
  refine ⟨v.carrier, inferInstance, inferInstance, inferInstance, v.toFun, inferInstance,
    ⟨hJ.1, hJ.2⟩, fun p q h => ?_, ?_, fun p => ?_, fun p => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨q, rfl⟩ := e.surjective q
    rw [hv', hv'] at h
    exact congrArg e (Subtype.ext h)
  · rw [← e.surjective.range_comp, hv, Subtype.range_coe]
  · obtain ⟨z, rfl⟩ := e.surjective p
    have ha : a z ∈ halfBall (a z) (ε z) := ⟨(h1 z).1.im_nonneg, by simpa using (h1 z).1.pos⟩
    have h2 := (he _ _ _ (h1 z).1).1 (a z) ha
    have h3 : e (κ z (a z)) = e z := congrArg e (h1 z).2
    have h4 := (hJ.1.mdifferentiable (by simp) (e z)).hasMFDerivAt
    rw [← h3] at h4 ⊢
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) v.toFun (e (κ z (a z)))
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun ζ => e (κ z ζ)) (halfBall (a z) (ε z)) (a z)
    have h5 : HasFDerivWithinAt (fun ζ => v.toFun (e (κ z ζ))) (A.comp D) (halfBall (a z) (ε z))
        (a z) := (h4.comp_hasMFDerivWithinAt (a z)
      (h2.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).hasFDerivWithinAt
    have h6 : HasFDerivWithinAt (fun ζ => v.toFun (e (κ z ζ))) (fderiv ℝ (g z) (a z))
        (halfBall (a z) (ε z)) (a z) :=
      ((hg z (a z)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt.congr
        (fun ζ hζ => (hv' _).trans (hκ z ζ hζ)) ((hv' _).trans (hκ z _ ha))
    have h7 := (uniqueDiffOn_halfBall (a z) (ε z) (a z) ha).eq h5 h6
    have h8 : Function.Surjective A := fun w => ⟨D (w / deriv (g z) (a z)), by
      refine (DFunLike.congr_fun h7 _).trans ?_
      rw [fderiv_apply_eq_mul (hg z), mul_div_cancel₀ _ (hg' z)]⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)) (by simp)).2 h8
  · obtain ⟨z, rfl⟩ := e.surjective p
    rw [hb, hv']
    rfl
  · rw [← eulerCharacteristic_eq_of_homeomorph e]
    split_ifs with h0
    · have h2 : closedRing r R = closedBall 0 R := by
        ext w
        simp [h0]
      rw [h2]
      have := (convex_closedBall (0 : ℂ) R).contractibleSpace ⟨0, by simpa [h0] using hrR.le⟩
      exact BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _
    · exact (eulerCharacteristic_ring (convex_Icc r R) (nonempty_Icc.2 hrR.le)
        fun x hx => (hr.lt_of_ne' h0).trans_le hx.1).2

end BareCurves
