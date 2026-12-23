/-
The move at the top of a layer.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CollarMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FaceBend

/-!
# The move at the top of a layer

Where a layer meets the end of a cylinder its chart is the collar but for the depth `s / (8 - 2 s)`
and a shear of the foot.  A change of depth supported near the centre of the face and a bend of the
shear make it the collar itself.  Along the line out of the boundary the depth keeps increasing,
so the line stays a graph over it, and the foot moves along the shear without turning back.

## Main results

* `FieldTheoryResults.Orbifold.exists_depthMove`: the change of depth.
* `FieldTheoryResults.Orbifold.exists_topMove`: the move.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval
open Port (IsRegularAt)
open DefectTQFT (collarChart)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A function that vanishes off `[0, r]`, is `8 s / (1 + 2 s) - s` near zero at nonnegative `s`,
is small and has slope above `- 3 / 8` at positive `s`. -/
theorem exists_depthProfile {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 128) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s ≤ 0, φ s = 0) ∧ (∀ s, r ≤ s → φ s = 0) ∧
      (∀ s, |φ s| ≤ 7 * r) ∧ (∀ᶠ s in 𝓝 0, 0 ≤ s → φ s = 8 * s / (1 + 2 * s) - s) ∧
      ∀ s, 0 < s → ContDiffAt ℝ ∞ φ s ∧ ∃ d, -(3 / 8) ≤ d ∧ HasDerivAt φ d s := by
  obtain ⟨ρ, hρ, hρ0, hρr, hρle, -, hρd⟩ := exists_bendProfile hr (ε := 1 / 28) (by norm_num)
  set k : ℝ → ℝ := fun s => (7 - 2 * s) / (1 + 2 * s) with hk
  set φ : ℝ → ℝ := fun s => ρ (max s 0) * k (max s 0) with hφ
  have hzero : ∀ s, r ≤ s → φ s = 0 := fun s hs => by
    have h0 : max s 0 = s := max_eq_left (hr.le.trans hs)
    simp only [hφ, h0, hρr s (hs.trans (le_abs_self s)), zero_mul]
  refine ⟨φ, ?_, fun s hs => ?_, hzero, fun s => ?_, ?_, fun s hs => ?_⟩
  · refine (hρ.comp (continuous_id.max continuous_const)).mul
      (Continuous.div (by fun_prop) (by fun_prop) fun s => ?_)
    linarith [le_max_right s 0]
  · simp [hφ, max_eq_right hs, hρ0.self_of_nhds]
  · rcases le_or_gt r s with h | h
    · simp [hzero s h, hr.le]
    · have h0 := le_max_right s 0
      have h1 : max s 0 ≤ 1 / 128 := (max_le h.le hr.le).trans hr'
      have hk7 : |k (max s 0)| ≤ 7 := by
        rw [hk, abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 7 - 2 * max s 0),
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * max s 0), div_le_iff₀ (by linarith)]
        linarith
      rw [hφ, abs_mul, mul_comm (7 : ℝ)]
      exact mul_le_mul (hρle _) hk7 (abs_nonneg _) hr.le
  · filter_upwards [hρ0] with s hs h0
    have : (1 : ℝ) + 2 * s ≠ 0 := by linarith
    simp only [hφ, hk, max_eq_left h0, hs]
    field_simp
    ring
  · have hev : φ =ᶠ[𝓝 s] fun s => ρ s * k s := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      simp only [hφ, max_eq_left ht.le]
    have hne : (1 : ℝ) + 2 * s ≠ 0 := by linarith
    obtain ⟨hsm, d, hd, hder⟩ := hρd s hs.ne'
    refine ⟨(hsm.mul ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hne)).congr_of_eventuallyEq
        hev, ?_⟩
    rcases lt_or_ge r s with hrs | hrs
    · refine ⟨0, by norm_num, (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_⟩
      exact (eventually_gt_nhds hrs).mono fun t ht => hzero t ht.le
    have hkd : HasDerivAt k (-16 / (1 + 2 * s) ^ 2) s := by
      refine ((((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 7).div
        (((hasDerivAt_id s).const_mul (2 : ℝ)).const_add 1) hne).congr_deriv ?_
      simp only [id_eq, mul_one]
      ring
    refine ⟨_, ?_, (hder.mul hkd).congr_of_eventuallyEq hev⟩
    have hk0 : 0 ≤ k s := div_nonneg (by linarith) (by linarith)
    have hk7 : k s ≤ 7 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have h1 : -(1 / 4) ≤ d * k s := by nlinarith [hd.1]
    have h2 : |ρ s * (-16 / (1 + 2 * s) ^ 2)| ≤ 1 / 8 := by
      have h16 : |(-16 : ℝ) / (1 + 2 * s) ^ 2| ≤ 16 := by
        rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
          abs_of_nonneg (sq_nonneg (1 + 2 * s)), div_le_iff₀ (by positivity)]
        nlinarith
      rw [abs_mul]
      calc |ρ s| * _ ≤ r * 16 := mul_le_mul (hρle s) h16 (abs_nonneg _) hr.le
        _ ≤ 1 / 8 := by linarith
    linarith [(abs_le.1 h2).1]

/-- **A change of depth.**  Supported in the ball of radius `R`, fixed below the plane, keeping
the feet, regular above it; near the origin the depth `s` becomes `8 s / (1 + 2 s)`, and along
the curve `t ↦ (t • p, t / (8 - 2 t))` the new depth increases. -/
theorem exists_depthMove {R : ℝ} (hR : 0 < R) (p : ℝ × ℝ) :
    ∃ e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ z, z ∉ closedBall 0 R → e z = z) ∧
      (∀ z, z.2.2 ≤ 0 → e z = z) ∧ (∀ z, (e z).1 = z.1 ∧ (e z).2.1 = z.2.1) ∧
      (∀ z, 0 < z.2.2 → 0 < (e z).2.2 ∧ IsRegularAt e z) ∧
      (∀ᶠ z in 𝓝 0, 0 ≤ z.2.2 → (e z).2.2 = 8 * z.2.2 / (1 + 2 * z.2.2)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d > 0,
        HasDerivAt (fun t => (e (t * p.1, t * p.2, t / (8 - 2 * t))).2.2) d t := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨L, hL⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport one_ne_zero
  set r : ℝ := min R (min (1 / 128) (1 / (256 * (L * ‖p‖ + 1)))) with hr
  have hr0 : 0 < r := lt_min hR (lt_min (by norm_num) (by positivity))
  have hrR : r ≤ R := min_le_left _ _
  obtain ⟨φ, hφ, hφ0, hφr, hφle, hφev, hφd⟩ :=
    exists_depthProfile hr0 ((min_le_right _ _).trans (min_le_left _ _))
  set G : ℝ × ℝ × ℝ → ℝ := fun z => b (z.1, z.2.1) * φ z.2.2 with hG
  have hGc : Continuous G := (b.continuous.comp (by fun_prop)).mul (hφ.comp (by fun_prop))
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, z.2.1, z.2.2 + G z)
  -- each line over a foot is mapped increasingly
  have hderiv : ∀ (x : ℝ × ℝ) (s : ℝ), 0 < s →
      ∃ d, 5 / 8 ≤ d ∧ HasDerivAt (fun s => s + b x * φ s) d s := fun x s hs => by
    obtain ⟨-, d, hd, hder⟩ := hφd s hs
    exact ⟨_, by nlinarith [b.nonneg (x := x), b.le_one (x := x)],
      (hasDerivAt_id s).add (hder.const_mul (b x))⟩
  have hmono : ∀ x : ℝ × ℝ, StrictMono fun s => s + b x * φ s := fun x => by
    refine StrictMonoOn.Iic_union_Ici (a := 0) (fun s hs t ht hst => ?_) ?_
    · simpa [hφ0 s hs, hφ0 t ht] using hst
    · refine strictMonoOn_of_deriv_pos (convex_Ici _)
        (continuous_id.add (continuous_const.mul hφ)).continuousOn fun s hs => ?_
      rw [interior_Ici] at hs
      obtain ⟨d, hd, hder⟩ := hderiv x s hs
      rw [hder.deriv]
      linarith
  have hGle : ∀ z, |G z| ≤ 7 * r := fun z => by
    rw [hG, abs_mul, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (hφle _)
  have hinj : Injective f := fun z z' h => by
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [hG, h₁, h₂] at h₃
    exact Prod.ext h₁ (Prod.ext h₂ ((hmono _).injective h₃))
  have hsurj : Surjective f := fun y => by
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := y.2.2 - 7 * r) (b := y.2.2 + 7 * r)
      (by linarith) (f := fun s => s + G (y.1, y.2.1, s))
      (continuous_id.add (hGc.comp (by fun_prop))).continuousOn
      (show y.2.2 ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hGle (y.1, y.2.1, y.2.2 - 7 * r))).2],
        by linarith [(abs_le.1 (hGle (y.1, y.2.1, y.2.2 + 7 * r))).1]⟩)
    exact ⟨(y.1, y.2.1, s), Prod.ext rfl (Prod.ext rfl hs)⟩
  have hoff : ∀ z, z ∉ closedBall 0 R → f z = z := fun z hz => by
    have hz' : G z = 0 := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hz
      by_cases hb : ‖((z.1, z.2.1) : ℝ × ℝ)‖ ≤ R
      · rw [Prod.norm_def, max_le_iff] at hb
        have hs : R < |z.2.2| := by
          rw [← Real.norm_eq_abs]
          exact not_le.1 fun h => hz ⟨hb.1, hb.2, h⟩
        rcases le_total z.2.2 0 with h | h
        · simp [hG, hφ0 _ h]
        · simp [hG, hφr _ (hrR.trans (abs_of_nonneg h ▸ hs.le))]
      · simp [hG, b.zero_of_le_dist (x := (z.1, z.2.1))
          (by rw [dist_zero_right]; exact (not_le.1 hb).le)]
    simp [f, hz']
  have hfc : Continuous f :=
    continuous_fst.prodMk ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.1).prodMk
      ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2).add hGc))
  have hclosed : IsClosedMap f := (isProperMap_iff_tendsto_cocompact.2
    ⟨hfc, tendsto_id.congr' <| by
      filter_upwards [(isCompact_closedBall (0 : ℝ × ℝ × ℝ) R).compl_mem_cocompact] with z hz
      exact (hoff z hz).symm⟩).isClosedMap
  let e := (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hfc hclosed
  have he : ∀ z, e z = (z.1, z.2.1, z.2.2 + b (z.1, z.2.1) * φ z.2.2) := fun z => rfl
  refine ⟨e, hoff, fun z hz => by simp [he, hφ0 _ hz], fun z => ⟨rfl, rfl⟩,
    fun z hz => ⟨?_, ?_⟩, ?_, fun t ht => ?_⟩
  · have := hmono (z.1, z.2.1) hz
    rw [he]
    simpa [hφ0 0 le_rfl] using this
  · have hP : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1) : ℝ × ℝ)) z := by fun_prop
    have hS : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => z.2.2) z := by fun_prop
    have hGs : ContDiffAt ℝ ∞ G z :=
      (b.contDiffAt.comp z hP).mul ((hφd _ hz).1.comp z hS)
    refine IsRegularAt.congr_of_eventuallyEq (f := f) ?_ (Eventually.of_forall he)
    refine .of_injective rfl (contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk
      (hS.add hGs))) ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have hd : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
            fderiv ℝ G z))) z :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp z hasFDerivAt_snd).prodMk
        ((hasFDerivAt_snd.comp z hasFDerivAt_snd).add
          ((hGs.differentiableAt (by simp)).hasFDerivAt)))
    rw [hd.fderiv] at hv
    obtain ⟨h₁, h₂, h₃⟩ : v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 + fderiv ℝ G z v = 0 :=
      ⟨congrArg Prod.fst hv, congrArg (fun q => q.2.1) hv, congrArg (fun q => q.2.2) hv⟩
    have hv' : v = v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [h₁, h₂]
    obtain ⟨d, hd', hder⟩ := hderiv (z.1, z.2.1) z.2.2 hz
    have hline : HasDerivAt (fun s : ℝ => G (z + s • ((0, 0, 1) : ℝ × ℝ × ℝ))) (d - 1) 0 := by
      have hh : HasDerivAt (fun s => b (z.1, z.2.1) * φ s) (d - 1) z.2.2 :=
        (hder.sub (hasDerivAt_id z.2.2)).congr_of_eventuallyEq (.of_forall fun s => by simp)
      simpa [hG] using HasDerivAt.comp_const_add z.2.2 0 (by simpa using hh)
    have hlin : fderiv ℝ G z ((0, 0, 1) : ℝ × ℝ × ℝ) = d - 1 := by
      have h := (hGs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, 1) : ℝ × ℝ × ℝ)).const_add z) (by simp)
      simpa using h.unique hline
    rw [hv', map_smul, hlin, smul_eq_mul] at h₃
    have : v.2.2 * d = 0 := by
      simp only [Prod.smul_snd, smul_eq_mul, mul_one] at h₃
      linarith
    rw [hv', (mul_eq_zero.1 this).resolve_right (by linarith), zero_smul]
  · have hb : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, b (z.1, z.2.1) = 1 :=
      ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1) : ℝ × ℝ)).tendsto' 0 0
        rfl).eventually b.eventuallyEq_one
    filter_upwards [hb, ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2).tendsto' 0 0
      rfl).eventually hφev] with z h₁ h₂ h₀
    rw [he, h₁, one_mul, h₂ h₀]
    ring
  · set dep : ℝ → ℝ := fun t => t / (8 - 2 * t) with hdep
    have hdep0 : 0 < dep t := div_pos ht.1 (by linarith [ht.2])
    have hdepd : HasDerivAt dep (8 / (8 - 2 * t) ^ 2) t := by
      refine ((hasDerivAt_id t).div (((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 8)
        (by simp only [id_eq]; linarith [ht.2])).congr_deriv ?_
      simp only [id_eq]
      ring
    obtain ⟨-, d, hd, hder⟩ := hφd _ hdep0
    have hbd : HasDerivAt (fun t : ℝ => b (t * p.1, t * p.2))
        (fderiv ℝ b (t * p.1, t * p.2) p) t := by
      refine ((b.contDiff.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0) _).hasFDerivAt
        ).comp_hasDerivAt t ?_
      simpa using ((hasDerivAt_id t).mul_const p.1).prodMk ((hasDerivAt_id t).mul_const p.2)
    refine ⟨_, ?_, (hdepd.add (hbd.mul (hder.comp t hdepd))).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [he, hdep])⟩
    set B := b (t * p.1, t * p.2)
    have hdep1 : 1 / 8 ≤ 8 / (8 - 2 * t) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by nlinarith [ht.2])]
      nlinarith [ht.1, ht.2]
    have h1 : -(3 / 8) ≤ B * d := by
      nlinarith [b.nonneg (x := (t * p.1, t * p.2)), b.le_one (x := (t * p.1, t * p.2))]
    have h2 : |fderiv ℝ b (t * p.1, t * p.2) p * φ (dep t)| ≤ 7 / 256 := by
      have hn := (ContinuousLinearMap.le_opNorm (fderiv ℝ b (t * p.1, t * p.2)) p).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg p))
      rw [Real.norm_eq_abs] at hn
      rw [abs_mul]
      calc _ ≤ (L * ‖p‖) * (7 * (1 / (256 * (L * ‖p‖ + 1)))) :=
            mul_le_mul hn ((hφle _).trans (mul_le_mul_of_nonneg_left
              ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)))
              (abs_nonneg _) (by positivity)
        _ ≤ 7 / 256 := by
          rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg p)]
    have h3 : 5 / 64 ≤ (1 + B * d) * (8 / (8 - 2 * t) ^ 2) :=
      (by norm_num : (5 : ℝ) / 64 ≤ 5 / 8 * (1 / 8)).trans
        (mul_le_mul (by linarith) hdep1 (by norm_num) (by linarith))
    simp only [comp_apply]
    linarith [(abs_le.1 h2).1]

variable {F X : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
  {c : EuclideanHalfSpace 1 × F → X} {g : ℝ × ℝ → F}

/-- **The move at the top.**  Where `f` is the collar at depth `s / (8 - 2 s)` over the foot
`(u + a s, v + b s)`, every neighbourhood of the centre holds a homeomorphism, homotopic to the
identity by maps fixed off it and on the boundary and regular off the boundary, that makes `f`
the collar near the centre.  Up to a depth that does not depend on the neighbourhood the line out
of the boundary keeps a positive speed in depth, and its foot moves by a multiple in
`[0, 1 + ε]` of `(a, b)`. -/
theorem exists_topMove (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {B : Set X}
    (hB : ∀ q, c q ∈ B ↔ q.1.1 0 = 0) (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0)
    (a b : ℝ) {f : ℝ × ℝ × ℝ → X}
    (hf : ∀ᶠ w in 𝓝 0, 0 ≤ w.2.2 → f w =
      collarChart c g (w.1 + a * w.2.2, w.2.1 + b * w.2.2, w.2.2 / (8 - 2 * w.2.2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ U ∈ 𝓝 (f 0), ∃ (Θ : X ≃ₜ X) (C : Set X)
      (G : (ContinuousMap.id X).Homotopy (Θ : C(X, X))) (γ : ℝ → ℝ × ℝ × ℝ),
      IsCompact C ∧ C ⊆ U ∧ (∀ t y, (y ∉ C ∨ y ∈ B) → G (t, y) = y) ∧
      (∀ y, (y ∉ C ∨ y ∉ B) → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
      (∀ᶠ w in 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0, Θ (f w) = collarChart c g w) ∧
      ContinuousOn γ (Ico 0 r) ∧ γ 0 = 0 ∧
      (∀ t ∈ Ico 0 r, Θ (f (0, 0, t)) = collarChart c g (γ t)) ∧
      ∀ t ∈ Ioo 0 r, ∃ q ∈ Icc 0 (1 + ε), ∃ d > 0, HasDerivAt γ (q * a, q * b, d) t := by
  obtain ⟨W, hW, hmove⟩ := exists_collarMove hc hd hB hg
  set P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w =>
    (w.1 + a * w.2.2, w.2.1 + b * w.2.2, w.2.2 / (8 - 2 * w.2.2)) with hP
  have hP0 : Tendsto P (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt P 0 := ContinuousAt.prodMk (by fun_prop)
      (ContinuousAt.prodMk (by fun_prop)
        ((Continuous.continuousAt (by fun_prop)).div₀ (by fun_prop) (by simp)))
    have h' := h.tendsto
    rwa [show P 0 = 0 by simp [hP]] at h'
  have hline : Tendsto (fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)).tendsto' 0 0 rfl
  have hgood : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), (0 ≤ w.2.2 → f w = collarChart c g (P w)) ∧ P w ∈ W :=
    hf.and (hP0.eventually hW)
  obtain ⟨δ, hδ, hδgood⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hgood)
  refine ⟨min δ 1, lt_min hδ one_pos, fun U hU => ?_⟩
  have hf0 : f 0 = collarChart c g 0 :=
    (hgood.self_of_nhds.1 le_rfl).trans (congrArg _ (by simp [hP]))
  rw [hf0] at hU
  obtain ⟨R, hR, hC, hCU, hmove⟩ := hmove U hU
  obtain ⟨e₁, he₁, he₁low, he₁foot, he₁reg, he₁ev, he₁vel⟩ := exists_depthMove hR (a, b)
  -- up to the depth `τ` the first move makes the piece linear
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (w.1 + a * w.2.2, w.2.1 + b * w.2.2, w.2.2) with hQ
  have hQ1 : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ w.2.2 → e₁ (P w) = Q w := by
    filter_upwards [hP0.eventually he₁ev, ((by fun_prop : Continuous fun w : ℝ × ℝ × ℝ =>
      w.2.2).tendsto' 0 0 rfl).eventually (eventually_lt_nhds (show (0 : ℝ) < 4 by norm_num))]
      with w hw hw4 h0
    refine Prod.ext (he₁foot _).1 (Prod.ext (he₁foot _).2 ?_)
    have hq : 0 ≤ w.2.2 / (8 - 2 * w.2.2) := div_nonneg h0 (by linarith)
    rw [hw hq]
    simp only [hP, hQ]
    have : (8 - 2 * w.2.2 : ℝ) ≠ 0 := by linarith
    rw [div_eq_iff (by linarith)]
    linear_combination div_mul_cancel₀ w.2.2 this
  obtain ⟨τ', hτ', hτgood⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hQ1)
  set τ := min τ' 1 with hτdef
  have hτ : 0 < τ := lt_min hτ' one_pos
  set ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    -(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hl
  have hℓ : ∀ z, ℓ z = -z.2.2 := fun z => rfl
  set S := closedBall (0 : ℝ × ℝ × ℝ) (min R (τ / 2)) with hS
  obtain ⟨e₂, K, -, hKsub, he₂, he₂ev, he₂vel⟩ := exists_kinkBend ℓ
    (n := -((a, b, 1) : ℝ × ℝ × ℝ)) (V := ((a, b, 0) : ℝ × ℝ × ℝ)) (by simp [hℓ])
    (by simp [hℓ]) (closedBall_mem_nhds 0 (lt_min hR (half_pos hτ))) hε
  have he₂S : ∀ z, z ∉ S → e₂ z = z := fun z hz => he₂.eq_self z fun h => hz (hKsub h)
  have he₂low : ∀ z, z.2.2 ≤ 0 → e₂ z = z := fun z hz =>
    he₂.eq_self_of_nonneg z (by rw [hℓ]; linarith)
  set e := e₁.trans e₂ with he
  have hout : ∀ z, z ∉ closedBall 0 R → e z = z := fun z hz => by
    rw [he, Homeomorph.trans_apply, he₁ z hz,
      he₂S z fun h => hz (closedBall_subset_closedBall (min_le_left _ _) h)]
  have hlow : ∀ z, z.2.2 ≤ 0 → e z = z := fun z hz => by
    rw [he, Homeomorph.trans_apply, he₁low z hz, he₂low z hz]
  obtain ⟨Θ, G, hfix, hΘ, hΘout, hΘin⟩ := hmove e hout hlow
  -- the line out of the boundary
  set h : ℝ → ℝ := fun t => (e₁ (t * a, t * b, t / (8 - 2 * t))).2.2 with hh
  have hsmall : ∀ t, 0 ≤ t → t < τ → e₁ (P (0, 0, t)) = (t * a, t * b, t) := fun t h0 ht => by
    rw [hτgood (show dist t 0 < τ' by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact ht.trans_le (min_le_left _ _)) h0]
    simp [hQ, mul_comm]
  have hhigh : ∀ t ∈ Ioo (3 / 4 * τ) 1, τ / 2 < h t := fun t ht => by
    have hmid : h (3 / 4 * τ) = 3 / 4 * τ := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
        (hsmall (3 / 4 * τ) (by positivity) (by linarith))
      simpa [hP, hh, mul_comm] using this
    have hmono : StrictMonoOn h (Icc (3 / 4 * τ) t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
      · obtain ⟨d, -, hd⟩ := he₁vel s ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
        exact hd.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨d, hd0, hd⟩ := he₁vel s ⟨by linarith [hs.1], hs.2.trans ht.2⟩
        exact (show deriv h s = d from hd.deriv).symm ▸ hd0
    have := hmono (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1
    linarith
  have hP_line : ∀ t : ℝ, P (0, 0, t) = (t * a, t * b, t / (8 - 2 * t)) := fun t => by
    simp [hP, mul_comm]
  refine ⟨Θ, _, G, fun t => e (t * a, t * b, t / (8 - 2 * t)), hC, hCU, hfix, fun y hy => ?_,
    ?_, ?_, by simp [hlow], fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hyC : y ∈ collarChart c g '' (closedBall 0 R ∩ {p | 0 ≤ p.2.2})
    · obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := hyC
      have hwall := hy.resolve_left fun h => h ⟨z, ⟨hz, hz0⟩, rfl⟩
      have hpos : 0 < z.2.2 := (show (0 : ℝ) ≤ z.2.2 from hz0).lt_of_ne fun h =>
        hwall ((hB _).2 ((Manifold.halfLineCoord_mk_of_nonneg hz0).trans h.symm))
      refine hΘin z hz hpos (isLocalDiffeomorphAt_of_isRegularAt ?_)
      filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => w.2.2)).mem_nhds hpos] with v hv
      obtain ⟨hv1, hvreg⟩ := he₁reg v hv
      exact (he₂.regular _ (show ℓ (e₁ v) < 0 by rw [hℓ]; linarith)).comp hvreg
    · exact hΘout y hyC
  · rw [eventually_nhdsWithin_iff]
    have hQ0 : Tendsto Q (𝓝 0) (𝓝 0) := by
      exact (by fun_prop : Continuous Q).tendsto' 0 0 (by simp [hQ])
    filter_upwards [hgood, hQ1, hQ0.eventually he₂ev,
      ((by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => w.2.2).tendsto' 0 0 rfl).eventually
        (eventually_lt_nhds (show (0 : ℝ) < 4 by norm_num))] with w ⟨hw, hwW⟩ hw1 hw2 hw4 h0
    have h0' : 0 ≤ w.2.2 := h0
    rw [hw h0', hΘ _ hwW (div_nonneg h0' (by linarith)), he, Homeomorph.trans_apply, hw1 h0',
      hw2 (by simp [hℓ, hQ, h0'])]
    refine congrArg (collarChart c g) ?_
    simp [hQ, hℓ]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
  · intro t ht
    refine ContinuousAt.continuousWithinAt (e.continuous.continuousAt.comp ?_)
    exact ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk (by fun_prop)
      (continuousAt_id.div₀ (by fun_prop) (by linarith [ht.2.trans_le (min_le_right δ 1)])))
  · obtain ⟨hw, hwW⟩ := hδgood (show dist t 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_left _ _))
    rw [hw ht.1, hΘ _ hwW (div_nonneg ht.1 (by linarith [ht.2.trans_le (min_le_right δ 1)])),
      hP_line]
  · have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
    obtain ⟨D, hD0, hD⟩ := he₁vel t ⟨ht.1, ht1⟩
    rcases lt_or_ge t τ with htτ | htτ
    · obtain ⟨d, hd', hder⟩ := he₂vel (-t) (neg_neg_of_pos ht.1)
      refine ⟨1 - d, ⟨by linarith [hd'.2], by linarith [hd'.1]⟩, 1, one_pos, ?_⟩
      refine ((hder.scomp t (hasDerivAt_id t).neg).congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp
        constructor <;> ring
      · filter_upwards [eventually_lt_nhds htτ, eventually_gt_nhds ht.1] with s hs hs0
        have := hsmall s hs0.le hs
        rw [hP_line] at this
        rw [he, Homeomorph.trans_apply, this]
        simp
    · refine ⟨1, ⟨zero_le_one, by linarith⟩, D, hD0, ?_⟩
      refine ((((hasDerivAt_id t).mul_const a).prodMk (((hasDerivAt_id t).mul_const b).prodMk
        hD))).congr_deriv (by simp) |>.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds ht1,
        eventually_gt_nhds (show 3 / 4 * τ < t by linarith)] with s hs1 hs
      rw [he, Homeomorph.trans_apply, he₂S]
      · exact Prod.ext (he₁foot _).1 (Prod.ext (he₁foot _).2 rfl)
      · intro hmem
        rw [hS, mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff,
          max_le_iff] at hmem
        have h3 := hmem.2.2
        rw [Real.norm_eq_abs] at h3
        linarith [(abs_le.1 h3).2, hhigh s ⟨hs, hs1⟩, min_le_right R (τ / 2)]

end FieldTheoryResults.Orbifold

end
