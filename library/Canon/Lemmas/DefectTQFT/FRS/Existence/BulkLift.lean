/-
Ribbons standing over the coordinates at a bulk insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Redraw
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Columns over coordinates

Over coordinates of a surface a curve of `X × ℝ` comes from the height `±√h` over the origin
straight down to a slot in the slice, with a framing which starts in a given horizontal direction
and turns up.

## Main results

* `DefectTQFT.FRS.exists_column`: these curves and framings.
-/

open Set Filter Real
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

namespace BulkPiece

/-- The progress of a column in the coordinates: none until `1 / 3`. -/
def progress (s : ℝ) : ℝ := s * smoothTransition (3 * s - 1)

/-- The fall of the height of a column, to the fraction `e` before it moves. -/
def fall (e s : ℝ) : ℝ := (1 - s) ^ 2 * (1 - (1 - e) * smoothTransition (3 * s))

theorem contDiff_progress : ContDiff ℝ ∞ progress :=
  contDiff_id.mul (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const))

theorem contDiff_fall (e : ℝ) : ContDiff ℝ ∞ (fall e) :=
  ((contDiff_const.sub contDiff_id).pow 2).mul (contDiff_const.sub
    (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))))

theorem progress_of_le {s : ℝ} (h : s ≤ 1 / 3) : progress s = 0 := by
  simp [progress, smoothTransition.zero_of_nonpos (show 3 * s - 1 ≤ 0 by linarith)]

theorem progress_of_ge {s : ℝ} (h : 2 / 3 ≤ s) : progress s = s := by
  simp [progress, smoothTransition.one_of_one_le (show 1 ≤ 3 * s - 1 by linarith)]

theorem progress_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : progress s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hs.1 (smoothTransition.nonneg _),
    mul_le_one₀ hs.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem monotoneOn_progress : MonotoneOn progress (Icc 0 1) := fun _ ha _ hb hab =>
  mul_le_mul hab (smoothTransition.monotone (by linarith)) (smoothTransition.nonneg _) hb.1

theorem hasDerivAt_progress (s : ℝ) : HasDerivAt progress (deriv progress s) s :=
  ((contDiff_progress.differentiable (by simp)) s).hasDerivAt

theorem deriv_progress_pos {s : ℝ} (hs : 1 / 3 < s) : 0 < deriv progress s := by
  have hχ : HasDerivAt (fun u => smoothTransition (3 * u - 1))
      (deriv smoothTransition (3 * s - 1) * 3) s := by
    have h := (((hasDerivAt_id s).const_mul 3).sub_const 1)
    rw [mul_one] at h
    exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp s h
  have h : HasDerivAt progress (1 * smoothTransition (3 * s - 1) +
      s * (deriv smoothTransition (3 * s - 1) * 3)) s := (hasDerivAt_id s).mul hχ
  rw [h.deriv, one_mul]
  have h1 := smoothTransition.pos_of_pos (show 0 < 3 * s - 1 by linarith)
  have h2 : 0 ≤ deriv smoothTransition (3 * s - 1) := smoothTransition.monotone.deriv_nonneg
  have : 0 ≤ s * (deriv smoothTransition (3 * s - 1) * 3) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem deriv_progress_of_ge {s : ℝ} (hs : 2 / 3 < s) : deriv progress s = 1 :=
  ((hasDerivAt_id s).congr_of_eventuallyEq <| (eventually_gt_nhds hs).mono fun _ h =>
    progress_of_ge h.le).deriv

variable {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
include he he1

theorem fall_factor_pos (s : ℝ) : 0 < 1 - (1 - e) * smoothTransition (3 * s) := by
  nlinarith [smoothTransition.nonneg (3 * s), smoothTransition.le_one (3 * s)]

theorem strictAntiOn_fall : StrictAntiOn (fall e) (Icc 0 1) := fun a ha b hb hab => by
  refine mul_lt_mul (pow_lt_pow_left₀ (by linarith) (by linarith [hb.2]) two_ne_zero) ?_
    (fall_factor_pos he he1 b) (sq_nonneg _)
  have := smoothTransition.monotone (show 3 * a ≤ 3 * b by linarith)
  nlinarith

theorem fall_pos {s : ℝ} (hs : s ≠ 1) : 0 < fall e s :=
  mul_pos (by have := sub_ne_zero.2 hs.symm; positivity) (fall_factor_pos he he1 s)

theorem fall_lt_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : fall e s < 1 := by
  have h := strictAntiOn_fall he he1 (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hs) hs.1
  have : fall e 0 = 1 := by
    simp [fall, smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]
  linarith

omit he1 in
theorem fall_le {s : ℝ} (hs : s ∈ Icc (1 / 3 : ℝ) 1) : fall e s ≤ e := by
  rw [fall, smoothTransition.one_of_one_le (show 1 ≤ 3 * s by linarith [hs.1]), mul_one,
    sub_sub_cancel]
  exact mul_le_of_le_one_left he.le (pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1]))

theorem deriv_fall_neg {s : ℝ} (hs : s < 1) : deriv (fall e) s < 0 := by
  have hχ : HasDerivAt (fun u => smoothTransition (3 * u))
      (deriv smoothTransition (3 * s) * 3) s := by
    have h := ((hasDerivAt_id s).const_mul 3)
    rw [mul_one] at h
    exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp s h
  have h : HasDerivAt (fall e) ((((2 : ℕ) : ℝ) * (1 - s) ^ (2 - 1) * (-1)) *
      (1 - (1 - e) * smoothTransition (3 * s)) +
      (1 - s) ^ 2 * (-((1 - e) * (deriv smoothTransition (3 * s) * 3)))) s :=
    (((hasDerivAt_id s).const_sub 1).pow 2).mul ((hχ.const_mul (1 - e)).const_sub 1)
  rw [h.deriv]
  have h1 := fall_factor_pos he he1 s
  have h2 : 0 ≤ deriv smoothTransition (3 * s) := smoothTransition.monotone.deriv_nonneg
  have h3 : 0 ≤ (1 - s) ^ 2 * ((1 - e) * (deriv smoothTransition (3 * s) * 3)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have h4 : 0 < (1 - s) * (1 - (1 - e) * smoothTransition (3 * s)) := mul_pos (by linarith) h1
  norm_num
  nlinarith

end BulkPiece

open BulkPiece

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- **Columns over coordinates.** -/
theorem exists_column {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O)
    (hinj : ∀ q ∈ O, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q))
    {h : X.carrier → ℝ} (hc : Continuous h) (hpos : ∀ q ∈ O, 0 < h (Φ q)) (above : Bool)
    (hseg : ∀ g ∈ Icc (0 : ℝ) 1, ((if above then 1 else 3) * g, g) ∈ O) {w : ℝ × ℝ}
    (hw : 0 < (if above then (1 : ℝ) else -1) * w.1) :
    ∃ (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1) ∧
      Network.IsSmoothFraming f ν ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ Φ '' O) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, 0 < (if above then (1 : ℝ) else -1) * (f s).2) ∧
      InjOn f (Icc 0 1) ∧ f 1 = (Φ ((if above then 1 else 3), 1), 0) ∧
      curveVelocity f 1 = (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ ((if above then 1 else 3), 1)
        ((if above then 1 else 3), 1), 0) ∧
      ν 1 = (0, 1) ∧ IsColumn h (Φ (0, 0)) Φ above f ν ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (f s).1 = Φ (0, 0) ∧
        (ν s).1 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (0, 0) w := by
  set σ : ℝ := if above then 1 else -1 with hσdef
  set slot : ℝ := if above then 1 else 3 with hslot
  have hσ : σ = 1 ∨ σ = -1 := by cases above <;> simp [hσdef]
  have hσ2 : σ * σ = 1 := by rcases hσ with e | e <;> simp [e]
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ O := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  set p := Φ (0, 0) with hp
  have hp0 : 0 < h p := hpos _ h00
  -- the least height under the segment
  obtain ⟨g₀, hg₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (show ContinuousOn (fun g => h (Φ (slot * g, g))) (Icc (0 : ℝ) 1) from
      hc.comp_continuousOn (hΦ.continuousOn.comp
        ((continuous_const.mul continuous_id).prodMk continuous_id).continuousOn hseg))
  have hm : 0 < h (Φ (slot * g₀, g₀)) := hpos _ (hseg _ hg₀)
  set e := min 1 (h (Φ (slot * g₀, g₀)) / (2 * h p)) with he_def
  have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  -- the curve and its derivatives
  set γ : ℝ → ℝ × ℝ := fun s => (slot * progress s, progress s) with hγ
  set τ : ℝ → ℝ := fun s => σ * (Real.sqrt (h p) * fall e s) with hτ
  have hγO : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ O := fun s hs => hseg _ (progress_mem hs)
  have hγd : ContDiff ℝ ∞ γ := (contDiff_const.mul contDiff_progress).prodMk contDiff_progress
  have hτd : ContDiff ℝ ∞ τ := contDiff_const.mul (contDiff_const.mul (contDiff_fall e))
  set dΦ : ℝ × ℝ → (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun q =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q with hdΦ
  set f : ℝ → X.carrier × ℝ := fun s => (Φ (γ s), τ s) with hf
  -- the framing
  set b : ℝ → ℝ := fun s => 1 - smoothTransition (2 * s - 1) with hb
  set β : ℝ → ℝ := fun s => w.2 * (1 - smoothTransition (6 * s - 1)) with hβ
  set ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s =>
    (dΦ (γ s) (w.1 * b s, β s), smoothTransition (2 * s - 1)) with hν
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1,
      curveVelocity f s = (dΦ (γ s) (deriv γ s), deriv τ s) := by
    intro s hs
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
    have h1 := ((hΦ.contMDiffAt (hO.mem_nhds (hγO s hs))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp s
        ((hγd.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt)
    have h2 := (hτd.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt
    unfold curveVelocity
    erw [((h1.prodMk h2).hasMFDerivWithinAt (s := Icc 0 1)).mfderivWithin hu]
    refine Prod.ext ?_ ?_
    · show dΦ (γ s) (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ s) (1 : ℝ)) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    · show ContinuousLinearMap.toSpanSingleton ℝ (deriv τ s) (1 : ℝ) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hγ' : ∀ s, deriv γ s = (slot * deriv progress s, deriv progress s) := fun s =>
    (((hasDerivAt_progress s).const_mul slot).prodMk (hasDerivAt_progress s)).deriv
  have hτ' : ∀ s, deriv τ s = σ * (Real.sqrt (h p) * deriv (fall e) s) := fun s =>
    ((((contDiff_fall e).differentiable (by simp) s).hasDerivAt.const_mul
      (Real.sqrt (h p))).const_mul σ).deriv
  have hγ0 : ∀ {s}, s ≤ 1 / 3 → γ s = (0, 0) := fun {s} hs => by
    simp [hγ, progress_of_le hs]
  have hβ0 : ∀ {s}, 1 / 3 ≤ s → β s = 0 := fun {s} hs => by
    simp [hβ, smoothTransition.one_of_one_le (show 1 ≤ 6 * s - 1 by linarith)]
  refine ⟨f, ν, ?_, ⟨?_, ?_⟩, fun s hs => ⟨_, hγO s hs, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hΦ.comp hγd.contMDiff.contMDiffOn hγO).prodMk hτd.contMDiff.contMDiffOn
  · -- smooth in the tangent bundle
    set Ψ : (ℝ × ℝ) × ℝ → X.carrier × ℝ := fun q => (Φ q.1, q.2) with hΨ
    have hopen : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
    have hΨs : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ (O ×ˢ univ) :=
      (hΦ.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1).prodMk
        contDiff_snd.contMDiff.contMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ).tangent ∞
        (fun s => (⟨(γ s, τ s), ((w.1 * b s, β s), smoothTransition (2 * s - 1))⟩ :
          TangentBundle 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ))) (Icc 0 1) := by
      have hχ : ∀ a c : ℝ, ContDiff ℝ ∞ fun s => smoothTransition (a * s - c) := fun a c =>
        smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      exact Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
        ⟨(hγd.prodMk hτd).contMDiff.contMDiffOn,
          (((contDiff_const.mul (contDiff_const.sub (hχ 2 1))).prodMk
            (contDiff_const.mul (contDiff_const.sub (hχ 6 1)))).prodMk
              (hχ 2 1)).contMDiff.contMDiffOn⟩
    refine ((hΨs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn).comp hsec
      fun s hs => ⟨hγO s hs, mem_univ _⟩).congr fun s hs => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show ν s = mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (O ×ˢ univ) (γ s, τ s)
      ((w.1 * b s, β s), smoothTransition (2 * s - 1))
    rw [mfderivWithin_of_isOpen hopen ⟨hγO s hs, mem_univ _⟩]
    have h1 := ((hΦ.contMDiffAt (hO.mem_nhds (hγO s hs))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (γ s, τ s)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt
    have h2 := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := (γ s, τ s)) |>.hasMFDerivAt
    erw [(h1.prodMk h2).mfderiv]
    rfl
  · intro s hs
    rw [hvel s hs, LinearIndependent.pair_iff]
    intro a c h0
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    have h1' : dΦ (γ s) (a • deriv γ s + c • (w.1 * b s, β s)) = 0 := by
      rw [map_add, map_smul, map_smul]; exact h1
    have h2' : a * deriv τ s + c * smoothTransition (2 * s - 1) = 0 := h2
    have hv := hinj _ (hγO s hs) (h1'.trans (map_zero (dΦ (γ s))).symm)
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hv
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hγ',
      Prod.fst_zero, Prod.snd_zero] at e0 e1
    have hw0 : w.1 ≠ 0 := fun h => by simp [h] at hw
    rcases le_or_gt s (1 / 3) with hs3 | hs3
    · have hb1 : b s = 1 := by
        simp [hb, smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)]
      have hd0 : deriv progress s = 0 := by
        have hcl : s ∈ closure (Iio (1 / 3 : ℝ)) := by rw [closure_Iio]; exact hs3
        refine closure_minimal (fun u hu => ?_) (isClosed_eq
          (contDiff_progress.continuous_deriv (by simp)) continuous_const) hcl
        exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq <|
          (eventually_lt_nhds hu).mono fun v hv => progress_of_le hv.le).deriv
      simp only [hd0, mul_zero, zero_add, hb1, mul_one] at e0
      obtain rfl : c = 0 := (mul_eq_zero.1 e0).resolve_right hw0
      refine ⟨(mul_eq_zero.1 (by simpa using h2')).resolve_right ?_, rfl⟩
      rw [hτ']
      exact mul_ne_zero (fun h => by simp [h] at hσ2)
        (mul_ne_zero (Real.sqrt_pos.2 hp0).ne'
          (deriv_fall_neg he he1 (by linarith : s < 1)).ne)
    · rw [hβ0 hs3.le, mul_zero, add_zero] at e1
      obtain rfl : a = 0 := (mul_eq_zero.1 e1).resolve_right (deriv_progress_pos hs3).ne'
      refine ⟨rfl, ?_⟩
      simp only [zero_mul, zero_add] at e0 h2'
      by_contra hc0
      have hb0 : b s = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 e0).resolve_left hc0)).resolve_left hw0
      have hχ1 : smoothTransition (2 * s - 1) = 1 := by simp only [hb] at hb0; linarith
      rw [hχ1, mul_one] at h2'
      exact hc0 h2'
  · intro s hs
    show 0 < σ * (σ * (Real.sqrt (h p) * fall e s))
    rw [← mul_assoc, hσ2, one_mul]
    exact mul_pos (Real.sqrt_pos.2 hp0) (fall_pos he he1 hs.2.ne)
  · intro a ha c hc' hac
    have hsq := Real.sqrt_pos.2 hp0
    exact (strictAntiOn_fall he he1).injOn ha hc' (mul_left_cancel₀ hsq.ne'
      (mul_left_cancel₀ (fun h => by simp [h] at hσ2) (congrArg Prod.snd hac :)))
  · simp [hf, hγ, hτ, fall, progress_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
  · rw [hvel 1 (right_mem_Icc.2 zero_le_one), hγ', hτ',
      deriv_progress_of_ge (by norm_num : (2 / 3 : ℝ) < 1)]
    have hd1 : deriv (fall e) 1 = 0 := by
      have h : HasDerivAt (fall e) (0 * (1 - (1 - e) * smoothTransition (3 * 1)) + (1 - 1) ^ 2 *
          deriv (fun u => 1 - (1 - e) * smoothTransition (3 * u)) 1) (1 : ℝ) := by
        refine HasDerivAt.mul ((((hasDerivAt_id (1 : ℝ)).const_sub 1).pow 2).congr_deriv
          (by simp)) (DifferentiableAt.hasDerivAt ?_)
        exact (differentiableAt_const _).sub ((differentiableAt_const _).mul
          (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).comp _
            (by fun_prop)))
      rw [h.deriv]
      simp
    simp [hd1, hγ, progress_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num), hdΦ]
    rfl
  · norm_num [hν, hb, hβ0 (show (1 / 3 : ℝ) ≤ 1 by norm_num), smoothTransition.one]
    exact map_zero _
  · refine ⟨progress, monotoneOn_progress, progress_of_le (by norm_num),
      progress_of_ge (by norm_num), fun s _ => rfl, ?_, fun s hs => ⟨?_, ?_⟩, fun s hs => ?_⟩
    · show σ * (Real.sqrt (h p) * fall e 0) = σ * Real.sqrt (h p)
      simp [fall, smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]
    · show 0 < σ * (σ * (Real.sqrt (h p) * fall e s))
      rw [← mul_assoc, hσ2, one_mul]
      exact mul_pos (Real.sqrt_pos.2 hp0) (fall_pos he he1 hs.2.ne)
    · show (σ * (Real.sqrt (h p) * fall e s)) ^ 2 < h (Φ (γ s))
      rw [show (σ * (Real.sqrt (h p) * fall e s)) ^ 2 = h p * fall e s ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le, sq σ, hσ2, one_mul]]
      have hf0 := fall_pos he he1 hs.2.ne
      rcases le_or_gt s (1 / 3) with hs3 | hs3
      · rw [hγ0 hs3]
        exact mul_lt_of_lt_one_right hp0 (pow_lt_one₀ hf0.le
          (fall_lt_one he he1 ⟨hs.1, hs.2.le⟩) two_ne_zero)
      · have hge : h (Φ (slot * g₀, g₀)) ≤ h (Φ (γ s)) :=
          hmin (progress_mem (Ioo_subset_Icc_self hs))
        have h1 : fall e s ≤ e := fall_le he ⟨hs3.le, hs.2.le⟩
        have h2 : h p * e ≤ h (Φ (slot * g₀, g₀)) / 2 :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hp0.le).trans_eq (by field_simp)
        nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le,
          mul_nonneg hp0.le (mul_nonneg hf0.le (sub_nonneg.2 (h1.trans he1)))]
    · refine ⟨β s, σ * (w.1 * b s), ?_, ?_, ?_, fun hg => hβ0 ?_⟩
      · show dΦ (γ s) (w.1 * b s, β s) = (σ * (σ * (w.1 * b s))) • dΦ (γ s) (1, 0) +
          β s • dΦ (γ s) (0, 1)
        rw [← mul_assoc σ σ, hσ2, one_mul, ← map_smul, ← map_smul, ← map_add]
        simp
      · rw [← mul_assoc]
        exact mul_nonneg hw.le (sub_nonneg.2 (smoothTransition.le_one _))
      · intro h0
        rw [← mul_assoc, mul_eq_zero, or_iff_right hw.ne'] at h0
        have hχ1 : smoothTransition (2 * s - 1) = 1 := by simp only [hb] at h0; linarith
        refine ⟨hβ0 (not_lt.1 fun hlt => ?_), ?_⟩
        · rw [smoothTransition.zero_of_nonpos (by linarith)] at hχ1
          exact zero_ne_one hχ1
        · show 0 < smoothTransition (2 * s - 1)
          rw [hχ1]
          exact one_pos
      · exact not_lt.1 fun hlt => hg (progress_of_le hlt.le)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num))]
      with s hs
    have hs' : s < 1 / 6 := hs
    have hs3 : s ≤ 1 / 3 := by linarith
    refine ⟨by simp [hf, hp, hγ0 hs3], ?_⟩
    simp [hν, hb, hβ, hdΦ,
      smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 6 * s - 1 ≤ 0 by linarith)]
    exact congrArg (fun q => dΦ q w) (hγ0 hs3)

end DefectTQFT.FRS

end
