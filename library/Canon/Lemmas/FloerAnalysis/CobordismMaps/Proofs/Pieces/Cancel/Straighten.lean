/-
A birth in a product, straightened by an isotopy of the slices.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FlatCoord
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Straightening a birth in a product

A birth inserted into the coordinate of the interval of a product `[0, 1] × M` is one in a product
chart after an isotopy of the slices: in the coordinates `(flat, rest)` of its chart the slices
are embedded balls moving with the coordinate of the interval, and an isotopy carries the first of
them along.

## Main definitions

* `FloerAnalysis.Cancel.birthHeight`: the coordinate of the interval with a birth inserted in a
  product chart.

## Main results

* `FloerAnalysis.Cancel.exists_straight_birth`: every inserted birth is one of these.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HandleCalculus.BirthModel
open Canon.BirthModel (cubicRoot cubicRoot_spec contDiff_cubicRoot)

noncomputable section

namespace FloerAnalysis.Cancel

/-- Space with the first coordinate apart. -/
abbrev Slice : Type := EuclideanSpace ℝ (Fin 3)

/-- The point with first coordinate `u` and the others `q`. -/
def slicePoint (u : ℝ) (q : Slice) : Space 3 := WithLp.toLp 2 (Fin.cons u fun i => q i)

/-- The coordinates other than the first. -/
def sliceCoord (p : Space 3) : Slice := WithLp.toLp 2 fun i => p i.succ

@[simp] theorem slicePoint_zero (u : ℝ) (q : Slice) : slicePoint u q 0 = u := by simp [slicePoint]

@[simp] theorem slicePoint_succ (u : ℝ) (q : Slice) (i : Fin 3) : slicePoint u q i.succ = q i := by
  simp [slicePoint]

theorem sliceCoord_slicePoint (u : ℝ) (q : Slice) : sliceCoord (slicePoint u q) = q :=
  PiLp.ext fun i => by simp [sliceCoord]

theorem slicePoint_sliceCoord (p : Space 3) : slicePoint (p 0) (sliceCoord p) = p :=
  PiLp.ext (Fin.cases (by simp) fun i => by simp [sliceCoord])

theorem contDiff_slicePoint : ContDiff ℝ ∞ fun z : ℝ × Slice => slicePoint z.1 z.2 := by
  refine contDiff_piLp' 2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp <;> fun_prop

theorem contDiff_sliceCoord : ContDiff ℝ ∞ sliceCoord :=
  contDiff_piLp' 2 fun i => by simp [sliceCoord]; fun_prop

theorem transSq_slicePoint (u : ℝ) (q : Slice) : transSq (slicePoint u q) = ‖q‖ ^ 2 := by
  simp [transSq, EuclideanSpace.norm_sq_eq]

variable {s : Fin 3 → ℝ}

/-- The point of the birth's chart with `flat = u` and the other coordinates `q`. -/
def boxPoint (s : Fin 3 → ℝ) (u : ℝ) (q : Slice) : Space 3 := (flatCoord s).symm (slicePoint u q)

theorem flat_boxPoint (u : ℝ) (q : Slice) : flat s (boxPoint s u q) = u := by
  rw [boxPoint, ← flatCoord_apply_zero, Homeomorph.apply_symm_apply, slicePoint_zero]

theorem sliceCoord_boxPoint (u : ℝ) (q : Slice) : sliceCoord (boxPoint s u q) = q :=
  PiLp.ext fun i => by simp [sliceCoord, boxPoint]

theorem boxPoint_flat (p : Space 3) : boxPoint s (flat s p) (sliceCoord p) = p := by
  rw [boxPoint, ← flatCoord_apply_zero (s := s)]
  refine Eq.trans (congrArg (flatCoord s).symm ?_) ((flatCoord s).symm_apply_apply p)
  rw [show sliceCoord p = sliceCoord (flatCoord s p) from PiLp.ext fun i => by simp [sliceCoord],
    slicePoint_sliceCoord]

theorem contDiff_boxPoint (s : Fin 3 → ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × Slice => boxPoint s z.1 z.2 :=
  (contDiff_flatCoord_symm s).comp contDiff_slicePoint

/-- The box `|u| ≤ 200000`, `‖q‖ < 48` lies in the ball of radius `128`. -/
theorem norm_boxPoint_le (hs : ∀ i, s i ^ 2 = 1) {u : ℝ} (hu : |u| ≤ 200000) {q : Slice}
    (hq : ‖q‖ < 48) : ‖boxPoint s u q‖ ≤ 128 := by
  set p := boxPoint s u q
  have hT : transSq p = ‖q‖ ^ 2 := by
    rw [← transSq_slicePoint u q, ← transSq_flatCoord (s := s) p]
    simp [p, boxPoint]
  have hq2 : ‖q‖ ^ 2 ≤ 2304 := by nlinarith [norm_nonneg q]
  have hF := abs_le.1 ((abs_transForm_le hs p).trans (hT.le.trans hq2))
  have he : p 0 ^ 3 / 3 + p 0 + transForm s p = u := flat_boxPoint u q
  have hu' := abs_le.1 hu
  have h1 : p 0 ≤ 85 := by
    by_contra h; nlinarith [not_le.1 h, sq_nonneg (p 0)]
  have h2 : -85 ≤ p 0 := by
    by_contra h; nlinarith [not_le.1 h, sq_nonneg (p 0)]
  nlinarith [norm_sq_eq p, norm_nonneg p, sq_nonneg (p 0)]

/-- The ball of the birth lies in the box `|u| < 40000`, `‖q‖ < 46`. -/
theorem abs_flat_lt (hs : ∀ i, s i ^ 2 = 1) {p : Space 3} (hp : ‖p‖ < 46) :
    |flat s p| < 40000 ∧ ‖sliceCoord p‖ < 46 := by
  have h2 : ‖p‖ ^ 2 < 2116 := by nlinarith [norm_nonneg p]
  rw [norm_sq_eq] at h2
  have hT := transSq_nonneg p
  have hF := abs_le.1 ((abs_transForm_le hs p).trans (show transSq p ≤ 2116 by nlinarith))
  have hS : ‖sliceCoord p‖ ^ 2 = transSq p := by
    simp [transSq, sliceCoord, EuclideanSpace.norm_sq_eq]
  have hp0 : p 0 ^ 2 < 2116 := by nlinarith
  have hlo : -46 < p 0 := by nlinarith
  have hhi : p 0 < 46 := by nlinarith
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, by nlinarith [norm_nonneg (sliceCoord p)]⟩
  · rw [flat]; nlinarith
  · rw [flat]; nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Slice M] [IsManifold (𝓡 3) ∞ M]

open Classical in
/-- The coordinate of the interval with a birth of indices `j`, `j + 1`, of scale `a` and middle
value `c`, inserted in the product chart over `e`. -/
def birthHeight (e : OpenPartialHomeomorph M Slice) (j : ℕ) (a c t : ℝ) (x : M) : ℝ :=
  if x ∈ e.source then a * height (Canon.morseSign j) 0
    (boxPoint (Canon.morseSign j) ((t - c) / a) (e x)) + c
  else t

/-- A clamp of the unit interval which is the identity off margins of width `1 / 18`. -/
theorem exists_clamp : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ r, η r ∈ Icc (0 : ℝ) 1) ∧
    (∀ r ≤ 0, η r = 0) ∧ (∀ r, 1 ≤ r → η r = 1) ∧
    ∀ r ∈ Icc (1 / 18 : ℝ) (17 / 18), η r = r := by
  set σ := Real.smoothTransition
  have hσ : ∀ r, σ r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  refine ⟨fun r => r * σ (18 * r) * (1 - σ (18 * r - 17)) + σ (18 * r - 17), ?_, fun r => ?_,
    fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have := hσs
    fun_prop
  · simp only
    have h1 := hσ (18 * r)
    have h2 := hσ (18 * r - 17)
    rcases le_total r 0 with h | h
    · rw [show σ (18 * r) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      simpa using h2
    rcases le_total r 1 with h' | h'
    · have h3 : r * σ (18 * r) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg h h1.1, mul_le_one₀ h' h1.1 h1.2⟩
      constructor <;> nlinarith [h3.1, h3.2, h2.1, h2.2]
    · rw [show σ (18 * r - 17) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
      simp
  · simp [σ, Real.smoothTransition.zero_of_nonpos (show 18 * r ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 18 * r - 17 ≤ 0 by linarith)]
  · simp [σ, Real.smoothTransition.one_of_one_le (show 1 ≤ 18 * r - 17 by linarith)]
  · simp [σ, Real.smoothTransition.one_of_one_le (show 1 ≤ 18 * r by linarith [hr.1]),
      Real.smoothTransition.zero_of_nonpos (show 18 * r - 17 ≤ 0 by linarith [hr.2])]

/-- The path of `u` over the times, bounded by `200000` and linear on `[-1, 2]`. -/
theorem exists_track : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ r, |β r| ≤ 200000) ∧
    ∀ r ∈ Icc (-1 : ℝ) 2, β r = -45000 + 90000 * r := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  refine ⟨fun r => b r * (-45000 + 90000 * r), ?_, fun r => ?_, fun r hr => ?_⟩
  · exact b.contDiff.mul (contDiff_const.add (contDiff_const.mul contDiff_id))
  · by_cases h : r ∈ closedBall (1 / 2 : ℝ) 2
    · rw [Real.closedBall_eq_Icc] at h
      have hle : |(-45000 + 90000 * r)| ≤ 200000 :=
        abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans hle
    · simp only [b.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 h)).le, zero_mul]
      norm_num
  · show b r * (-45000 + 90000 * r) = _
    rw [b.one_of_mem_closedBall (by rw [Real.closedBall_eq_Icc]; norm_num; exact hr), one_mul]

section Slices

variable {a c : ℝ} {ψ : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × M) (Space 3)}
  (hψ : ContMDiffOn ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) ∞ ψ ψ.source)
  (hψs : ContMDiffOn (𝓡 4) ((𝓡∂ 1).prod (𝓡 3)) ∞ ψ.symm ψ.target)
  (hbox : ∀ (u : ℝ) (q : Slice), |u| ≤ 200000 → ‖q‖ < 48 → boxPoint s u q ∈ ψ.target)
  (hflat : ∀ p ∈ ψ.source, (p.1 : ℝ) = a * flat s (ψ p) + c)

include hbox hflat

omit [ChartedSpace Slice M] [IsManifold (𝓡 3) ∞ M] in
/-- The coordinate of the interval on the box. -/
theorem fst_boxPoint {u : ℝ} {q : Slice} (hu : |u| ≤ 200000) (hq : ‖q‖ < 48) :
    ((ψ.symm (boxPoint s u q)).1 : ℝ) = a * u + c := by
  rw [hflat _ (ψ.map_target (hbox u q hu hq)), ψ.right_inv (hbox u q hu hq), flat_boxPoint]

omit [ChartedSpace Slice M] [IsManifold (𝓡 3) ∞ M] in
/-- The slice of a value of `u` lies in one slice of the product, and the chart gives back its
coordinates. -/
theorem boxPoint_slice {τ : Icc (0 : ℝ) 1} {u : ℝ} {q : Slice} (hτ : (τ : ℝ) = a * u + c)
    (hu : |u| ≤ 200000) (hq : ‖q‖ < 48) :
    (τ, (ψ.symm (boxPoint s u q)).2) ∈ ψ.source ∧
      sliceCoord (ψ (τ, (ψ.symm (boxPoint s u q)).2)) = q := by
  have h : (τ, (ψ.symm (boxPoint s u q)).2) = ψ.symm (boxPoint s u q) :=
    Prod.ext (Subtype.ext (hτ.trans (fst_boxPoint hbox hflat hu hq).symm)) rfl
  rw [h, ψ.right_inv (hbox u q hu hq), sliceCoord_boxPoint]
  exact ⟨ψ.map_target (hbox u q hu hq), rfl⟩

include hψ hψs

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slices are immersed. -/
theorem injective_mfderiv_slice {u : ℝ} (hu : |u| ≤ 200000) {q : Slice} (hq : ‖q‖ < 48) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (fun q => (ψ.symm (boxPoint s u q)).2) q) := by
  set τ := (ψ.symm (boxPoint s u q)).1
  have hτ : (τ : ℝ) = a * u + c := fst_boxPoint hbox hflat hu hq
  set F : Slice → M := fun q => (ψ.symm (boxPoint s u q)).2
  set L : M → Slice := fun x => sliceCoord (ψ (τ, x))
  have hF : MDifferentiableAt (𝓡 3) (𝓡 3) F q :=
    (contMDiffAt_snd.comp q ((hψs.contMDiffAt (ψ.open_target.mem_nhds (hbox u q hu hq))).comp q
      ((contDiff_boxPoint s).contMDiff.comp
        (contMDiff_const.prodMk_space contMDiff_id)).contMDiffAt)).mdifferentiableAt (by simp)
  have hmem : (τ, F q) ∈ ψ.source := (boxPoint_slice hbox hflat hτ hu hq).1
  have hL : MDifferentiableAt (𝓡 3) (𝓡 3) L (F q) :=
    (contDiff_sliceCoord.contMDiff.contMDiffAt.comp (F q)
      ((hψ.contMDiffAt (ψ.open_source.mem_nhds hmem)).comp (F q)
        (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)
  have hid : L ∘ F =ᶠ[𝓝 q] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq)] with q' hq'
    exact (boxPoint_slice hbox hflat hτ hu (mem_ball_zero_iff.1 hq')).2
  intro v w e
  have h1 := (mfderiv_comp q hL hF).symm.trans (hid.mfderiv_eq.trans mfderiv_id)
  have hv := DFunLike.congr_fun h1 v
  have hw := DFunLike.congr_fun h1 w
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  exact hv.symm.trans ((congrArg _ e).trans hw)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The chart of one slice. -/
theorem exists_sliceChart (ha : a ≠ 0) {u : ℝ} (hu : |u| ≤ 200000) :
    ∃ e : OpenPartialHomeomorph M Slice, e.target = ball 0 47 ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      ∀ q, e.symm q = (ψ.symm (boxPoint s u q)).2 := by
  set τ : Icc (0 : ℝ) 1 := (ψ.symm (boxPoint s u 0)).1
  have hτ : (τ : ℝ) = a * u + c := fst_boxPoint hbox hflat hu (by simp)
  set F : Slice → M := fun q => (ψ.symm (boxPoint s u q)).2
  set L : M → Slice := fun x => sliceCoord (ψ (τ, x))
  set U : Set M := {x | (τ, x) ∈ ψ.source}
  have hU : IsOpen U := ψ.open_source.preimage (continuous_const.prodMk continuous_id)
  have hLs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ L U :=
    contDiff_sliceCoord.contMDiff.comp_contMDiffOn (hψ.comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => hx)
  have h48 : ∀ {q : Slice}, q ∈ ball (0 : Slice) 47 → ‖q‖ < 48 := fun hq =>
    (mem_ball_zero_iff.1 hq).trans (by norm_num)
  have hFs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F (ball 0 47) :=
    contMDiff_snd.comp_contMDiffOn (hψs.comp ((contDiff_boxPoint s).contMDiff.comp
      (contMDiff_const.prodMk_space contMDiff_id)).contMDiffOn fun q hq => hbox u q hu (h48 hq))
  refine ⟨{
    toFun := L
    invFun := F
    source := U ∩ L ⁻¹' ball 0 47
    target := ball 0 47
    map_source' := fun x hx => hx.2
    map_target' := fun q hq => ⟨(boxPoint_slice hbox hflat hτ hu (h48 hq)).1, by
      show L (F q) ∈ ball 0 47
      rw [show L (F q) = q from (boxPoint_slice hbox hflat hτ hu (h48 hq)).2]
      exact hq⟩
    left_inv' := fun x hx => ?_
    right_inv' := fun q hq => (boxPoint_slice hbox hflat hτ hu (h48 hq)).2
    open_source := hLs.continuousOn.isOpen_inter_preimage hU isOpen_ball
    open_target := isOpen_ball
    continuousOn_toFun := hLs.continuousOn.mono inter_subset_left
    continuousOn_invFun := hFs.continuousOn }, rfl, hLs.mono inter_subset_left, hFs, fun _ => rfl⟩
  have e : flat s (ψ (τ, x)) = u := mul_left_cancel₀ ha (by linarith [hflat _ hx.1])
  show (ψ.symm (boxPoint s u (sliceCoord (ψ (τ, x))))).2 = x
  rw [← e, boxPoint_flat, ψ.left_inv hx.1]

variable [T2Space M] [SigmaCompactSpace M]

/-- **The slices are carried along by an isotopy.**  The slices of the box `|u| ≤ 40000` are the
images of the one at `u = -45000` under an isotopy at rest for the values outside `|u| < 45000`. -/
theorem exists_slice_isotopy (ha : 0 < a) (hzero : 0 < c - 45000 * a) :
    ∃ (e : OpenPartialHomeomorph M Slice) (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, t ≤ c - 45000 * a → Φ t x = x) ∧
      (∀ t t' x, c + 45000 * a ≤ t → c + 45000 * a ≤ t' → Φ t x = Φ t' x) ∧
      e.target = ball 0 47 ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      ∀ (u : ℝ) (q : Slice), |u| ≤ 40000 → ‖q‖ < 47 →
        Φ (a * u + c) (e.symm q) = (ψ.symm (boxPoint s u q)).2 := by
  obtain ⟨β, hβs, hβb, hβ⟩ := exists_track
  obtain ⟨η, hηs, hηI, hη0, hη1, hηid⟩ := exists_clamp
  obtain ⟨e, het, hes, hes', he⟩ := exists_sliceChart hψ hψs hbox hflat ha.ne' (hβb 0)
  set F : ℝ × Slice → M := fun z => (ψ.symm (boxPoint s (β z.1) z.2)).2
  have hFs : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ F (univ ×ˢ ball 0 48) :=
    contMDiff_snd.comp_contMDiffOn (hψs.comp ((contDiff_boxPoint s).contMDiff.comp
      ((hβs.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)).contMDiffOn fun z hz =>
        hbox _ _ (hβb _) (mem_ball_zero_iff.1 hz.2))
  have h48 : ∀ {q : Slice}, q ∈ closedBall (0 : Slice) 47 → ‖q‖ < 48 := fun hq =>
    (mem_closedBall_zero_iff.1 hq).trans_lt (by norm_num)
  have hinj : ∀ r : ℝ, InjOn (fun q => F (r, q)) (closedBall 0 47) := fun r q hq q' hq' h => by
    have hτ := fst_boxPoint hbox hflat (hβb r) (h48 hq)
    simp only [F] at h
    rw [← (boxPoint_slice hbox hflat hτ (hβb r) (h48 hq)).2,
      ← (boxPoint_slice hbox hflat hτ (hβb r) (h48 hq')).2, h]
  obtain ⟨Φ₀, hΦs, hΦi, hΦ0, -, hΦ⟩ := HandleCalculus.Isotopy.exists_isotopy_of_global_family
    (M := M) (X := Slice) (I' := 𝓡 3) isOpen_ball hFs (isCompact_closedBall 0 47)
    (fun q hq => mem_ball_zero_iff.2 (h48 hq)) (fun r _ => hinj r)
    (fun r _ q hq => injective_mfderiv_slice hψ hψs hbox hflat (hβb r) (h48 hq))
    (isCompact_closedBall 0 47) Subset.rfl
    (fun x hx hx' => absurd hx hx') isOpen_univ (fun _ _ _ _ => mem_univ _) hηs hηI (hη0 0 le_rfl)
  set θ : ℝ → ℝ := fun t => η (((t - c) / a + 45000) / 90000) with hθ
  have hθs : ContDiff ℝ ∞ θ := hηs.comp
    ((((contDiff_id.sub contDiff_const).div_const a).add contDiff_const).div_const 90000)
  have hθ0 : ∀ t, t ≤ c - 45000 * a → θ t = 0 := fun t ht => hη0 _ (by
    have : (t - c) / a ≤ -45000 := (div_le_iff₀ ha).2 (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have hθ1 : ∀ t, c + 45000 * a ≤ t → θ t = 1 := fun t ht => hη1 _ (by
    have : 45000 ≤ (t - c) / a := (le_div_iff₀ ha).2 (by linarith)
    rw [le_div_iff₀ (by norm_num)]
    linarith)
  have h0 : θ 0 = 0 := hθ0 0 hzero.le
  refine ⟨e, fun t => Φ₀ (θ t),
    hΦs.comp ((hθs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    hΦi.comp ((hθs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun x => by simp [h0, hΦ0], fun t x ht => by simp [hθ0 t ht, hΦ0],
    fun t t' x ht ht' => by simp [hθ1 t ht, hθ1 t' ht'], het, hes, hes', fun u q hu hq => ?_⟩
  obtain ⟨hu₁, hu₂⟩ := abs_le.1 hu
  have hr : (u + 45000) / 90000 ∈ Icc (1 / 18 : ℝ) (17 / 18) := ⟨by linarith, by linarith⟩
  have hθu : θ (a * u + c) = (u + 45000) / 90000 := by
    rw [hθ]
    simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
    exact hηid _ hr
  rw [he]
  refine (hΦ (θ (a * u + c)) q (mem_closedBall_zero_iff.2 hq.le)).trans ?_
  simp only [F, hθu, hηid _ hr]
  rw [hβ _ ⟨by linarith, by linarith⟩]
  rw [show -45000 + 90000 * ((u + 45000) / 90000) = u by ring]

end Slices

variable [T2Space M] [SigmaCompactSpace M] {g : Icc (0 : ℝ) 1 × M → ℝ} {j : ℕ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × M) (Space 3)}

/-- **A birth in a product is straight after an isotopy of the slices.** -/
theorem exists_straight_birth (ha : 0 < a)
    (hsrc : ∀ p ∈ ψ.source, (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hψ : ContMDiffOn ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) ∞ ψ ψ.source)
    (hψs : ContMDiffOn (𝓡 4) ((𝓡∂ 1).prod (𝓡 3)) ∞ ψ.symm ψ.target)
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hflat : ∀ p ∈ ψ.source, (p.1 : ℝ) = a * flat (Canon.morseSign j) (ψ p) + c)
    (hheight : ∀ p ∈ ψ.source, g p = a * height (Canon.morseSign j) 0 (ψ p) + c)
    (hout : ∀ p ∉ ψ.source, g p = p.1) :
    ∃ (e : OpenPartialHomeomorph M Slice) (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, t ≤ c - 45000 * a → Φ t x = x) ∧
      (∀ t t' x, c + 45000 * a ≤ t → c + 45000 * a ≤ t' → Φ t x = Φ t' x) ∧
      0 < c - 45000 * a ∧ c + 45000 * a < 1 ∧ e.target = ball 0 47 ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      ∀ (t : Icc (0 : ℝ) 1) (x : M), g (t, x) = birthHeight e j a c t ((Φ t).symm x) := by
  have hs : ∀ i, Canon.morseSign (n := 3) j i ^ 2 = 1 := HandleCalculus.morseSign_sq j
  have hbox : ∀ (u : ℝ) (q : Slice), |u| ≤ 200000 → ‖q‖ < 48 →
      boxPoint (Canon.morseSign j) u q ∈ ψ.target :=
    fun u q hu hq => hball (mem_closedBall_zero_iff.2 (norm_boxPoint_le hs hu hq))
  have hwin : ∀ {u : ℝ}, |u| ≤ 200000 → a * u + c ∈ Ioo (0 : ℝ) 1 := fun {u} hu => by
    have h := hsrc _ (ψ.map_target (hbox u 0 hu (by simp)))
    rwa [fst_boxPoint hbox hflat hu (by simp)] at h
  have hlow := (hwin (u := -45000) (by norm_num)).1
  have hhigh := (hwin (u := 45000) (by norm_num)).2
  obtain ⟨e, Φ, hΦs, hΦi, hΦ0, hΦlow, hΦhigh, het, hes, hes', hmove⟩ :=
    exists_slice_isotopy hψ hψs hbox hflat ha (by linarith)
  refine ⟨e, Φ, hΦs, hΦi, hΦ0, hΦlow, hΦhigh, by linarith, by linarith, het, hes, hes',
    fun t x => ?_⟩
  -- where the new height differs from the old one
  have hcore : g (t, x) ≠ t → ∃ u q, |u| < 40000 ∧ ‖q‖ < 46 ∧ a * u + c = t ∧
      (t, x) = ψ.symm (boxPoint (Canon.morseSign j) u q) := fun hp => by
    by_cases hs' : (t, x) ∈ ψ.source
    · have h46 : ‖ψ (t, x)‖ < 46 := by
        by_contra h
        refine hp ?_
        rw [hheight _ hs', height_zero_eq_flat _ (by nlinarith [not_lt.1 h])]
        exact (hflat _ hs').symm
      obtain ⟨h1, h2⟩ := abs_flat_lt hs h46
      exact ⟨_, _, h1, h2, (hflat _ hs').symm, by rw [boxPoint_flat, ψ.left_inv hs']⟩
    · exact absurd (hout _ hs') hp
  set u := ((t : ℝ) - c) / a with hu
  have htu : a * u + c = t := by rw [hu]; field_simp; ring
  have huniq : ∀ {u' : ℝ}, a * u' + c = t → u' = u := fun h =>
    mul_left_cancel₀ ha.ne' (by linarith)
  have hxy : Φ t ((Φ t).symm x) = x := (Φ t).apply_symm_apply x
  rw [birthHeight]
  split_ifs with hye
  · have hq : ‖e ((Φ t).symm x)‖ < 47 := mem_ball_zero_iff.1 (het ▸ e.map_source hye)
    by_cases huw : |u| ≤ 40000
    · have h := hmove u _ huw hq
      rw [e.left_inv hye, htu, hxy] at h
      have hmem := hbox u (e ((Φ t).symm x)) (huw.trans (by norm_num)) (by linarith)
      have hp : (t, x) = ψ.symm (boxPoint (Canon.morseSign j) u (e ((Φ t).symm x))) :=
        Prod.ext (Subtype.ext (((fst_boxPoint hbox hflat (huw.trans (by norm_num))
          (by linarith)).trans htu).symm)) h
      rw [hp, hheight _ (ψ.map_target hmem), ψ.right_inv hmem]
    · by_cases hg : g (t, x) = t
      · have h46 : 46 ≤ ‖boxPoint (Canon.morseSign j) u (e ((Φ t).symm x))‖ :=
          not_lt.1 fun h => huw (by simpa [flat_boxPoint] using (abs_flat_lt hs h).1.le)
        rw [hg, height_zero_eq_flat _ (by nlinarith), flat_boxPoint, htu]
      · obtain ⟨u', -, hu', -, ht', -⟩ := hcore hg
        exact absurd (huniq ht' ▸ hu'.le) huw
  · by_contra hg
    obtain ⟨u', q', hu', hq', ht', hp⟩ := hcore hg
    have h := hmove u' q' hu'.le (by linarith)
    rw [ht', ← congrArg Prod.snd hp] at h
    refine hye ?_
    have h' : e.symm q' = (Φ t).symm x := by
      rw [← show Φ t (e.symm q') = x from h, (Φ t).symm_apply_apply]
    exact h' ▸ e.map_target (het.symm ▸ mem_ball_zero_iff.2 (by linarith))

end FloerAnalysis.Cancel
