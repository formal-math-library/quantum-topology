/-
Lemmas only: the circle relation for a closed strand in a cube.
-/
import Canon.Lemmas.BareCurves.LinkMoves

/-!
# The circle relation for a loop in a cube

A framed closed curve in a cube that runs once round the vertical axis, with the vertical field, is
moved to the flat unit circle, or to its image under a half turn. So it satisfies the circle
relation.

## Main results

* `BareCurves.IsSkeinValue.exists_append`: a closed curve in a cube is moved in a family.
* `BareCurves.IsSkeinValue.smul_eq_of_loop`: **the circle relation** for such a curve.
-/

open Function Homfly Set Skein SkeinStructure.BandBridge
open Knot.BallCurve (vec)
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {part : R3 → ι} {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V} {n : ℕ} {J φ : R3 → R3}

/-- The framed points of a curve do not depend on its parameter. -/
theorem framedPointsOn_comp {γ f : ℝ → R3} {σ : ℝ → ℝ} (hγ : Differentiable ℝ γ)
    (hσ : Differentiable ℝ σ) (hpos : ∀ t, 0 < deriv σ t) (hs : Surjective σ) :
    framedPointsOn (γ ∘ σ) (f ∘ σ) univ = framedPointsOn γ f univ := by
  have hd : ∀ t, deriv (γ ∘ σ) t = deriv σ t • deriv γ (σ t) := fun t =>
    ((hγ (σ t)).hasDerivAt.scomp t (hσ t).hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    exact ⟨σ t, mem_univ _, a * deriv σ t, e, b * deriv σ t, mul_pos ha (hpos t), he, by
      simp [hd, smul_smul]⟩
  · rintro ⟨s, -, a, e, b, ha, he, rfl⟩
    obtain ⟨t, rfl⟩ := hs s
    exact ⟨t, mem_univ _, a / deriv σ t, e, b / deriv σ t, div_pos ha (hpos t), he, by
      simp [hd, smul_smul, div_mul_cancel₀ _ (hpos t).ne']⟩

/-- A framed closed curve in a cube that misses the other curves. -/
theorem isCurvesIn_append (hC : IsCubeChart J φ) (hball : φ '' standardBall ⊆ thickening F)
    {γ f : Fin n → ℝ → R3} (h : IsCurvesIn F γ f) (hd : ∀ i t, γ i t ∉ φ '' standardBall)
    {c ν : ℝ → R3} (hc : ContDiff ℝ ∞ c) (hν : ContDiff ℝ ∞ ν) (hc1 : Periodic c 1)
    (hν1 : Periodic ν 1) (hin : ∀ t, c t ∈ standardBall)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t - t' = k)
    (hind : ∀ t, LinearIndependent ℝ ![deriv c t, ν t]) :
    IsCurvesIn F (Fin.append γ fun _ : Fin 1 => φ ∘ c)
      (Fin.append f fun _ t => fderiv ℝ φ (c t) (ν t)) := by
  have hdc : ∀ t, deriv (φ ∘ c) t = fderiv ℝ φ (c t) (deriv c t) := fun t =>
    ((hC.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i i' t t' e => ?_,
    fun i t => ?_⟩, fun i t => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h.1.contDiff i
    | right i => simpa using hC.contDiff.comp hc
  · induction i using Fin.addCases with
    | left i => simpa using h.1.contDiff_field i
    | right i => simpa using ((hC.contDiff.fderiv_right (by simp)).comp hc).clm_apply hν
  · induction i using Fin.addCases with
    | left i => simpa using h.1.periodic i
    | right i => intro t; simp [hc1 t]
  · induction i using Fin.addCases with
    | left i => simpa using h.1.periodic_field i
    | right i => intro t; simp [hc1 t, hν1 t]
  · induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp at e
        obtain ⟨rfl, hk⟩ := h.1.inj i i' t t' e
        exact ⟨rfl, hk⟩
      | right i' =>
        simp at e
        exact absurd (e ▸ mem_image_of_mem φ (hin t')) (hd i t)
    | right i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp at e
        exact absurd (e ▸ mem_image_of_mem φ (hin t)) (hd i' t')
      | right i' =>
        simp at e
        exact ⟨by rw [Subsingleton.elim i i'], hinj t t' (hC.injOn (hin t) (hin t') e)⟩
  · induction i using Fin.addCases with
    | left i => simpa using h.1.indep i t
    | right i =>
      simp only [Fin.append_right]
      rw [hdc, LinearIndependent.pair_iff]
      intro x y e
      rw [← map_smul, ← map_smul, ← map_add] at e
      exact LinearIndependent.pair_iff.1 (hind t) x y (eq_zero_of_fderiv_eq_zero hC (hin t) e)
  · induction i using Fin.addCases with
    | left i => simpa using h.2 i t
    | right i => simpa using hball (mem_image_of_mem φ (hin t))

/-- The framed points of the curves with one more. -/
theorem iUnion_framedPointsOn_append (γ f : Fin n → ℝ → R3) (c ν : ℝ → R3) :
    (⋃ j, framedPointsOn (Fin.append γ (fun _ : Fin 1 => c) j) (Fin.append f (fun _ => ν) j) univ) =
      (⋃ j, framedPointsOn (γ j) (f j) univ) ∪ framedPointsOn c ν univ := by
  ext q
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hi⟩
    | right i => exact Or.inr (by simpa using hi)
  · rintro (⟨i, hi⟩ | hq)
    · exact ⟨Fin.castAdd 1 i, by simpa using hi⟩
    · exact ⟨Fin.natAdd n 0, by simpa using hq⟩

/-- The cube does not meet a link that shows nothing in it. -/
theorem inter_eq_empty_of_showsPicture {T : FramedCurves} (h : ShowsPicture φ ∅ T) :
    T.points ∩ Prod.fst ⁻¹' (φ '' standardBall) = ∅ := by
  simpa [ShowsPicture] using h

/-- A framed closed curve in a cube that misses a link is moved in a family. -/
theorem IsSkeinValue.exists_append (hΦ : IsSkeinValue part a z Φ)
    (hφ : IsChartIn (thickening F) φ) {T : ClosedLink F} (hT : ShowsPicture φ ∅ T)
    {C W : ℝ → ℝ → R3} (hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2)
    (hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2) (hC1 : ∀ u, Periodic (C u) 1)
    (hW1 : ∀ u, Periodic (W u) 1) (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, C u t ∈ standardBall)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', C u t = C u t' → ∃ k : ℤ, t - t' = k)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![deriv (C u) t, W u t]) :
    ∃ L L' : ClosedLink F, Φ L = Φ L' ∧
      L.1.points = T.1.points ∪ pushPoints φ '' framedPointsOn (C 0) (W 0) univ ∧
      L'.1.points = T.1.points ∪ pushPoints φ '' framedPointsOn (C 1) (W 1) univ := by
  obtain ⟨J, hJ⟩ := exists_isCubeChart hφ.1
  obtain ⟨n, γ, f, hγ, hpts⟩ := exists_isCurvesIn T
  have hmiss : ∀ i t, γ i t ∉ φ '' standardBall := fun i t h =>
    (eq_empty_iff_forall_notMem.1 (inter_eq_empty_of_showsPicture hT)) (γ i t, deriv (γ i) t, f i t)
      ⟨hpts ▸ mem_iUnion.2 ⟨i, t, mem_univ _, 1, 1, 0, one_pos, one_pos, by simp⟩, h⟩
  have hslice : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (u, t) := fun u =>
    contDiff_const.prodMk contDiff_id
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsCurvesIn F (Fin.append γ fun _ : Fin 1 => φ ∘ C u)
      (Fin.append f fun _ t => fderiv ℝ φ (C u t) (W u t)) := fun u hu =>
    isCurvesIn_append hJ hφ.2 hγ hmiss (hC.comp (hslice u)) (hW.comp (hslice u)) (hC1 u) (hW1 u)
      (hin u hu) (hinj u hu) (hind u hu)
  have hLpts : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), (closedCurves (Fin.append γ fun _ : Fin 1 => φ ∘ C u)
      (Fin.append f fun _ t => fderiv ℝ φ (C u t) (W u t))).points = T.1.points ∪
      pushPoints φ '' framedPointsOn (C u) (W u) univ := fun u hu => by
    have hCu : Differentiable ℝ (C u) := (hC.comp (hslice u)).differentiable (by simp)
    rw [points_closedCurves, iUnion_framedPointsOn_append, hpts,
      AnnulusLoop.image_pushPoints_framedPointsOn hCu
        fun t _ => hJ.contDiff.differentiable (by simp) _]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨_, (hfam 0 h0).isSurfaceTangle⟩, ⟨_, (hfam 1 h1).isSurfaceTangle⟩, ?_, hLpts 0 h0,
    hLpts 1 h1⟩
  refine hΦ.eq_of_mk (curveClass_eq_of_family (hfam 0 h0) (hfam 1 h1)
    (fun u => Fin.append γ fun _ : Fin 1 => φ ∘ C u)
    (fun u => Fin.append f fun _ t => fderiv ℝ φ (C u t) (W u t)) (fun i => ?_) (fun i => ?_) hfam
    rfl rfl rfl rfl)
  · induction i using Fin.addCases with
    | left i => simpa [comp_def] using (hγ.1.contDiff i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    | right i => simpa [comp_def] using hJ.contDiff.comp hC
  · induction i using Fin.addCases with
    | left i => simpa [comp_def] using (hγ.1.contDiff_field i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    | right i => simpa using ((hJ.contDiff.fderiv_right (by simp)).comp hC).clm_apply hW

/-! ### The loop -/

section Loop

variable {c : ℝ → R3} {ϑ : ℝ → ℝ} {e : ℝ}

/-- The loop on its way to the unit circle. -/
def loopPath (c : ℝ → R3) (ϑ : ℝ → ℝ) (u t : ℝ) : R3 :=
  (1 - u) • c t + u • vec (Real.cos (ϑ t)) (Real.sin (ϑ t)) 0

/-- The unit field along the loop at the angle `α` from the vertical, turned outwards. -/
def loopField (ϑ : ℝ → ℝ) (α t : ℝ) : R3 :=
  vec (Real.sin α * Real.cos (ϑ t)) (Real.sin α * Real.sin (ϑ t)) (Real.cos α)

/-- The loop keeps its angle on the way. -/
theorem exists_loopPath_eq
    (hcϑ : ∀ t, ∃ r > 0, c t 0 = r * Real.cos (ϑ t) ∧ c t 1 = r * Real.sin (ϑ t)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : ∃ r > 0, loopPath c ϑ u t 0 = r * Real.cos (ϑ t) ∧
      loopPath c ϑ u t 1 = r * Real.sin (ϑ t) := by
  obtain ⟨r, hr, h0, h1⟩ := hcϑ t
  refine ⟨(1 - u) * r + u, ?_, ?_, ?_⟩
  · rcases hu.1.eq_or_lt with h | h
    · subst h; simpa using hr
    · nlinarith [hu.2, mul_nonneg (sub_nonneg.2 hu.2) hr.le]
  · simp [loopPath, h0]; ring
  · simp [loopPath, h1]; ring

/-- The loop stays in the cube on the way. -/
theorem loopPath_mem (hc2 : ∀ t k, |c t k| ≤ 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    loopPath c ϑ u t ∈ standardBall := fun k => by
  have h1 := hc2 t k
  have h2 : |vec (Real.cos (ϑ t)) (Real.sin (ϑ t)) 0 k| ≤ 1 := by
    fin_cases k
    · simpa using Real.abs_cos_le_one _
    · simpa using Real.abs_sin_le_one _
    · simp
  have h3 : |loopPath c ϑ u t k| ≤
      (1 - u) * |c t k| + u * |vec (Real.cos (ϑ t)) (Real.sin (ϑ t)) 0 k| := by
    refine (abs_add_le _ _).trans_eq ?_
    simp [abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.2 hu.2)]
  nlinarith [hu.1, hu.2]

/-- The loop stays embedded on the way. -/
theorem exists_int_of_loopPath_eq (he : |e| = 1) (hϑ : ContDiff ℝ ∞ ϑ)
    (hϑe : ∀ t, 0 < e * deriv ϑ t) (hϑ1 : ∀ t, ϑ (t + 1) = ϑ t + e * (2 * Real.pi))
    (hcϑ : ∀ t, ∃ r > 0, c t 0 = r * Real.cos (ϑ t) ∧ c t 1 = r * Real.sin (ϑ t)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (t t' : ℝ) (h : loopPath c ϑ u t = loopPath c ϑ u t') :
    ∃ k : ℤ, t - t' = k := by
  have hee : e * e = 1 := by
    rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> norm_num
  have hσ1 : ∀ (m : ℤ) t, e * ϑ (t + m) = e * ϑ t + m * (2 * Real.pi) := fun m t => by
    have hp : Periodic (fun t => e * ϑ t - t * (2 * Real.pi)) 1 := fun t => by
      show e * ϑ (t + 1) - (t + 1) * (2 * Real.pi) = _
      rw [hϑ1]
      linear_combination 2 * Real.pi * hee
    have := (hp.int_mul m) t
    simp only [mul_one] at this
    linear_combination this
  have hσmono : StrictMono fun t => e * ϑ t := strictMono_of_deriv_pos fun t => by
    rw [deriv_const_mul _ (hϑ.differentiable (by simp) t)]
    exact hϑe t
  obtain ⟨r, hr, h0, h1⟩ := exists_loopPath_eq hcϑ hu t
  obtain ⟨r', hr', h0', h1'⟩ := exists_loopPath_eq hcϑ hu t'
  rw [h] at h0 h1
  have e0 := h0.symm.trans h0'
  have e1 := h1.symm.trans h1'
  obtain rfl : r = r' := by
    have : r ^ 2 = r' ^ 2 := by
      linear_combination (r * Real.cos (ϑ t) + r' * Real.cos (ϑ t')) * e0 +
        (r * Real.sin (ϑ t) + r' * Real.sin (ϑ t')) * e1 -
        r ^ 2 * Real.sin_sq_add_cos_sq (ϑ t) + r' ^ 2 * Real.sin_sq_add_cos_sq (ϑ t')
    exact (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 this
  have hang : ((ϑ t : ℝ) : Real.Angle) = ((ϑ t' : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' e0) (mul_left_cancel₀ hr.ne' e1)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e * k = m := by
    rcases (abs_eq zero_le_one).1 he with rfl | rfl
    · exact ⟨k, by simp⟩
    · exact ⟨-k, by simp⟩
  refine ⟨m, ?_⟩
  have h2 : e * ϑ t = e * ϑ (t' + m) := by
    rw [hσ1]
    linear_combination e * hk + 2 * Real.pi * hm
  linarith [hσmono.injective h2]

/-- The field stays transverse to the loop on the way. -/
theorem indep_loop (hc : ContDiff ℝ ∞ c) (hϑ : ContDiff ℝ ∞ ϑ) (hϑe : ∀ t, deriv ϑ t ≠ 0)
    (hcϑ : ∀ t, ∃ r > 0, c t 0 = r * Real.cos (ϑ t) ∧ c t 1 = r * Real.sin (ϑ t)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (α t : ℝ) :
    LinearIndependent ℝ ![deriv (loopPath c ϑ u) t, loopField ϑ α t] := by
  have hdϑ := (hϑ.differentiable (by simp) t).hasDerivAt
  have hd : HasDerivAt (loopPath c ϑ u) (deriv (loopPath c ϑ u) t) t := by
    refine DifferentiableAt.hasDerivAt ?_
    exact ((hc.differentiable (by simp) t).const_smul (1 - u)).add
      ((Knot.BallCurve.hasDerivAt_vec hdϑ.cos hdϑ.sin
        (hasDerivAt_const t (0 : ℝ))).differentiableAt.const_smul u)
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => loopPath c ϑ u s k) (deriv (loopPath c ϑ u) t k) t :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
  obtain ⟨r, hr, h0, h1⟩ := exists_loopPath_eq hcϑ hu t
  have hz : HasDerivAt (fun s => loopPath c ϑ u s 0 * Real.sin (ϑ s) -
      loopPath c ϑ u s 1 * Real.cos (ϑ s)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    obtain ⟨r, -, h0, h1⟩ := exists_loopPath_eq hcϑ hu s
    simp only [h0, h1]
    ring
  have he := (((hk 0).mul hdϑ.sin).sub ((hk 1).mul hdϑ.cos)).unique hz
  have hsc := Real.sin_sq_add_cos_sq (ϑ t)
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have e0 := congrArg (fun p : R3 => p 0) hxy
  have e1 := congrArg (fun p : R3 => p 1) hxy
  have e2 := congrArg (fun p : R3 => p 2) hxy
  simp [loopField] at e0 e1 e2
  have hx : x = 0 := by
    have h2 : x * (deriv ϑ t * r) = 0 := by
      linear_combination Real.cos (ϑ t) * e1 - Real.sin (ϑ t) * e0 + x * he -
        x * deriv ϑ t * (Real.cos (ϑ t) * h0 + Real.sin (ϑ t) * h1) - x * deriv ϑ t * r * hsc
    exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero (hϑe t) hr.ne')
  refine ⟨hx, ?_⟩
  subst hx
  have ha := Real.sin_sq_add_cos_sq α
  have hy : y ^ 2 = 0 := by
    simp only [zero_mul, zero_add] at e0 e1 e2
    have h3 : y * Real.sin α = 0 := by
      linear_combination Real.cos (ϑ t) * e0 + Real.sin (ϑ t) * e1 - y * Real.sin α * hsc
    linear_combination y * Real.sin α * h3 + y * Real.cos α * e2 - y ^ 2 * ha
  exact pow_eq_zero_iff (two_ne_zero) |>.1 hy

end Loop

/-- The half turn about the first axis for `e = -1`, and the identity for `e = 1`. -/
def axisTurn (e : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => vec (p 0) (e * p 1) (e * p 2)
      map_add' := fun p q => by ext k; fin_cases k <;> simp [mul_add]
      map_smul' := fun a p => by ext k; fin_cases k <;> simp [mul_left_comm] }

variable {e : ℝ}

theorem axisTurn_apply (p : R3) : axisTurn e p = vec (p 0) (e * p 1) (e * p 2) :=
  rfl

theorem axisTurn_image_standardBall (he : |e| = 1) : axisTurn e '' standardBall = standardBall := by
  have h : ∀ p ∈ standardBall, axisTurn e p ∈ standardBall := fun p hp k => by
    have := hp k
    fin_cases k <;> simpa [axisTurn_apply, abs_mul, he] using this
  refine Subset.antisymm (image_subset_iff.2 h) fun p hp => ⟨axisTurn e p, h p hp, ?_⟩
  have hee : e * e = 1 := by
    rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> norm_num
  ext k
  fin_cases k <;> simp [axisTurn_apply, ← mul_assoc, hee]

/-- A cube stays one after the half turn. -/
theorem isChartIn_comp_axisTurn (he : |e| = 1) {U : Set R3} (hφ : IsChartIn U φ) :
    IsChartIn U fun p => φ (axisTurn e p) := by
  have hee : e * e = 1 := by
    rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> norm_num
  refine ⟨hφ.1.comp_euclidean ⟨(axisTurn e).contDiff.contMDiff, fun x => ?_, fun p _ q _ h => ?_⟩
    (axisTurn_image_standardBall he).subset, ?_⟩
  · rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, (axisTurn e).fderiv,
      Module.Basis.det_apply]
    simp [Matrix.det_fin_three, Module.Basis.toMatrix_apply, axisTurn_apply, hee]
  · have h' := congrArg (axisTurn e) h
    have hi : ∀ p, axisTurn e (axisTurn e p) = p := fun p => by
      ext k
      fin_cases k <;> simp [axisTurn_apply, ← mul_assoc, hee]
    rwa [hi, hi] at h'
  · rw [show (fun p => φ (axisTurn e p)) = φ ∘ axisTurn e from rfl, image_comp,
      axisTurn_image_standardBall he]
    exact hφ.2

/-- **The circle relation** for a closed curve in a cube that runs once round the vertical axis. -/
theorem IsSkeinValue.smul_eq_of_loop (hΦ : IsSkeinValue part a z Φ) {φ : R3 → R3}
    (hφ : IsChartIn (thickening F) φ) {T T' : ClosedLink F} {c : ℝ → R3} {ϑ : ℝ → ℝ} {e : ℝ}
    (hc : ContDiff ℝ ∞ c) (hc1 : Periodic c 1) (hc2 : ∀ t k, |c t k| ≤ 2)
    (hϑ : ContDiff ℝ ∞ ϑ) (he : |e| = 1) (hϑe : ∀ t, 0 < e * deriv ϑ t)
    (hϑ1 : ∀ t, ϑ (t + 1) = ϑ t + e * (2 * Real.pi))
    (hcϑ : ∀ t, shadow (c t) ≠ 0 ∧ shadow (c t) = ‖shadow (c t)‖ * Complex.exp (ϑ t * Complex.I))
    (hT : ShowsPicture φ ∅ T) (hT' : ShowsPicture φ (framedPointsOn c (fun _ => vertical) univ) T')
    (ha : AgreeOff φ T T') :
    z • Φ T' = ((a (part (φ 0)) : R) - ((a (part (φ 0)))⁻¹ : Rˣ)) • Φ T := by
  have hcϑ' : ∀ t, ∃ r > 0, c t 0 = r * Real.cos (ϑ t) ∧ c t 1 = r * Real.sin (ϑ t) := fun t => by
    obtain ⟨h0, h⟩ := hcϑ t
    refine ⟨‖shadow (c t)‖, norm_pos_iff.2 h0, ?_, ?_⟩
    · simpa [shadow, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h
    · simpa [shadow, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h
  obtain ⟨β, hβ0, hβ⟩ : ∃ β : ℝ, Real.sin β = 0 ∧ Real.cos β = e := by
    rcases (abs_eq zero_le_one).1 he with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨Real.pi, by simp, by simp⟩
  have hcs : ∀ t, Real.cos (ϑ (t + 1)) = Real.cos (ϑ t) ∧
      Real.sin (ϑ (t + 1)) = Real.sin (ϑ t) := fun t => by
    rw [hϑ1]
    rcases (abs_eq zero_le_one).1 he with rfl | rfl
    · simp
    · simp [← sub_eq_add_neg]
  have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * β := contDiff_fst.mul contDiff_const
  obtain ⟨L, L', hL, hL0, hL1⟩ := hΦ.exists_append hφ hT (C := loopPath c ϑ)
    (W := fun u => loopField ϑ (u * β))
    (((contDiff_const.sub contDiff_fst).smul (hc.comp contDiff_snd)).add
      (contDiff_fst.smul (Knot.BallCurve.contDiff_vec
        (Real.contDiff_cos.comp (hϑ.comp contDiff_snd))
        (Real.contDiff_sin.comp (hϑ.comp contDiff_snd)) contDiff_const)))
    (Knot.BallCurve.contDiff_vec
      ((Real.contDiff_sin.comp hα).mul (Real.contDiff_cos.comp (hϑ.comp contDiff_snd)))
      ((Real.contDiff_sin.comp hα).mul (Real.contDiff_sin.comp (hϑ.comp contDiff_snd)))
      (Real.contDiff_cos.comp hα))
    (fun u t => by simp only [loopPath, hc1 t, hcs t]) (fun u t => by simp only [loopField, hcs t])
    (fun u hu => loopPath_mem hc2 hu) (fun u hu => exists_int_of_loopPath_eq he hϑ hϑe hϑ1 hcϑ' hu)
    fun u hu => indep_loop hc hϑ (fun t h => by simpa [h] using hϑe t) hcϑ' hu _
  have hTK := inter_eq_empty_of_showsPicture hT
  have hout : T.1.points \ Prod.fst ⁻¹' (φ '' standardBall) = T.1.points :=
    sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 hTK)
  have hsub : ∀ {c ν : ℝ → R3}, (∀ t, c t ∈ standardBall) →
      framedPointsOn c ν univ ⊆ Prod.fst ⁻¹' standardBall := by
    rintro c ν h _ ⟨t, -, a, e, b, -, -, rfl⟩
    exact h t
  have hTL : Φ T' = Φ L := by
    refine hΦ.eq_of_mk (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
    have h0 : loopPath c ϑ 0 = c := funext fun t => by simp [loopPath]
    have h1 : loopField ϑ (0 * β) = fun _ => vertical := funext fun t => by
      ext k
      fin_cases k <;> simp [loopField, vertical]
    have h2 := inter_eq_left.2 (hsub (c := c) (ν := fun _ => vertical) fun t k =>
      (hc2 t k).trans (by norm_num))
    rw [hL0, h0, h1, ← inter_union_sdiff T'.1.points (Prod.fst ⁻¹' (φ '' standardBall)),
      show T'.1.points ∩ _ = _ from hT', ← show T.1.points \ _ = _ from ha, hout, h2, union_comm]
    rfl
  have hφc := hφ.1.contDiff
  have hH := isChartIn_comp_axisTurn he hφ
  have himg : (fun p => φ (axisTurn e p)) '' standardBall = φ '' standardBall := by
    rw [show (fun p => φ (axisTurn e p)) = φ ∘ axisTurn e from rfl, image_comp,
      axisTurn_image_standardBall he]
  have hin := inter_eq_left.2 (image_subset_iff.2 fun q hq => mem_image_of_mem φ
    (hsub (fun t => loopPath_mem (ϑ := ϑ) hc2 ⟨zero_le_one, le_rfl⟩ t) hq) :
      pushPoints φ '' framedPointsOn (loopPath c ϑ 1) (loopField ϑ (1 * β)) univ ⊆
        Prod.fst ⁻¹' (φ '' standardBall))
  have h := hΦ.circle _ T L' hH (by simp [ShowsPicture, himg, hTK]) ?_ ?_
  · rw [hTL, hL]
    simpa using h
  · have hu : ∀ t, Knot.unknot 0 t = vec (Real.cos t) (Real.sin t) 0 := fun t => by
      ext k
      fin_cases k <;> simp <;> rfl
    have hu' : Differentiable ℝ (Knot.unknot.toFun 0) := by
      rw [show Knot.unknot.toFun 0 = _ from funext hu]
      exact fun t => (Knot.BallCurve.hasDerivAt_vec (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
        (hasDerivAt_const t (0 : ℝ))).differentiableAt
    have hσ : Differentiable ℝ fun t => e * ϑ t := (hϑ.differentiable (by simp)).const_mul e
    have h1 : loopPath c ϑ 1 = (axisTurn e ∘ Knot.unknot 0) ∘ fun t => e * ϑ t := by
      funext t
      rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> ext k <;> fin_cases k <;>
        simp [loopPath, axisTurn_apply, hu]
    have h2 : loopField ϑ (1 * β) =
        (fun t => fderiv ℝ (axisTurn e) (Knot.unknot 0 t) vertical) ∘ fun t => e * ϑ t := by
      funext t
      ext k
      fin_cases k <;> simp [loopField, axisTurn_apply, vertical, hβ0, hβ]
    have h3 := inter_eq_left.2 (hsub (c := Knot.unknot 0) (ν := fun _ => vertical) fun t k => by
      rw [hu]
      fin_cases k
      · simpa using (Real.abs_cos_le_one t).trans (by norm_num)
      · simpa using (Real.abs_sin_le_one t).trans (by norm_num)
      · simp)
    have hpos : ∀ t, 0 < deriv (fun t => e * ϑ t) t := fun t => by
      rw [deriv_const_mul _ (hϑ.differentiable (by simp) t)]
      exact hϑe t
    have hsurj : Surjective fun t => e * ϑ t := fun y => by
      have hee : e * e = 1 := by
        rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> norm_num
      obtain ⟨t, ht⟩ := Writhe.surjective_of_period (θ := fun t => e * ϑ t / (2 * Real.pi))
        (hσ.continuous.div_const _) (fun t => by
          rw [hϑ1]
          field_simp
          linear_combination 2 * Real.pi * hee) (y / (2 * Real.pi))
      exact ⟨t, (div_left_inj' Real.two_pi_pos.ne').1 ht⟩
    rw [ShowsPicture, himg, hL1, union_inter_distrib_right, hTK, empty_union, hin, h1, h2,
      framedPointsOn_comp ((axisTurn e).differentiable.comp hu') hσ hpos hsurj,
      ← AnnulusLoop.image_pushPoints_framedPointsOn hu' fun t _ => (axisTurn e).differentiableAt,
      trivialCircle, h3, image_image]
    refine image_congr fun q _ => ?_
    exact (pushPoints_comp (hφc.differentiable (by simp) _) (axisTurn e).differentiableAt).symm
  · rw [AgreeOff, himg, hL1, union_sdiff_distrib, hout, sdiff_eq_empty.2 (inter_eq_left.1 hin),
      union_empty]

end BareCurves
