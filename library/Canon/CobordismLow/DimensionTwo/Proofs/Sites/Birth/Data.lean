import Canon.CobordismLow.DimensionTwo.Proofs.Framed.BoxData
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepConditions
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Form
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchCritical

/-!
# The critical data of a part with a fold form

At a critical point of a part with times `(X, μ X + ε Y ^ 2)` the data in a frame are read on the
coordinates of its two vectors: the Hessian is that of `μ'' X ^ 2 / 2 + ε Y ^ 2`, the cubic term
is `μ''' X ^ 3` and the differential of the first time is `X`.  So an aligned fold with positive
third derivative has the data of the step of its births, with the slope asked at these, and those
of the earlier step away from births.

## Main definitions

* `CobordismLow.Sites.IsFoldData`: the data of a critical point of a fold.

## Main results

* `CobordismLow.Sites.hasFDerivAt_foldFunction`, `fderiv_fderiv_foldFunction`,
  `iteratedDeriv_three_foldFunction`: the derivatives of a fold in linear coordinates.
* `CobordismLow.Sites.IsPatchOf.fold_criticalData`: critical points of a fold have these data.
* `CobordismLow.Sites.IsFoldData.birthStep`, `secondStep`: aligned data are allowed at the steps.
* `CobordismLow.Sites.IsBirthForm.isCriticalIn`: so are the critical points in a birth form.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

/-- The data of a critical point of a fold with second and third derivatives `c` and `κ` of the
critical values, in a frame with coordinates `M`, with the label `a`. -/
structure IsFoldData (ε c κ : ℝ) (M : Fin 2 → Fin 2 → ℝ) (a : ℝ × ℝ) (J : CriticalData) : Prop where
  /-- The Hessian. -/
  hessian : HasFoldHessian ε c M J
  /-- The cubic term. -/
  cubic : ∀ v, J.cubic v = κ * (v.1 * M 0 0 + v.2 * M 1 0) ^ 3
  /-- The differential of the first time. -/
  slope : ∀ v, J.slope v = v.1 * M 0 0 + v.2 * M 1 0
  /-- The label. -/
  label : J.label = a

namespace IsFoldData

variable {ε c κ : ℝ} {M : Fin 2 → Fin 2 → ℝ} {a : ℝ × ℝ} {J : CriticalData}
  (hJ : IsFoldData ε c κ M a J)
include hJ

/-- The differential of the first time on the vector orthogonal to the second one. -/
theorem normalSlope_eq : J.normalSlope = 2 * ε * M 1 1 * frameDet M := by
  rw [← hJ.hessian.normalVector_fst, CriticalData.normalSlope, CriticalData.slopeX,
    CriticalData.slopeV, CriticalData.normalVector, hJ.slope, hJ.slope]
  ring

/-- The Hessian on the kernel of the differential of the first time. -/
theorem slopeForm_eq : J.slopeForm = 2 * ε * frameDet M ^ 2 := by
  rw [CriticalData.slopeForm, CriticalData.slopeX, CriticalData.slopeV, CriticalData.hessVV,
    CriticalData.hessXV, CriticalData.hessXX, hJ.hessian, hJ.hessian, hJ.hessian, hJ.slope,
    hJ.slope, frameDet]
  ring

end IsFoldData

variable {c κ : ℝ} {M : Fin 2 → Fin 2 → ℝ} {a : ℝ × ℝ} {J : CriticalData}

/-- Away from births an aligned fold of sign one has a minimum or a saddle. -/
theorem IsFoldData.isMinimum_or_isSaddle (h : IsAligned 1 c M a) (hJ : IsFoldData 1 c κ M a J)
    (hc : c ≠ 0) : J.IsMinimum ∨ J.IsSaddle :=
  hc.lt_or_gt.elim (fun hc ↦ Or.inr (h.isSaddle hJ.label hJ.hessian hc))
    fun hc ↦ Or.inl (h.isMinimum hJ.hessian hc)

/-- Away from births an aligned fold of sign minus one has a saddle or a maximum. -/
theorem IsFoldData.isSaddle_or_isMaximum (h : IsAligned (-1) c M a)
    (hJ : IsFoldData (-1) c κ M a J) (hc : c ≠ 0) : J.IsSaddle ∨ J.IsMaximum :=
  hc.lt_or_gt.elim (fun hc ↦ Or.inr (h.isMaximum hJ.label hJ.hessian hc))
    fun hc ↦ Or.inl (h.isSaddle_neg hJ.label hJ.hessian hc)

/-- An aligned fold of sign one has the data of the step of births of indices zero and one, with
a cone slope at the births. -/
theorem IsFoldData.birthStep (h : IsAligned 1 c M a) (hκ : 0 < κ)
    (hJ : IsFoldData 1 c κ M a J) :
    (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsBirthStepSlope := by
  have hd := h.1
  constructor
  · rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inr (Or.inr (h.isBirthZeroOne hJ.label hκ (fun v _ ↦ hJ.cubic v) hJ.hessian))
    · exact (hJ.isMinimum_or_isSaddle h hc).imp_right Or.inl
  intro hb
  have hc : c = 0 := by
    have h₀ := hb.1
    rw [hJ.hessian.det_eq] at h₀
    simpa [hd] using h₀
  subst hc
  obtain ⟨hX, -⟩ := h.cone
  refine ⟨by rw [hJ.slopeForm_eq]; positivity, ?_⟩
  rcases eq_or_ne (M 1 1) 0 with h1 | h1
  · have h0 : M 1 0 ≠ 0 := fun h0 ↦ hd (by simp [frameDet, h0, h1])
    refine Or.inl ⟨by rw [hJ.hessian.hessVV, h1]; simp, ?_⟩
    rw [hJ.label, CriticalData.slopeV, hJ.slope, ← label_snd hd a, h1,
      show (labelX M a * M 1 0 + labelY M a * 0) * (0 * M 0 0 + 1 * M 1 0) =
        labelX M a * M 1 0 ^ 2 by ring]
    positivity
  · refine Or.inr ⟨by rw [hJ.hessian.hessVV]; simp; positivity, ?_⟩
    rw [hJ.hessian.normalLabel_eq hd hJ.label, hJ.normalSlope_eq,
      show frameDet M * (2 * 1 * M 1 1 * labelX M a - 0 * M 1 0 * labelY M a) *
        (2 * 1 * M 1 1 * frameDet M) = 4 * labelX M a * (M 1 1 * frameDet M) ^ 2 by ring]
    positivity

/-- An aligned fold of sign minus one has framed data, with a fold slope at the births. -/
theorem IsFoldData.secondStep (h : IsAligned (-1) c M a) (hκ : 0 < κ)
    (hJ : IsFoldData (-1) c κ M a J) : J.IsFramed ∧ J.IsSecondStepSlope := by
  have hd := h.1
  constructor
  · rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (h.isBirthOneTwo hJ.label hκ (fun v _ ↦ hJ.cubic v) hJ.hessian))))
    · exact Or.inr ((hJ.isSaddle_or_isMaximum h hc).imp_right Or.inl)
  intro hb
  have hc : c = 0 := by
    have h₀ := hb.1
    rw [hJ.hessian.det_eq] at h₀
    simpa [hd] using h₀
  subst hc
  obtain ⟨hM, -, -, hpos⟩ := h.negative
  simp only [zero_mul, zero_div, mul_zero, add_zero] at hpos
  rw [CriticalData.IsFoldSlope, hJ.hessian.normalLabel_eq hd hJ.label, hJ.normalSlope_eq,
    show frameDet M * (2 * (-1) * M 1 1 * labelX M a - 0 * M 1 0 * labelY M a) *
      (2 * (-1) * M 1 1 * frameDet M) = 4 * labelX M a * (M 1 1 * frameDet M) ^ 2 by ring]
  positivity

section FoldFunction

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (A B : ℝ × ℝ →L[ℝ] ℝ) (x y ε : ℝ)
include hf

/-- The derivatives of the derivatives of a smooth function of one variable. -/
private theorem hasDerivAt_iteratedDeriv (i : ℕ) (z : ℝ) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f z) z := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv i (WithTop.coe_lt_coe.2
    (WithTop.coe_lt_top i))) z).hasDerivAt

/-- The differential of a fold function in linear coordinates. -/
theorem hasFDerivAt_foldFunction (ξ : ℝ × ℝ) :
    HasFDerivAt (fun ξ ↦ f (x + A ξ) + ε * (y + B ξ) ^ 2)
      (iteratedDeriv 1 f (x + A ξ) • A + (2 * ε * (y + B ξ)) • B) ξ := by
  have h₁ := (hasDerivAt_iteratedDeriv hf 0 (x + A ξ)).comp_hasFDerivAt ξ
    (A.hasFDerivAt.const_add x)
  have h₂ := (((B.hasFDerivAt (x := ξ)).const_add y).pow 2).const_mul ε
  simp only [iteratedDeriv_zero] at h₁
  refine (h₁.add h₂).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp
  ring

/-- The Hessian of a fold function at the origin. -/
theorem fderiv_fderiv_foldFunction (v w : ℝ × ℝ) :
    fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ f (x + A η) + ε * (y + B η) ^ 2) ξ w) 0 v =
      iteratedDeriv 2 f x * A v * A w + 2 * ε * B v * B w := by
  have h₁ := ((hasDerivAt_iteratedDeriv hf 1 (x + A 0)).comp_hasFDerivAt (0 : ℝ × ℝ)
    (A.hasFDerivAt.const_add x)).mul_const (A w)
  have h₂ := (((B.hasFDerivAt (x := (0 : ℝ × ℝ))).const_add y).const_mul (2 * ε)).mul_const (B w)
  have h₃ : HasFDerivAt
      (fun ξ ↦ fderiv ℝ (fun η ↦ f (x + A η) + ε * (y + B η) ^ 2) ξ w) _ 0 :=
    (h₁.add h₂).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ by
      dsimp only
      rw [(hasFDerivAt_foldFunction hf A B x y ε ξ).fderiv]
      simp)
  rw [h₃.fderiv]
  simp
  ring

/-- The third derivative of a fold function on a line through the origin. -/
theorem iteratedDeriv_three_foldFunction (v : ℝ × ℝ) :
    iteratedDeriv 3 (fun r : ℝ ↦ f (x + A (r • v)) + ε * (y + B (r • v)) ^ 2) 0 =
      iteratedDeriv 3 f x * A v ^ 3 := by
  have hl : ∀ z t r : ℝ, HasDerivAt (fun r ↦ z + r * t) t r := fun z t r ↦ by
    simpa using ((hasDerivAt_id r).mul_const t).const_add z
  have d₁ : ∀ r, HasDerivAt (fun r : ℝ ↦ f (x + A (r • v)) + ε * (y + B (r • v)) ^ 2)
      (iteratedDeriv 1 f (x + r * A v) * A v + 2 * ε * B v * (y + r * B v)) r := fun r ↦ by
    have h₁ := (hasDerivAt_iteratedDeriv hf 0 (x + r * A v)).comp r (hl x (A v) r)
    have h₂ := ((hl y (B v) r).pow 2).const_mul ε
    refine ((h₁.add h₂).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    · simp
      ring
    · simp
  have d₂ : ∀ r, HasDerivAt
      (fun r ↦ iteratedDeriv 1 f (x + r * A v) * A v + 2 * ε * B v * (y + r * B v))
      (iteratedDeriv 2 f (x + r * A v) * A v * A v + 2 * ε * B v * B v) r := fun r ↦
    (((hasDerivAt_iteratedDeriv hf 1 _).comp r (hl x (A v) r)).mul_const (A v)).add
      ((hl y (B v) r).const_mul (2 * ε * B v))
  have d₃ := (((hasDerivAt_iteratedDeriv hf 2 (x + 0 * A v)).comp (0 : ℝ)
    (hl x (A v) 0)).mul_const (A v) |>.mul_const (A v)).add_const (2 * ε * B v * B v)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    funext fun r ↦ (d₁ r).deriv, funext fun r ↦ (d₂ r).deriv]
  refine d₃.deriv.trans ?_
  simp
  ring

end FoldFunction

section Patch

variable {m N : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k b} {W : Set (Point 2 b.len)}
  {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex b.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {μ : ℝ × Canon.TopologicalSimplex b.len → ℝ} {ε : ℝ}

/-- **Critical points of a fold.** A frame chart at a point of a fold is critical only on the
fold over a critical value, and then a condition which reads the cubic term only on the kernel
holds for its data when it holds for the data of the fold. -/
theorem IsPatchOf.fold_criticalData (hφ : IsPatchOf σ.family.total W dom φ) (hε : ε ≠ 0)
    (hμ : IsSmoothAlongFibres μ univ)
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ dom)
    {p : σ.family.total} (hp : p.1 = inclPoint N (φ q, q.2))
    (hM : ∀ j, (value σ p).1 j = inclLinear 2 N (fibreDeriv φ q (M j))) (hdet : frameDet M ≠ 0)
    {C : ℝ × ℝ → Ambient 2}
    (hC : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 C)
    (hcrit : fderiv ℝ (fun ξ ↦ (C ξ).2 1) 0 = 0) :
    (q.1 1 = 0 ∧ deriv (fun x ↦ μ (x, q.2)) (q.1 0) = 0) ∧
      ∀ {Q : CriticalData → Prop}, IsKernelDetermined Q →
        (∀ J, IsFoldData ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0))
          (iteratedDeriv 3 (fun x ↦ μ (x, q.2)) (q.1 0)) M (value σ p).2 J → Q J) →
        Q (criticalData C (value σ p).2) := by
  obtain ⟨u, s⟩ := q
  set f : ℝ → ℝ := fun x ↦ μ (x, s)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun x ↦ hμ.1 (x, s) trivial
  -- the chart of the plane of the frame
  set c₀ := planeChart φ (u, s) M with hc₀def
  have hp₁ : p.1.1 = inclLinear 2 N (φ (u, s)) := by rw [hp, inclPoint_eq]
  have hp₂ : p.1.2 = s := by rw [hp, inclPoint_eq]
  have hc₀ : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c₀ := by
    rw [hp₁, hp₂]
    refine isFrameChart_planeChart hφ.smooth hφ.isOpen hq (fun e he ↦ ?_) fun j ↦ (hM j).symm
    have := (hφ.mem_inter he).2
    rwa [inclPoint_eq] at this
  have hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 1) 0 = 0 := ContinuousLinearMap.ext fun w ↦
    (Slices.fderiv_lastTime hc₀ w).trans ((Slices.fderiv_lastTime hC w).symm.trans
      (DFunLike.congr_fun hcrit w))
  -- the two times in this chart
  let A : ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp (frameMap M)
  let B : ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (frameMap M)
  have hA : ∀ v : ℝ × ℝ, A v = v.1 * M 0 0 + v.2 * M 1 0 := fun v ↦ by
    simp [A, frameMap_apply]
  have hB : ∀ v : ℝ × ℝ, B v = v.1 * M 0 1 + v.2 * M 1 1 := fun v ↦ by
    simp [B, frameMap_apply]
  have hev : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), (c₀ ξ).2 0 = u 0 + A ξ ∧
      (c₀ ξ).2 1 = f (u 0 + A ξ) + ε * (u 1 + B ξ) ^ 2 := by
    have hc : ContinuousAt (fun ξ ↦ (u + frameMap M ξ, s)) 0 :=
      (hasFDerivAt_add_frameMap (u, s) M).continuousAt.prodMk continuousAt_const
    filter_upwards [hc.eventually (hφ.isOpen.mem_nhds (by simpa using hq))] with ξ hξ
    exact ht _ hξ
  let G : ℝ × ℝ → ℝ := fun ξ ↦ f (u 0 + A ξ) + ε * (u 1 + B ξ) ^ 2
  let G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun ξ ↦
    iteratedDeriv 1 f (u 0 + A ξ) • A + (2 * ε * (u 1 + B ξ)) • B
  have hG : ∀ ξ, HasFDerivAt G (G' ξ) ξ := hasFDerivAt_foldFunction hf A B (u 0) (u 1) ε
  have hG' : (fun ξ ↦ (c₀ ξ).2 1) =ᶠ[𝓝 0] G := hev.mono fun ξ h ↦ h.2
  have hzero : G' 0 = 0 := by rw [← (hG 0).fderiv, ← hG'.fderiv_eq]; exact hcrit₀
  have hz : u 1 = 0 ∧ iteratedDeriv 1 f (u 0) = 0 := by
    have h₀ : iteratedDeriv 1 f (u 0) * M 0 0 + 2 * ε * u 1 * M 0 1 = 0 := by
      simpa [G', hA, hB] using DFunLike.congr_fun hzero ((1 : ℝ), (0 : ℝ))
    have h₁ : iteratedDeriv 1 f (u 0) * M 1 0 + 2 * ε * u 1 * M 1 1 = 0 := by
      simpa [G', hA, hB] using DFunLike.congr_fun hzero ((0 : ℝ), (1 : ℝ))
    have e₀ : iteratedDeriv 1 f (u 0) * frameDet M = 0 := by
      rw [frameDet]; linear_combination M 1 1 * h₀ - M 0 1 * h₁
    have e₁ : 2 * ε * u 1 * frameDet M = 0 := by
      rw [frameDet]; linear_combination M 0 0 * h₁ - M 1 0 * h₀
    exact ⟨by simpa [hε, hdet] using e₁, by simpa [hdet] using e₀⟩
  refine ⟨⟨hz.1, by rw [← iteratedDeriv_one]; exact hz.2⟩, fun {Q} hQ hJ ↦ ?_⟩
  refine (criticalData_congr hQ p hC hc₀ hcrit).2 (hJ _ ⟨fun v w ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, rfl⟩)
  · have e : (fun ξ ↦ fderiv ℝ (fun η ↦ (c₀ η).2 1) ξ w) =ᶠ[𝓝 0] fun ξ ↦ fderiv ℝ G ξ w :=
      (hG'.fderiv (𝕜 := ℝ)).mono fun ξ hξ ↦ DFunLike.congr_fun hξ w
    show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c₀ η).2 1) ξ w) 0 v = _
    rw [e.fderiv_eq, fderiv_fderiv_foldFunction hf A B (u 0) (u 1) ε v w]
    simp [hA, hB]
  · have hline : Tendsto (fun r : ℝ ↦ r • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ v)
    show iteratedDeriv 3 (fun r : ℝ ↦ (c₀ (r • v)).2 1) 0 = _
    refine ((hG'.comp_tendsto hline).iteratedDeriv_eq 3).trans ?_
    refine (iteratedDeriv_three_foldFunction hf A B (u 0) (u 1) ε v).trans ?_
    simp [hA]
  · show fderiv ℝ (fun ξ ↦ (c₀ ξ).2 0) 0 v = _
    rw [Filter.EventuallyEq.fderiv_eq (hev.mono fun ξ h ↦ h.1 :
      (fun ξ ↦ (c₀ ξ).2 0) =ᶠ[𝓝 0] fun ξ ↦ u 0 + A ξ),
      ((A.hasFDerivAt (x := (0 : ℝ × ℝ))).const_add (u 0)).fderiv, hA]

/-- Critical points in a part with the form of a birth have the data allowed there. -/
theorem IsBirthForm.isCriticalIn (hW : IsBirthForm ε σ W) {Q : CriticalData → Prop}
    (hQ : IsKernelDetermined Q)
    (hJ : ∀ c κ M a J, IsAligned ε c M a → 0 < κ → IsFoldData ε c κ M a J → Q J)
    {p : σ.family.total} (hp : p.1 ∈ W) : IsCriticalIn Q σ p := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hR, ht, hal⟩ := hW
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨hp, p.2⟩
  obtain ⟨M, hM, hA⟩ := hal q hq (hφ.mem_inter hq).2
  have he : (⟨_, (hφ.mem_inter hq).2⟩ : σ.family.total) = p := Subtype.ext hqp
  rw [he] at hM hA
  intro C hC hcrit
  have hε : ε ≠ 0 := by rcases hA.2 with h | h <;> simp [h.1]
  exact (hφ.fold_criticalData hε hμ ht hq hqp.symm hM hA.1 hC hcrit).2 hQ fun J h ↦
    hJ _ _ _ _ J hA (hR q.2 (q.1 0)) h

end Patch

end CobordismLow.Sites
