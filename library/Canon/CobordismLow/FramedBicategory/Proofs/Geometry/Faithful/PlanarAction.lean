import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BandTurning
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarChart
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarIsotopy
import Canon.Lemmas.CobordismLow.PlanarMoves
import Canon.Lemmas.CobordismLow.PuncturedPlaneTurns

/-!
# The action of planar diffeomorphisms on turnings

A diffeomorphism supported in the planar complement of a cut system changes the turns of a
coframing along paths between the ends of the complement by the difference of a planar change at
the two ends. The degree of an end is one more than the turns along its loop, run so that the
velocity and the radial vector are positive; for the two sides of a band it is one more and one
less than the turns along the core, and the degrees of all ends add up to two.

## Main definitions

* `CobordismLow.CutChart.chartVector`: a vector of the punctured plane in the surface.
* `CobordismLow.CutChart.IsPositive`: a coframing keeps the orientation of the chart.
* `CobordismLow.CutChart.endTurning`: the turns of a coframing along the loop of an end.
* `CobordismLow.CutChart.HasDegree`: the degree of an end.

## Main results

* `CobordismLow.CutChart.exists_planarChange`: the action of a supported diffeomorphism.
* `CobordismLow.CutChart.hasDegree_band`: the degrees of the sides of a band.
* `CobordismLow.CutChart.sum_eq_two`: the sum of the degrees.
-/

open Set Function Filter Bundle Topology Metric Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace CobordismLow

open Canon Canon.AxisPunctures

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The signed area of the images of two vectors of the plane. -/
theorem im_conj_map_mul_map (L : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    (starRingEnd ℂ (L a) * L b).im =
      (starRingEnd ℂ a * b).im * (starRingEnd ℂ (L 1) * L I).im := by
  have h : ∀ z : ℂ, L z = z.re • L 1 + z.im • L I := fun z ↦ by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [h a, h b]
  simp only [mul_im, conj_re, conj_im, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  ring

/-- Maps which agree near a point have the same tangent map there. -/
theorem tangentMap_congr_of_eventuallyEq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → F} {w : TangentBundle I M} (h : f =ᶠ[𝓝 w.proj] g) :
    tangentMap I (𝓡 2) f w = tangentMap I (𝓡 2) g w := by
  obtain ⟨p, v⟩ := w
  refine TotalSpace.ext h.self_of_nhds (heq_of_eq ?_)
  change mfderiv I (𝓡 2) f p v = mfderiv I (𝓡 2) g p v
  rw [h.mfderiv_eq]
  rfl

variable [IsManifold (𝓡 2) ∞ F]

/-- A coframing on the vectors of a band is linear in the vector of the strip. -/
theorem IsCoframing.bandVector_linear {Θ : TangentBundle (𝓡 2) F → ℂ} (hΘ : IsCoframing Θ)
    (e : ℝ × ℝ → F) (p : ℝ × ℝ) (x y : ℝ) :
    Θ (bandVector e (p, (x, y))) =
      x • Θ (bandVector e (p, (1, 0))) + y • Θ (bandVector e (p, (0, 1))) := by
  simp only [bandVector, tangentMap]
  rw [← hΘ.map_smul, ← hΘ.map_smul, ← hΘ.map_add]
  set B := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e p
  congr 2
  exact (congrArg B (show ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) by simp)).trans
    ((B.map_add _ _).trans
      (congrArg₂ (· + ·) (B.map_smul x ((1, 0) : ℝ × ℝ)) (B.map_smul y ((0, 1) : ℝ × ℝ))))

variable {ι : Type} {g n : ℕ} {C : EndCapping F ι} {e : Fin g → ℝ × ℝ → F}

namespace CutChart

variable (M : CutChart C e n) {Θ : TangentBundle (𝓡 2) F → ℂ}

/-- The vector of the surface given by a vector of the plane. -/
def chartVector (z w : ℂ) : TangentBundle (𝓡 2) F :=
  tangentMap 𝓘(ℝ, ℂ) (𝓡 2) M.toFun ⟨z, w⟩

/-- The vectors of the chart vary continuously off the punctures. -/
theorem continuousOn_chartVector :
    ContinuousOn (fun p : ℂ × ℂ ↦ M.chartVector p.1 p.2) (complement n ×ˢ univ) := by
  have h := (M.contMDiffOn_toFun.continuousOn_tangentMapWithin (by simp)
    isOpen_complement.uniqueMDiffOn).comp
      (f := fun p : ℂ × ℂ ↦ (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.continuousOn
      (s := complement n ×ˢ univ) fun p hp ↦ hp.1
  exact h.congr fun p hp ↦ by
    simp only [chartVector, comp_apply, tangentMap, tangentMapWithin,
      mfderivWithin_of_isOpen isOpen_complement hp.1]

/-- The chart has injective differentials off the punctures. -/
theorem chartVector_ne_zero [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) {z w : ℂ}
    (hz : z ∈ complement n) (hw : w ≠ 0) : (M.chartVector z w).2 ≠ 0 := fun h ↦ hw <| by
  have hU := isOpen_coreCompl he
  have hd := mfderiv_comp z (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℂ)) (g := M.invFun) (f := M.toFun)
    ((M.contMDiffOn_invFun.contMDiffAt (hU.mem_nhds (M.mapsTo_toFun hz))).mdifferentiableAt
      (by simp))
    ((M.contMDiffOn_toFun.contMDiffAt (isOpen_complement.mem_nhds hz)).mdifferentiableAt
      (by simp))
  have heq : M.invFun ∘ M.toFun =ᶠ[𝓝 z] id :=
    eventually_of_mem (isOpen_complement.mem_nhds hz) fun y hy ↦ M.leftInvOn hy
  rw [heq.mfderiv_eq, mfderiv_id] at hd
  exact (DFunLike.congr_fun hd w).trans
    ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) M.invFun (M.toFun z)) h).trans (map_zero _))

/-- The coframing read in the chart. -/
def chartCoframe (Θ : TangentBundle (𝓡 2) F → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (Θ (M.chartVector z 1)) + imCLM.smulRight (Θ (M.chartVector z I))

/-- The coframing read in the chart is the coframing on the vectors of the chart. -/
theorem chartCoframe_apply (hΘ : IsCoframing Θ) (z w : ℂ) :
    M.chartCoframe Θ z w = Θ (M.chartVector z w) := by
  set A := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) M.toFun z
  change w.re • Θ ⟨M.toFun z, A (1 : ℂ)⟩ + w.im • Θ ⟨M.toFun z, A I⟩ = Θ ⟨M.toFun z, A w⟩
  rw [← hΘ.map_smul, ← hΘ.map_smul, ← hΘ.map_add]
  congr 3
  exact ((congrArg₂ (· + ·) (A.map_smul w.re (1 : ℂ)) (A.map_smul w.im I)).symm.trans
    (A.map_add _ _).symm).trans
      (congrArg A (show w.re • (1 : ℂ) + w.im • I = w by simp [Complex.real_smul]))

/-- The coframing read in the chart is continuous off the punctures. -/
theorem continuousOn_chartCoframe (hΘ : IsCoframing Θ) :
    ContinuousOn (M.chartCoframe Θ) (complement n) := by
  have h : ∀ w : ℂ, ContinuousOn (fun z ↦ Θ (M.chartVector z w)) (complement n) := fun w ↦
    hΘ.continuous.comp_continuousOn (M.continuousOn_chartVector.comp
      (f := fun z ↦ (z, w)) (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ ⟨hz, trivial⟩)
  exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ reCLM).continuous.comp_continuousOn (h 1)).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM).continuous.comp_continuousOn (h I))

/-- A coframing which keeps the orientation of the chart. -/
def IsPositive (Θ : TangentBundle (𝓡 2) F → ℂ) : Prop :=
  ∀ z ∈ complement n, 0 < (starRingEnd ℂ (Θ (M.chartVector z 1)) * Θ (M.chartVector z I)).im

/-- The point about which the circles of an end run. -/
def endCentre (o : Option (Fin n)) : ℂ :=
  o.elim 0 fun j ↦ (j : ℕ)

/-- The radius in the plane of a circle of an end. -/
def endRadius (o : Option (Fin n)) (r : ℝ) : ℝ :=
  o.elim r⁻¹ fun _ ↦ r

/-- The derivative of the radius in the plane. -/
def endScale (o : Option (Fin n)) (r : ℝ) : ℝ :=
  o.elim (-(r ^ 2)⁻¹) fun _ ↦ 1

/-- The polar coordinates of an end in terms of its centre and radius. -/
theorem endPoint_eq (o : Option (Fin n)) (r t : ℝ) :
    endPoint o r t = endCentre o + endRadius o r * exp ((2 * π * t : ℝ) * I) := by
  cases o <;> simp [endPoint, endCentre, endRadius]

/-- The radius in the plane is positive. -/
theorem endRadius_pos (o : Option (Fin n)) {r : ℝ} (hr : 0 < r) : 0 < endRadius o r := by
  cases o <;> simp [endRadius, hr]

/-- The velocity of the circle of radius `R`. -/
def circleVector (R t : ℝ) : ℂ :=
  (2 * π * R : ℝ) * I * exp ((2 * π * t : ℝ) * I)

/-- The velocity of a circle does not vanish. -/
theorem circleVector_ne_zero {R : ℝ} (hR : 0 < R) (t : ℝ) : circleVector R t ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ I_ne_zero) (exp_ne_zero _)
  exact ofReal_ne_zero.2 (by positivity)

/-- The turns of a coframing along the anticlockwise circle of an end. -/
def circleTurning (Θ : TangentBundle (𝓡 2) F → ℂ) (o : Option (Fin n)) (r : ℝ) : ℝ :=
  winding (fun t ↦ Θ (M.chartVector (endPoint o r t) (circleVector (endRadius o r) t))) 0 1

omit [IsManifold (𝓡 2) ∞ F] in
/-- Small circles round a puncture avoid all punctures. -/
theorem endPoint_mem {r : ℝ} (hr : 0 < r) (hr' : r < M.radius) (l : Option (Fin n)) (t : ℝ) :
    endPoint l r t ∈ complement n :=
  endPoint_mem_complement l hr
    ((mul_le_mul_of_nonneg_right hr'.le (by positivity)).trans M.radius_le) t

/-- The turns along a circle exceed by one those of a horizontal vector. -/
theorem circleTurning_eq [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hΘ : IsCoframing Θ)
    (hpos : M.IsPositive Θ) (o : Option (Fin n)) {r : ℝ} (hr : 0 < r) (hr' : r < M.radius) :
    M.circleTurning Θ o r =
      winding (fun t ↦ M.chartCoframe Θ (endPoint o r t) 1) 0 1 + 1 := by
  have hmem := M.endPoint_mem hr hr' o
  have hz : Continuous fun t ↦ endPoint o r t := by
    simp only [endPoint_eq]; fun_prop
  have hA : Continuous fun t ↦ M.chartCoframe Θ (endPoint o r t) :=
    (M.continuousOn_chartCoframe hΘ).comp_continuous hz hmem
  have hA0 : ∀ (s : ℝ) (w : ℂ), w ≠ 0 → M.chartCoframe Θ (endPoint o r s) w ≠ 0 :=
    fun s w hw ↦ M.chartCoframe_apply hΘ _ w ▸ hΘ.ne_zero (M.chartVector_ne_zero he (hmem s) hw)
  set R := endRadius o r
  have hR : 0 < R := endRadius_pos o hr
  have hv : Continuous (circleVector R) := by unfold circleVector; fun_prop
  have hv0 := circleVector_ne_zero hR
  have hper : endPoint o r 1 = endPoint o r 0 := by simp [endPoint_eq, exp_two_pi_mul_I]
  have hper' : circleVector R 1 = circleVector R 0 := by simp [circleVector, exp_two_pi_mul_I]
  have key := winding_clm_apply_sub (a := 0) (b := 1) (v := fun _ ↦ circleVector R 0)
    (w := circleVector R) hA hA0 hA hA0 rfl rfl
    (by simpa [M.chartCoframe_apply hΘ] using hpos _ (hmem 1))
    continuous_const (fun _ ↦ hv0 0) hv hv0 rfl hper'.symm
  rw [sub_self, zero_add, winding_const (hv0 0), sub_zero] at key
  have h1 : winding (circleVector R) 0 1 = 1 := by
    rw [show circleVector R = fun t : ℝ ↦ ((2 * π * R : ℝ) : ℂ) * I * exp ((2 * π * t : ℝ) * I)
      from rfl, winding_const_mul
        (mul_ne_zero (ofReal_ne_zero.2 (mul_pos Real.two_pi_pos hR).ne') I_ne_zero)
        (by fun_prop) fun t ↦ exp_ne_zero _]
    simpa using winding_exp_int 1
  have h2 : winding (fun t ↦ M.chartCoframe Θ (endPoint o r t) (circleVector R 0)) 0 1 =
      winding (fun t ↦ M.chartCoframe Θ (endPoint o r t) 1) 0 1 := by
    have := winding_eq_of_homotopy_loop (a := 0) (b := 1)
      (H := fun τ t ↦ M.chartCoframe Θ (endPoint o r t) (exp (τ * log (circleVector R 0))))
      ((hA.comp continuous_snd).clm_apply (by fun_prop))
      (fun τ t ↦ hA0 _ _ (exp_ne_zero _)) (fun τ ↦ by simp only [hper]) 1
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, exp_zero, exp_log (hv0 0)] at this
    exact this
  rw [h2, h1] at key
  rw [circleTurning]
  simp only [← M.chartCoframe_apply hΘ]
  linarith

/-- All small circles of an end turn alike. -/
theorem circleTurning_congr [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hΘ : IsCoframing Θ) (hpos : M.IsPositive Θ) (o : Option (Fin n)) {r r' : ℝ} (hr : 0 < r)
    (hr' : r < M.radius) (hs : 0 < r') (hs' : r' < M.radius) :
    M.circleTurning Θ o r' = M.circleTurning Θ o r := by
  set ρ : ℝ → ℝ := fun τ ↦ r + (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) * (r' - r) with hρ
  have hρc : Continuous ρ :=
    continuous_const.add ((continuous_subtype_val.comp continuous_projIcc).mul continuous_const)
  have hρb : ∀ τ, 0 < ρ τ ∧ ρ τ < M.radius := fun τ ↦ by
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one τ).2
    set θ : ℝ := (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ)
    have e : ρ τ = (1 - θ) * r + θ * r' := by simp only [hρ, θ]; ring
    rw [e]
    rcases h0.eq_or_lt with h | h
    · simp [← h, hr, hr']
    · constructor <;> nlinarith
  have hz : Continuous fun p : ℝ × ℝ ↦ endPoint o (ρ p.1) p.2 := by
    have hR : Continuous fun p : ℝ × ℝ ↦ endRadius o (ρ p.1) := by
      cases o
      · exact (hρc.comp continuous_fst).inv₀ fun p ↦ (hρb p.1).1.ne'
      · exact hρc.comp continuous_fst
    simp only [endPoint_eq]
    fun_prop
  have key := winding_eq_of_homotopy_loop (a := 0) (b := 1)
    (H := fun τ t ↦ M.chartCoframe Θ (endPoint o (ρ τ) t) 1)
    (((M.continuousOn_chartCoframe hΘ).comp_continuous hz fun p ↦
      M.endPoint_mem (hρb p.1).1 (hρb p.1).2 o p.2).clm_apply continuous_const)
    (fun τ t ↦ M.chartCoframe_apply hΘ _ 1 ▸ hΘ.ne_zero
      (M.chartVector_ne_zero he (M.endPoint_mem (hρb τ).1 (hρb τ).2 o t) one_ne_zero))
    (fun τ ↦ by simp [endPoint_eq, exp_two_pi_mul_I]) 1
  have e0 : ρ 0 = r := by simp [hρ]
  have e1 : ρ 1 = r' := by simp [hρ]
  simp only [e0, e1] at key
  rw [M.circleTurning_eq he hΘ hpos o hr hr', M.circleTurning_eq he hΘ hpos o hs hs', key]

/-- A path of vectors over the complement of the cores is the image of a path of vectors of the
punctured plane. -/
theorem exists_lift [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    {σ : ℝ → TangentBundle (𝓡 2) F} (hσ : Continuous σ) (hσ0 : ∀ s, (σ s).2 ≠ 0)
    (hσU : ∀ s, (σ s).proj ∈ coreCompl e) :
    ∃ γ v : ℝ → ℂ, Continuous γ ∧ Continuous v ∧ (∀ s, γ s ∈ complement n) ∧ (∀ s, v s ≠ 0) ∧
      (∀ s, γ s = M.invFun (σ s).proj) ∧ ∀ s, M.chartVector (γ s) (v s) = σ s := by
  have hU := isOpen_coreCompl he
  have hon : ContinuousOn (tangentMap (𝓡 2) 𝓘(ℝ, ℂ) M.invFun)
      (TotalSpace.proj ⁻¹' coreCompl e) :=
    (M.contMDiffOn_invFun.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr
      fun x hx ↦ by simp only [tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hU hx]
  have hT : Continuous fun s ↦ tangentMap (𝓡 2) 𝓘(ℝ, ℂ) M.invFun (σ s) :=
    hon.comp_continuous hσ hσU
  have hp := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp hT
  refine ⟨fun s ↦ (tangentMap (𝓡 2) 𝓘(ℝ, ℂ) M.invFun (σ s)).1,
    fun s ↦ (tangentMap (𝓡 2) 𝓘(ℝ, ℂ) M.invFun (σ s)).2, hp.fst, hp.snd,
    fun s ↦ M.mapsTo_invFun (hσU s), fun s h ↦ ?_, fun s ↦ rfl, fun s ↦ ?_⟩
  rotate_left
  · have hs := hσU s
    refine (tangentMap_comp_at (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓡 2) (f := M.invFun)
      (g := M.toFun) (σ s)
      ((M.contMDiffOn_toFun.contMDiffAt
        (isOpen_complement.mem_nhds (M.mapsTo_invFun hs))).mdifferentiableAt (by simp))
      ((M.contMDiffOn_invFun.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt
        (by simp))).symm.trans ?_
    exact tangentMap_eq_self (eventually_of_mem (hU.mem_nhds hs) fun y hy ↦ M.rightInvOn hy)
  · refine hσ0 s ?_
    have hs := hσU s
    have hd := mfderiv_comp (σ s).proj (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓡 2) (g := M.toFun) (f := M.invFun)
      ((M.contMDiffOn_toFun.contMDiffAt
        (isOpen_complement.mem_nhds (M.mapsTo_invFun hs))).mdifferentiableAt (by simp))
      ((M.contMDiffOn_invFun.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt (by simp))
    have heq : M.toFun ∘ M.invFun =ᶠ[𝓝 (σ s).proj] id :=
      eventually_of_mem (hU.mem_nhds hs) fun y hy ↦ M.rightInvOn hy
    rw [heq.mfderiv_eq, mfderiv_id] at hd
    exact (DFunLike.congr_fun hd (σ s).2).trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) M.toFun (M.invFun (σ s).proj)) h).trans (map_zero _))

/-- The tangent vectors of the polar coordinates of an end, run in the sense of the end. -/
def endVector (x : (Fin g × Bool) ⊕ ι) (r t : ℝ) (w : ℝ × ℝ) : TangentBundle (𝓡 2) F :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
    (fun p : ℝ × ℝ ↦ M.toFun (endPoint (M.endEquiv x) p.2 ((M.sign x : ℤ) * p.1))) ⟨(t, r), w⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The vectors of an end read in the chart. -/
theorem endVector_eq (x : (Fin g × Bool) ⊕ ι) {r : ℝ} (hr : 0 < r) (hr' : r < M.radius) (t : ℝ)
    (w : ℝ × ℝ) :
    M.endVector x r t w =
      M.chartVector (endPoint (M.endEquiv x) r ((M.sign x : ℤ) * t))
        (((M.sign x : ℤ) * w.1 : ℝ) *
            circleVector (endRadius (M.endEquiv x) r) ((M.sign x : ℤ) * t) +
          (endScale (M.endEquiv x) r * w.2 : ℝ) *
            exp ((2 * π * ((M.sign x : ℤ) * t) : ℝ) * I)) := by
  set s : ℝ := ((M.sign x : ℤ) : ℝ)
  set o := M.endEquiv x
  have hl : HasFDerivAt (fun p : ℝ × ℝ ↦ ((2 * π * (s * p.1) : ℝ) : ℂ) * I)
      ((ofRealCLM.comp ((2 * π * s) • ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight I) (t, r) :=
    ((ofRealCLM.comp
      ((2 * π * s) • ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp; ring)).mul_const I |>.congr_fderiv (by
        ext <;> simp [mul_comm])
  have hR : HasDerivAt (endRadius o) (endScale o r) r := by
    cases o
    · exact hasDerivAt_inv hr.ne'
    · exact hasDerivAt_id r
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ ((endRadius o p.2 : ℝ) : ℂ))
      (ofRealCLM.comp (endScale o r • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, r) := by
    have h : HasFDerivAt (fun p : ℝ × ℝ ↦ endRadius o p.2)
        (endScale o r • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, r) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := endRadius o) (f := Prod.snd) (t, r) hR hasFDerivAt_snd
    exact ofRealCLM.hasFDerivAt.comp (t, r) h
  have hd' := (hsnd.mul hl.cexp).const_add (endCentre o)
  have hval : (fun p : ℝ × ℝ ↦ endPoint o p.2 (s * p.1)) =
      fun p : ℝ × ℝ ↦ endCentre o +
        ((endRadius o p.2 : ℝ) : ℂ) * exp (((2 * π * (s * p.1) : ℝ) : ℂ) * I) :=
    funext fun p ↦ endPoint_eq o _ _
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ endPoint o p.2 (s * p.1)) _ (t, r) := hval.symm ▸ hd'
  refine (tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓡 2)
    (f := fun p : ℝ × ℝ ↦ endPoint o p.2 (s * p.1)) (g := M.toFun) ⟨(t, r), w⟩
    ((M.contMDiffOn_toFun.contMDiffAt (isOpen_complement.mem_nhds
      (M.endPoint_mem hr hr' _ _))).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt).trans ?_
  have hD : ∀ w' : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ ↦ endPoint o p.2 (s * p.1)) (t, r) w' =
      (s * w'.1 : ℝ) * circleVector (endRadius o r) (s * t) +
        (endScale o r * w'.2 : ℝ) * exp ((2 * π * (s * t) : ℝ) * I) := fun w' ↦ by
    rw [hd.fderiv]
    simp [circleVector]
    ring
  refine congrArg (tangentMap 𝓘(ℝ, ℂ) (𝓡 2) M.toFun) (TotalSpace.ext rfl (heq_of_eq ?_))
  change mfderiv _ _ _ _ _ = _
  rw [mfderiv_eq_fderiv]
  exact hD w

/-- The turns of a coframing along the loop of an end. -/
def endTurning (Θ : TangentBundle (𝓡 2) F → ℂ) (x : (Fin g × Bool) ⊕ ι) (r : ℝ) : ℝ :=
  turning Θ (fun t ↦ M.endVector x r t (1, 0)) 0 1

/-- The turns along the loop of an end are its sense times those along the circle. -/
theorem endTurning_eq [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hΘ : IsCoframing Θ)
    (x : (Fin g × Bool) ⊕ ι) {r : ℝ} (hr : 0 < r) (hr' : r < M.radius) :
    M.endTurning Θ x r = (M.sign x : ℤ) * M.circleTurning Θ (M.endEquiv x) r := by
  set o := M.endEquiv x
  set δ : ℝ → ℂ := fun t ↦ Θ (M.chartVector (endPoint o r t) (circleVector (endRadius o r) t))
    with hδ
  have hz : Continuous fun t ↦ (endPoint o r t, circleVector (endRadius o r) t) := by
    simp only [endPoint_eq, circleVector]; fun_prop
  have hδc : Continuous δ := hΘ.continuous.comp
    (M.continuousOn_chartVector.comp_continuous hz fun t ↦
      ⟨M.endPoint_mem hr hr' o t, trivial⟩)
  have hδ0 : ∀ t, δ t ≠ 0 := fun t ↦ hΘ.ne_zero (M.chartVector_ne_zero he
    (M.endPoint_mem hr hr' _ _) (circleVector_ne_zero (endRadius_pos o hr) t))
  have hfun : ∀ s : ℝ, (fun t ↦ Θ (M.chartVector (endPoint o r (s * t))
      ((s : ℂ) * circleVector (endRadius o r) (s * t)))) = fun t ↦ (s : ℂ) * δ (s * t) := fun s ↦
    funext fun t ↦ by
      rw [← Complex.real_smul, ← Complex.real_smul]
      simp only [hδ, ← M.chartCoframe_apply hΘ, map_smul]
  rw [endTurning, turning]
  simp only [comp_def, M.endVector_eq x hr hr', mul_one, mul_zero, ofReal_zero, zero_mul, add_zero]
  rw [hfun]
  rcases Int.units_eq_one_or (M.sign x) with h | h <;> simp only [h] <;> push_cast
  · simp [circleTurning, hδ, o]
  · rw [winding_const_mul (z := (-1 : ℂ)) (γ := fun t ↦ δ (-1 * t)) (by norm_num)
        (hδc.comp (continuous_const.mul continuous_id)) fun t ↦ hδ0 _,
      winding_comp hδc hδ0 (φ := fun t ↦ -1 * t) (by fun_prop)]
    have hshift : winding δ (-1) 0 = winding δ 0 1 := by
      have h1 := winding_comp (a := -1) (b := 0) hδc hδ0 (φ := fun t : ℝ ↦ t + 1) (by fun_prop)
      have h2 : (fun t : ℝ ↦ δ (t + 1)) = δ := funext fun t ↦ by
        simp only [hδ, endPoint_eq, circleVector]
        rw [show (2 * π * (t + 1) : ℝ) = 2 * π * t + 2 * π by ring, ofReal_add, add_mul,
          exp_add]
        simp [exp_two_pi_mul_I]
      rw [h2] at h1
      simpa using h1
    rw [neg_one_mul, neg_one_mul, neg_one_mul, neg_zero, winding_swap, hshift]
    rfl

/-- The sense in which the loop of an end runs for the orientation given by its velocity and the
radial vector. -/
def endSense (x : (Fin g × Bool) ⊕ ι) : ℤˣ :=
  (M.endEquiv x).elim (M.sign x) fun _ ↦ -M.sign x

/-- The velocity of the loop of an end and the radial vector are positive in the sense of the
end. -/
theorem endSense_mul_pos (hΘ : IsCoframing Θ) (hpos : M.IsPositive Θ) (x : (Fin g × Bool) ⊕ ι)
    {r : ℝ} (hr : 0 < r) (hr' : r < M.radius) (t : ℝ) :
    0 < (M.endSense x : ℤ) *
      (starRingEnd ℂ (Θ (M.endVector x r t (1, 0))) * Θ (M.endVector x r t (0, 1))).im := by
  have hmem := M.endPoint_mem hr hr' (M.endEquiv x) ((M.sign x : ℤ) * t)
  have hp := hpos _ hmem
  rw [← M.chartCoframe_apply hΘ, ← M.chartCoframe_apply hΘ] at hp
  set s : ℝ := ((M.sign x : ℤ) : ℝ) with hs
  set E := exp ((2 * π * (s * t) : ℝ) * I) with hE
  have hEE : starRingEnd ℂ E * E = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hE, norm_exp_ofReal_mul_I]
    simp
  have hv : ∀ R k : ℝ, (starRingEnd ℂ ((s : ℂ) * circleVector R (s * t)) * ((k : ℂ) * E)).im =
      -(s * (2 * π * R) * k) := fun R k ↦ by
    rw [show starRingEnd ℂ ((s : ℂ) * circleVector R (s * t)) * ((k : ℂ) * E) =
      ((-(s * (2 * π * R) * k) : ℝ) : ℂ) * I * (starRingEnd ℂ E * E) by
        simp only [circleVector, map_mul, conj_ofReal, conj_I, hE]; push_cast; ring,
      hEE]
    simp
  rw [M.endVector_eq x hr hr', M.endVector_eq x hr hr']
  simp only [mul_one, mul_zero, ofReal_zero, zero_mul, add_zero, zero_add]
  rw [← M.chartCoframe_apply hΘ, ← M.chartCoframe_apply hΘ, im_conj_map_mul_map, hv]
  have hss : s * s = 1 := by
    rcases Int.units_eq_one_or (M.sign x) with h | h <;> simp [hs, h]
  rcases hx : M.endEquiv x with _ | j <;> rw [hx] at hp <;>
    simp only [endSense, endScale, endRadius, hx, Option.elim_none, Option.elim_some,
      Units.val_neg, Int.cast_neg]
  · linear_combination mul_pos (mul_pos (mul_pos Real.two_pi_pos (inv_pos.2 hr))
      (inv_pos.2 (pow_pos hr 2))) hp - 2 * π * r⁻¹ * (r ^ 2)⁻¹ *
        (starRingEnd ℂ (M.chartCoframe Θ (endPoint none r (s * t)) 1) *
          M.chartCoframe Θ (endPoint none r (s * t)) I).im * hss
  · linear_combination mul_pos (mul_pos Real.two_pi_pos hr) hp - 2 * π * r *
        (starRingEnd ℂ (M.chartCoframe Θ (endPoint (some j) r (s * t)) 1) *
          M.chartCoframe Θ (endPoint (some j) r (s * t)) I).im * hss

/-- The degree of an end: one more than the turns along its loop, run in the sense in which the
velocity and the radial vector are positive. -/
def HasDegree (Θ : TangentBundle (𝓡 2) F → ℂ) (x : (Fin g × Bool) ⊕ ι) (q : ℤ) : Prop :=
  M.endTurning Θ x (M.radius / 2) = (M.endSense x : ℤ) * (q - 1)

/-- All small loops of an end turn by its degree less one. -/
theorem hasDegree_iff [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hΘ : IsCoframing Θ)
    (hpos : M.IsPositive Θ) (x : (Fin g × Bool) ⊕ ι) (q : ℤ) {r : ℝ} (hr : 0 < r)
    (hr' : r < M.radius) :
    M.HasDegree Θ x q ↔ M.endTurning Θ x r = (M.endSense x : ℤ) * (q - 1) := by
  rw [HasDegree, M.endTurning_eq he hΘ x (half_pos M.radius_pos) (half_lt_self M.radius_pos),
    M.endTurning_eq he hΘ x hr hr', M.circleTurning_congr he hΘ hpos _ hr hr'
      (half_pos M.radius_pos) (half_lt_self M.radius_pos)]

/-- A loop of an end which turns by `q - 1` in a sense in which the velocity and the radial vector
are positive gives the degree `q`. -/
theorem hasDegree_of_turning [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hΘ : IsCoframing Θ) (hpos : M.IsPositive Θ) (x : (Fin g × Bool) ⊕ ι) (q : ℤ) {r : ℝ}
    (hr : 0 < r) (hr' : r < M.radius) (s : ℤˣ) {t : ℝ}
    (hs : 0 < (s : ℤ) *
      (starRingEnd ℂ (Θ (M.endVector x r t (1, 0))) * Θ (M.endVector x r t (0, 1))).im)
    (h : M.endTurning Θ x r = (s : ℤ) * (q - 1)) : M.HasDegree Θ x q := by
  have h' := M.endSense_mul_pos hΘ hpos x hr hr' t
  have hse : s = M.endSense x := by
    rcases Int.units_eq_one_or s with e1 | e1 <;>
      rcases Int.units_eq_one_or (M.endSense x) with e2 | e2 <;>
      (rw [e1] at hs; rw [e2] at h'; push_cast at hs h') <;>
      first | linarith | rw [e1, e2]
  rwa [M.hasDegree_iff he hΘ hpos x q hr hr', ← hse]

/-- The turns along the anticlockwise circle of an end in terms of its degree. -/
theorem HasDegree.circleTurning_eq [T2Space F] {M : CutChart C e n} {x : (Fin g × Bool) ⊕ ι}
    {q : ℤ} (h : M.HasDegree Θ x q) (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hΘ : IsCoframing Θ) :
    M.circleTurning Θ (M.endEquiv x) (M.radius / 2) =
      (M.endEquiv x).elim (q - 1 : ℝ) fun _ ↦ 1 - q := by
  rw [HasDegree, M.endTurning_eq he hΘ x (half_pos M.radius_pos) (half_lt_self M.radius_pos)] at h
  rcases hx : M.endEquiv x with _ | j <;> simp only [endSense, hx] at h ⊢ <;>
    rcases Int.units_eq_one_or (M.sign x) with hs | hs <;> simp [hs] at h ⊢ <;> linarith

omit [IsManifold (𝓡 2) ∞ F] in
/-- The vectors of the side of a band. -/
theorem endVector_band (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (i : Fin g) (b : Bool)
    {r : ℝ} (hr : 0 < r) (hr' : r < M.radius) (t : ℝ) (w : ℝ × ℝ) :
    M.endVector (.inl (i, b)) r t w =
      bandVector (e i) ((t, coreSide b * r), (w.1, coreSide b * w.2)) := by
  have hl : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, coreSide b * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (coreSide b • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (t, r) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (coreSide b • ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
  have hnhds : {p : ℝ × ℝ | p.2 ∈ Ioo 0 M.radius} ∈ 𝓝 (t, r) :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hr, hr'⟩
  refine (tangentMap_congr_of_eventuallyEq (g := e i ∘ fun p : ℝ × ℝ ↦ (p.1, coreSide b * p.2))
    (eventually_of_mem hnhds fun p hp ↦ M.toFun_endPoint i b p.2 p.1 hp.1 hp.2)).trans ?_
  rw [tangentMap_comp_at (I' := 𝓘(ℝ, ℝ × ℝ)) (⟨(t, r), w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (((he i).contMDiff _).mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt]
  simp only [bandVector, tangentMap, mfderiv_eq_fderiv, hl.fderiv]
  rfl

/-- The sides of a positive band have degrees one more and one less than the turns along its
core. -/
theorem hasDegree_band [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hΘ : IsCoframing Θ)
    (hpos : M.IsPositive Θ) (i : Fin g) (b : Bool)
    (hband : ∀ p, 0 < (starRingEnd ℂ (Θ (bandVector (e i) (p, (1, 0)))) *
      Θ (bandVector (e i) (p, (0, 1)))).im)
    {a : ℤ} (ha : turning Θ (fun t ↦ bandVector (e i) ((t, 0), (1, 0))) 0 1 = a) :
    M.HasDegree Θ (.inl (i, b)) (bif b then a + 1 else 1 - a) := by
  have hr := half_pos M.radius_pos
  have hr' := half_lt_self M.radius_pos
  obtain ⟨hG, hne, hper⟩ := hΘ.bandVector_props (he i)
  have hturn : M.endTurning Θ (.inl (i, b)) (M.radius / 2) = a := by
    rw [endTurning]
    simp only [M.endVector_band he i b hr hr', mul_zero]
    have hc := winding_circle hG hne hper 0 (coreSide b * (M.radius / 2))
    simp only [add_zero] at hc
    exact hc.trans ha
  have hlin := hΘ.bandVector_linear (e i) (0, coreSide b * (M.radius / 2)) 0 (coreSide b)
  refine M.hasDegree_of_turning he hΘ hpos _ _ hr hr' (bif b then 1 else -1) (t := 0) ?_ ?_
  · simp only [M.endVector_band he i b hr hr', mul_zero, mul_one, hlin, zero_smul, zero_add]
    cases b <;> simp [coreSide] <;>
      simpa [mul_im] using hband _
  · rw [hturn]
    cases b <;> simp

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- A map which is the identity near finitely many points is so on balls of one radius. -/
theorem exists_pos_forall_eqOn_ball {f : ℂ → ℂ} {c : Fin n → ℂ}
    (h : ∀ j, f =ᶠ[𝓝 (c j)] id) : ∃ ρ > 0, ∀ j, EqOn f id (ball (c j) ρ) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 (0 : ℂ),
    ∀ j, f (c j + w) = c j + w from eventually_all.2 fun j ↦
      ((continuous_const.add continuous_id).tendsto' 0 (c j) (by simp)).eventually (h j))
  exact ⟨ε, hε, fun j z hz ↦ by simpa using h (z - c j) (by simpa [dist_eq_norm] using hz) j⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- Near the end at infinity an isotopy of the plane is still and contributes no turns. -/
theorem endTerm_endPoint_none (P : PlaneIsotopy) {c : Fin n → ℝ} {u : Fin n → ℤ}
    (hfix : ∀ j, P.toFun 1 (c j) = c j) (hc : ∀ j, |c j| ≤ n) {r' : ℝ} (t : ℝ) (h0 : 0 < r')
    (hlt : r' < 1 / (|P.radius| + n + 1)) :
    P.toFun 1 =ᶠ[𝓝 (endPoint (none : Option (Fin n)) r' t)] id ∧
      P.endTerm c u (endPoint (none : Option (Fin n)) r' t) = 0 := by
  have h2 : |P.radius| + n + 1 < ‖endPoint (none : Option (Fin n)) r' t‖ := by
    rw [endPoint, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 h0.le), lt_inv_comm₀ (by positivity) h0, ← one_div]
    exact hlt
  have h3 : P.radius < ‖endPoint (none : Option (Fin n)) r' t‖ := by
    linarith [le_abs_self P.radius, Nat.cast_nonneg (α := ℝ) n]
  refine ⟨eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h3)
    fun z hz ↦ P.eq_of_radius_lt 1 z hz, P.endTerm_eq_zero hfix h3 fun j ↦ ?_⟩
  rw [norm_real, Real.norm_eq_abs]
  linarith [hc j, abs_nonneg P.radius]

/-- Around the puncture of an end the chart reads minus the degree as the turns of the first
vector. -/
theorem winding_chartCoframe_circle [T2Space F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hΘ : IsCoframing Θ) (hpos : M.IsPositive Θ) {j : Fin n} {q : ℤ}
    (hq : M.HasDegree Θ (M.endEquiv.symm (some j)) q) :
    winding (fun s : ℝ ↦ M.chartCoframe Θ
      (((j : ℕ) : ℂ) + (M.radius / 2 : ℝ) * exp ((2 * π * s : ℝ) * I)) 1) 0 1 = (-q : ℤ) := by
  have h := M.circleTurning_eq he hΘ hpos (some j) (half_pos M.radius_pos)
    (half_lt_self M.radius_pos)
  have hqj := hq.circleTurning_eq he hΘ
  rw [Equiv.apply_symm_apply] at hqj
  rw [hqj] at h
  simp only [endPoint, Option.elim_some] at h
  push_cast at h ⊢
  linarith

omit [IsManifold (𝓡 2) ∞ F] in
/-- A diffeomorphism read in the chart acts on the vectors of the chart by its differential. -/
theorem tangentMap_chartVector (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hfG : ∀ z ∈ complement n, M.toFun (G z) = f (M.toFun z)) {z : ℂ} (hz : z ∈ complement n)
    (hGz : G z ∈ complement n) (w : ℂ) :
    tangentMap (𝓡 2) (𝓡 2) f (M.chartVector z w) = M.chartVector (G z) (fderiv ℝ G z w) := by
  have hd := (M.contMDiffOn_toFun.contMDiffAt (isOpen_complement.mem_nhds hz)).mdifferentiableAt
    (n := ∞) (by simp)
  calc tangentMap (𝓡 2) (𝓡 2) f (M.chartVector z w)
      = tangentMap 𝓘(ℝ, ℂ) (𝓡 2) (f ∘ M.toFun) ⟨z, w⟩ :=
        (tangentMap_comp_at ⟨z, w⟩ (f.contMDiff.mdifferentiableAt (by simp)) hd).symm
    _ = tangentMap 𝓘(ℝ, ℂ) (𝓡 2) (M.toFun ∘ G) ⟨z, w⟩ :=
        tangentMap_congr_of_eventuallyEq (eventually_of_mem (isOpen_complement.mem_nhds hz)
          fun z' hz' ↦ (hfG z' hz').symm)
    _ = M.chartVector (G z) (fderiv ℝ G z w) := by
        rw [tangentMap_comp_at ⟨z, w⟩ ((M.contMDiffOn_toFun.contMDiffAt
          (isOpen_complement.mem_nhds hGz)).mdifferentiableAt (by simp))
          ((hG.differentiable (by simp)) z).mdifferentiableAt]
        simp only [chartVector, tangentMap, mfderiv_eq_fderiv]
        rfl

/-- The turns along a path only depend on its vectors between the two times. -/
theorem turning_congr_on_uIcc {Φ : TangentBundle (𝓡 2) F → ℂ}
    (hΦ : IsCoframing Φ) {σ τ : ℝ → TangentBundle (𝓡 2) F} (hσ : Continuous σ)
    (hσ0 : ∀ s, (σ s).2 ≠ 0) (hτ : Continuous τ) (hτ0 : ∀ s, (τ s).2 ≠ 0) {a b : ℝ}
    (h : EqOn τ σ (uIcc a b)) : turning Φ σ a b = winding (fun s ↦ Φ (τ s)) a b :=
  winding_congr (hΦ.continuous.comp hσ) (fun s ↦ hΦ.ne_zero (hσ0 s)) (hΦ.continuous.comp hτ)
    (fun s ↦ hΦ.ne_zero (hτ0 s)) fun _ hs ↦ congrArg Φ (h hs).symm

/-- The degrees of all ends add up to two. -/
theorem sum_eq_two [T2Space F] [Fintype ι] (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hΘ : IsCoframing Θ) (hpos : M.IsPositive Θ) (q : (Fin g × Bool) ⊕ ι → ℤ)
    (hq : ∀ x, M.HasDegree Θ x (q x)) : ∑ x, q x = 2 := by
  set c : Fin n → ℝ := fun j ↦ (j : ℕ) with hc
  set Q : Option (Fin n) → ℤ := fun o ↦ q (M.endEquiv.symm o) with hQ
  have hcirc : ∀ o, M.circleTurning Θ o (M.radius / 2) =
      o.elim (Q o - 1 : ℝ) fun _ ↦ 1 - Q o := fun o ↦ by
    simpa [hQ] using (hq (M.endEquiv.symm o)).circleTurning_eq he hΘ
  have hr := half_pos M.radius_pos
  have hr' := half_lt_self M.radius_pos
  have hmem : ∀ z : ℂ, (∀ j, z ≠ (c j : ℂ)) → z ∈ complement n := fun z hz j ↦ by
    simpa [hc] using hz j
  have hsep : ∀ j k, k ≠ j → M.radius / 2 < |c k - c j| := fun j k hkj ↦ by
    have h0 : ((k : ℕ) : ℤ) - (j : ℕ) ≠ 0 := sub_ne_zero.2 (by simpa [Fin.ext_iff] using hkj)
    have h1 : (1 : ℝ) ≤ |c k - c j| := by
      have := Int.one_le_abs h0
      simp only [hc]
      exact_mod_cast this
    have := M.radius_le
    have := mul_nonneg M.radius_pos.le (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hu : ∀ j, winding (fun s : ℝ ↦ M.chartCoframe Θ
      (c j + (M.radius / 2 : ℝ) * exp ((2 * π * s : ℝ) * I)) 1) 0 1 = (-Q (some j) : ℤ) :=
    fun j ↦ by
    simpa [hc, hQ] using M.winding_chartCoframe_circle he hΘ hpos (hq (M.endEquiv.symm (some j)))
  have hR : ∀ j : Fin n, |c j| + M.radius / 2 < (M.radius / 2)⁻¹ := fun j ↦ by
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    rw [lt_inv_comm₀ (by positivity) hr, lt_inv_comm₀ hr (by positivity), hc,
      abs_of_nonneg (Nat.cast_nonneg _), ← one_div, lt_div_iff₀ hr]
    nlinarith [M.radius_le, M.radius_pos]
  have key := PlaneIsotopy.winding_outer_circle (D := fun z ↦ M.chartCoframe Θ z 1)
    (δ := fun _ ↦ M.radius / 2) (fun i j h ↦ by simpa [hc] using h)
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn
      (M.continuousOn_chartCoframe hΘ)).mono fun z hz ↦ hmem z fun j h ↦ hz ⟨j, h.symm⟩)
    (fun z hz ↦ M.chartCoframe_apply hΘ _ 1 ▸
      hΘ.ne_zero (M.chartVector_ne_zero he (hmem z hz) one_ne_zero))
    (fun _ ↦ hr) hsep hu (inv_pos.2 hr) hR
  have h0 := M.circleTurning_eq he hΘ hpos none hr hr'
  rw [hcirc] at h0
  simp only [endPoint, Option.elim_none] at h0
  have e : ∑ x, q x = ∑ o, Q o := (Equiv.sum_comp M.endEquiv.symm q).symm
  rw [key] at h0
  rw [e, Fintype.sum_option, ← @Int.cast_inj ℝ]
  push_cast at h0 ⊢
  rw [Finset.sum_neg_distrib] at h0
  linarith

/-- **The action of a supported diffeomorphism.** A diffeomorphism supported in the complement of
the cores changes the turns of a positive coframing along every path of nonzero vectors in the
complement from near the end `x` to near the end `y` by the difference of a planar change at `y`
and at `x`, the degrees being those of the ends. -/
theorem exists_planarChange [T2Space F] [Fintype ι] (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hΘ : IsCoframing Θ) (hpos : M.IsPositive Θ) (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {K : Set F}
    (hK : IsCompact K) (hKU : K ⊆ coreCompl e) (hfK : ∀ x ∉ K, f x = x)
    (q : (Fin g × Bool) ⊕ ι → ℤ)
    (hq : ∀ x, M.endEquiv x ≠ none → M.HasDegree Θ x (q x)) :
    ∃ (r : (Fin g × Bool) ⊕ ι → ℤ) (A : (Fin g × Bool) ⊕ ι → (Fin g × Bool) ⊕ ι → ℤ),
      (∀ x y, A x y = A y x) ∧ (∀ x, A x x = 0) ∧
      (∀ x, M.endEquiv x = none → HandleMoves.planarChange q r A x = 0) ∧
      ∃ ρ > 0, ρ ≤ M.radius ∧ ∀ σ : ℝ → TangentBundle (𝓡 2) F, ∀ a b : ℝ, Continuous σ →
        (∀ s, (σ s).2 ≠ 0) → (∀ s ∈ uIcc a b, (σ s).proj ∈ coreCompl e) →
        ∀ x y, (∃ r' t, 0 < r' ∧ r' < ρ ∧
            (σ a).proj = M.toFun (endPoint (M.endEquiv x) r' t)) →
          (∃ r' t, 0 < r' ∧ r' < ρ ∧ (σ b).proj = M.toFun (endPoint (M.endEquiv y) r' t)) →
          turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) f) σ a b - turning Θ σ a b =
            ((HandleMoves.planarChange q r A y - HandleMoves.planarChange q r A x : ℤ) : ℝ) := by
  classical
  obtain ⟨G, L, hL, hLn, hGL, hfG⟩ := M.exists_diffeomorph he f hK hKU hfK
  obtain ⟨P, hP⟩ := exists_planeIsotopy G.contMDiff.contDiff G.symm.contMDiff.contDiff
    G.symm_apply_apply hL hGL
  set c : Fin n → ℝ := fun j ↦ (j : ℕ) with hc
  have hcn : ∀ (j : Fin n) {z : ℂ}, z ∈ complement n → z ≠ c j := fun j z hz ↦ by
    simpa [hc] using hz j
  have hmem : ∀ z : ℂ, (∀ j, z ≠ (c j : ℂ)) → z ∈ complement n := fun z hz j ↦ by
    simpa [hc] using hz j
  have hcmono : StrictMono c := fun i j h ↦ by
    simpa [hc] using h
  have hsep : ∀ j k, k ≠ j → 1 ≤ |c k - c j| := fun j k hkj ↦ by
    have h0 : ((k : ℕ) : ℤ) - (j : ℕ) ≠ 0 := sub_ne_zero.2 (by simpa [Fin.ext_iff] using hkj)
    have := Int.one_le_abs h0
    simp only [hc]
    exact_mod_cast this
  have hrad1 : M.radius < 1 := by
    have := M.radius_le
    have := mul_nonneg M.radius_pos.le (Nat.cast_nonneg (α := ℝ) n)
    linarith [M.radius_pos]
  have hnear : ∀ j, P.toFun 1 =ᶠ[𝓝 (c j : ℂ)] id := fun j ↦
    eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hcn j (hLn h) rfl)
      fun z hz ↦ hP ▸ hGL z hz
  have hfix : ∀ j, P.toFun 1 (c j) = c j := fun j ↦ (hnear j).eq_of_nhds
  have hδ' : ∀ j k, k ≠ j → M.radius / 2 < |c k - c j| := fun j k h ↦ by
    linarith [hsep j k h, M.radius_pos]
  set u : Fin n → ℤ := fun j ↦ -q (M.endEquiv.symm (some j)) with hu'
  have hu : ∀ j, winding (fun s : ℝ ↦ M.chartCoframe Θ
      (c j + (M.radius / 2 : ℝ) * exp ((2 * π * s : ℝ) * I)) 1) 0 1 = u j := fun j ↦ by
    simpa [hc, hu'] using M.winding_chartCoframe_circle he hΘ hpos
      (hq (M.endEquiv.symm (some j)) (by simp))
  obtain ⟨r₀, A₀, hr₀, hA₀, hsymm, hdiag⟩ := P.exists_turns hcmono hnear
  set r : (Fin g × Bool) ⊕ ι → ℤ := fun x ↦ (M.endEquiv x).elim 0 fun j ↦ -r₀ j with hr
  set A : (Fin g × Bool) ⊕ ι → (Fin g × Bool) ⊕ ι → ℤ := fun x y ↦
    (M.endEquiv x).elim 0 fun i ↦ (M.endEquiv y).elim 0 fun j ↦ -A₀ i j with hA
  have hnone : ∀ x, M.endEquiv x = none → HandleMoves.planarChange q r A x = 0 := fun x hx ↦ by
    simp [HandleMoves.planarChange, hr, hA, hx]
  obtain ⟨ρ₀, hρ₀, hball⟩ := exists_pos_forall_eqOn_ball hnear
  set ρ₁ := min ρ₀ (1 / 2)
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (by norm_num)
  set ρ := min (min M.radius ρ₁) (1 / (|P.radius| + n + 1))
  have hρ : 0 < ρ := lt_min (lt_min M.radius_pos hρ₁) (by positivity)
  -- the term of an end
  have hend : ∀ x r' t, 0 < r' → r' < ρ →
      P.toFun 1 =ᶠ[𝓝 (endPoint (M.endEquiv x) r' t)] id ∧
        P.endTerm c u (endPoint (M.endEquiv x) r' t) = HandleMoves.planarChange q r A x := by
    intro x r' t h0 hlt
    have h1 : r' < ρ₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rcases hx : M.endEquiv x with _ | i
    · rw [hnone x hx, Int.cast_zero]
      exact endTerm_endPoint_none P hfix
        (fun j ↦ by simp [hc, j.2.le]) t h0
        (hlt.trans_le (min_le_right _ _))
    · have hci : (c i : ℂ) = ((i : ℕ) : ℂ) := by simp [hc]
      have hin : endPoint (some i) r' t ∈ ball (c i : ℂ) ρ₁ := by
        rw [mem_ball, dist_eq_norm, endPoint, hci, add_sub_cancel_left, norm_mul,
          norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg h0.le]
        exact h1
      have hsub : EqOn (P.toFun 1) id (ball (c i : ℂ) ρ₁) :=
        (hball i).mono (ball_subset_ball (min_le_left _ _))
      refine ⟨eventually_of_mem (isOpen_ball.mem_nhds hin) hsub, ?_⟩
      rw [P.endTerm_eq hfix (convex_ball _ _) isOpen_ball hsub (mem_ball_self hρ₁) hin
        (hcn i (M.endPoint_mem h0 (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
          (some i) t)) fun j hj h ↦ ?_]
      · have e1 : (r x : ℝ) = -r₀ i := by simp [hr, hx]
        have e2 : (q x : ℝ) = -u i := by simp [hu', ← hx]
        have e3 : ∑ y, A x y * q y = ∑ j, A₀ i j * u j := by
          rw [← Equiv.sum_comp M.endEquiv.symm, Fintype.sum_option]
          simp [hA, hx, hu']
        rw [HandleMoves.planarChange, e3]
        push_cast
        rw [e1, e2, hr₀, ← Finset.add_sum_erase _ (fun j ↦ (A₀ i j : ℝ) * u j) (Finset.mem_univ i),
          hdiag i, Finset.sum_congr rfl fun j hj ↦ by
            rw [hA₀ i j (Finset.ne_of_mem_erase hj).symm, mul_comm]]
        push_cast
        ring
      · rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h
        linarith [hsep i j hj, min_le_right ρ₀ (1 / 2)]
  refine ⟨r, A, fun x y ↦ ?_, fun x ↦ ?_, hnone, ρ, hρ,
    (min_le_left _ _).trans (min_le_left _ _), fun σ a b hσ hσ0 hσU x y ha hb ↦ ?_⟩
  · simp only [hA]
    rcases M.endEquiv x with _ | i <;> rcases M.endEquiv y with _ | j <;> simp [hsymm]
  · simp only [hA]
    rcases M.endEquiv x with _ | i <;> simp [hdiag]
  obtain ⟨ra, ta, hra0, hra, hσa⟩ := ha
  obtain ⟨rb, tb, hrb0, hrb, hσb⟩ := hb
  set π' : ℝ → ℝ := fun s ↦ projIcc (min a b) (max a b) min_le_max s
  have hπ : Continuous π' := continuous_subtype_val.comp continuous_projIcc
  have hπe : ∀ s ∈ uIcc a b, π' s = s := fun s hs ↦ by simp [π', projIcc_of_mem _ hs]
  obtain ⟨γ, v, hγ, hv, hγn, hv0, hγi, hγv⟩ := M.exists_lift he (σ := σ ∘ π') (hσ.comp hπ)
    (fun s ↦ hσ0 _) fun s ↦ hσU _ (projIcc (min a b) (max a b) min_le_max s).2
  have hrho : ∀ {r'}, r' < ρ → r' < M.radius := fun h ↦
    h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hγa : γ a = endPoint (M.endEquiv x) ra ta := by
    rw [hγi, comp_apply, hπe a left_mem_uIcc, hσa, M.leftInvOn (M.endPoint_mem hra0 (hrho hra) _ _)]
  have hγb : γ b = endPoint (M.endEquiv y) rb tb := by
    rw [hγi, comp_apply, hπe b right_mem_uIcc, hσb,
      M.leftInvOn (M.endPoint_mem hrb0 (hrho hrb) _ _)]
  have hT : ∀ z ∈ complement n, ∀ w, tangentMap (𝓡 2) (𝓡 2) f (M.chartVector z w) =
      M.chartVector (P.toFun 1 z) (fderiv ℝ (P.toFun 1) z w) := fun z hz w ↦
    M.tangentMap_chartVector f (P.contDiff_toFun 1) (fun z' hz' ↦ by simp [hP, hfG z' hz']) hz
      (hmem _ fun j h ↦ hcn j hz (P.injective 1 (h.trans (hfix j).symm))) w
  have hΘf := hΘ.comp_tangentMap f.contMDiff
    (injective_mfderiv_of_leftInverse f.contMDiff f.symm.contMDiff f.symm_apply_apply)
  have hres : ∀ Φ : TangentBundle (𝓡 2) F → ℂ, IsCoframing Φ →
      turning Φ σ a b = winding (fun s ↦ Φ (M.chartVector (γ s) (v s))) a b := fun Φ hΦ ↦ by
    simp only [hγv]
    exact turning_congr_on_uIcc hΦ hσ hσ0 (hσ.comp hπ) (fun _ ↦ hσ0 _) fun _ hs ↦ by
      simp [hπe _ hs]
  have key := P.winding_coframe_sub_punctured (L := M.chartCoframe Θ) (γ := γ) (v := v) (a := a)
    (b := b) (δ := fun _ ↦ M.radius / 2) hcmono hnear
    ((M.continuousOn_chartCoframe hΘ).mono fun z hz ↦ hmem z fun j h ↦ hz ⟨j, h.symm⟩)
    (fun z hz ↦ by simpa [M.chartCoframe_apply hΘ] using hpos z (hmem z hz))
    (fun _ ↦ half_pos M.radius_pos) hδ' hu hγ (fun s j ↦ hcn j (hγn s)) hv hv0
    (hγa ▸ (hend x ra ta hra0 hra).1) (hγb ▸ (hend y rb tb hrb0 hrb).1)
  rw [hγa, hγb, (hend x ra ta hra0 hra).2, (hend y rb tb hrb0 hrb).2] at key
  simp only [M.chartCoframe_apply hΘ] at key
  rw [hres _ hΘf, hres _ hΘ]
  simp only [comp_apply, hT _ (hγn _)]
  push_cast
  exact key

end CutChart

end CobordismLow
