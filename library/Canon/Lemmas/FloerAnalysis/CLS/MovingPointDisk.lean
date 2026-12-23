/-
Discs that move one point of a tuple.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.Stab.AppendIndex
import Canon.Lemmas.HeegaardFloer.MaslovUnique

/-!
# Discs that move one point

A disc of unordered tuples moves one entry along `ψ ∘ h`, with `ψ` an immersed disc of the
surface, and keeps the other entries.  If its tuples are injective, the derivative of the quotient
map carries a frame along it: the image under `ψ` of the vertical vector in the moving slot and
the coordinate vectors in the others.  In this frame the tangent spaces of the tori turn as the
velocity of the curve of the moving point does, so the Maslov index is that of this one point.
Where the moving point passes once and positively the multiplicity is one, where it does not pass
and no entry rests it is zero.

## Main definitions

* `FloerAnalysis.MovingPoint.IsImmersedDisc`: the maps `ψ`.
* `FloerAnalysis.MovingPoint.readDeriv`: the derivative of a map of the plane into the surface,
  read in the chart at the image.

## Main results

* `FloerAnalysis.MovingPoint.isTangentVector_of_path`: velocities of paths in the disc.
* `FloerAnalysis.MovingPoint.exists_isTrivialization`: the frame.
* `FloerAnalysis.MovingPoint.hasMaslovIndex`: the index from the turns of the moving velocity.
* `FloerAnalysis.MovingPoint.hasMultiplicity_one`, `hasMultiplicity_zero`: the multiplicities.
-/

open Set Metric Filter Topology Function SymmetricProductSpace HeegaardFloer
open Complex (I)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MovingPoint

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The map `ψ` is an *immersed disc* on the open set `O` of the plane: it is smooth there and its
Jacobian determinant, read in the charts of the surface, is positive. -/
structure IsImmersedDisc (ψ : ℂ → S) (O : Set ℂ) : Prop where
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ O
  det_pos : ∀ z ∈ O, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z : ℂ →L[ℝ] ℂ).det

/-- The derivative at `w` of a map of the plane into the surface, read in the chart at the
image. -/
def readDeriv (ψ : ℂ → S) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun z => chartAt ℂ (ψ w) (ψ z)) w

variable [RiemannSurface S] {ψ : ℂ → S} {O : Set ℂ}

omit [RiemannSurface S] in
/-- An embedded disc is immersed. -/
theorem _root_.FloerAnalysis.BP.IsDisc.isImmersedDisc (hψ : BP.IsDisc ψ O) : IsImmersedDisc ψ O :=
  ⟨hψ.isOpen, hψ.contMDiffOn, hψ.det_pos⟩

omit [RiemannSurface S] in
/-- The read map of an immersed disc has the derivative `readDeriv`, of positive determinant. -/
theorem hasFDerivAt_read (hψ : IsImmersedDisc ψ O) {w : ℂ} (hw : w ∈ O) :
    HasFDerivAt (fun z => chartAt ℂ (ψ w) (ψ z)) (readDeriv ψ w) w ∧ 0 < (readDeriv ψ w).det := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ w :=
    (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hw)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun z => chartAt ℂ (ψ w) (ψ z)) w := by
    simpa [writtenInExtChartAt, Function.comp_def, differentiableWithinAt_univ, chartAt_self_eq]
      using
      (mdifferentiableAt_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) ψ w).1 hm |>.2
  refine ⟨hd.hasFDerivAt, ?_⟩
  have he : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ w : ℂ →L[ℝ] ℂ) = readDeriv ψ w := by
    rw [hm.mfderiv]
    simp [writtenInExtChartAt, Function.comp_def, readDeriv, chartAt_self_eq]
    rfl
  exact he ▸ hψ.det_pos w hw

omit [RiemannSurface S] in
/-- The derivative of an immersed disc has no kernel. -/
theorem readDeriv_ne_zero (hψ : IsImmersedDisc ψ O) {w v : ℂ} (hw : w ∈ O) (hv : v ≠ 0) :
    readDeriv ψ w v ≠ 0 := fun h =>
  hv ((BP.bijective_of_det_ne_zero (hasFDerivAt_read hψ hw).2.ne').1 (h.trans (map_zero _).symm))

/-- An immersed disc read in any chart: it is continuously differentiable, and the change of
charts multiplies its derivative. -/
theorem hasFDerivAt_chart_comp (hψ : IsImmersedDisc ψ O) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w : ℂ} (hw : w ∈ O) (hs : ψ w ∈ φ.source) :
    ContDiffAt ℝ 1 (fun z => φ (ψ z)) w ∧ ∀ v, fderiv ℝ (fun z => φ (ψ z)) w v =
      deriv (φ ∘ (chartAt ℂ (ψ w)).symm) (chartAt ℂ (ψ w) (ψ w)) * readDeriv ψ w v := by
  set c := chartAt ℂ (ψ w) with hc
  have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (ψ w)) hφ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  have h1 : ContDiffOn ℂ ω (φ ∘ c.symm) (c.symm ≫ₕ φ).source := by
    simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
  have hmem : c (ψ w) ∈ (c.symm ≫ₕ φ).source :=
    ⟨c.map_source (mem_chart_source ℂ _), by
      simpa [c.left_inv (mem_chart_source ℂ (ψ w))] using hs⟩
  have h2 : ContDiffAt ℂ ω (φ ∘ c.symm) (c (ψ w)) :=
    h1.contDiffAt ((c.symm ≫ₕ φ).open_source.mem_nhds hmem)
  have hmd := hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hw)
  have hr : ContDiffAt ℝ 1 (fun z => c (ψ z)) w := by
    simpa [Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using
      (contMDiffAt_iff.1 (hmd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).2
  have hev : (fun z => φ (ψ z)) =ᶠ[𝓝 w] fun z => (φ ∘ c.symm) (c (ψ z)) := by
    filter_upwards [hmd.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (mem_chart_source ℂ _))] with z hz
    simp [c.left_inv hz]
  refine ⟨(((h2.of_le le_top).restrict_scalars ℝ).comp w hr).congr_of_eventuallyEq hev,
    fun v => ?_⟩
  have hd : HasFDerivAt (fun z => (φ ∘ c.symm) (c (ψ z)))
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (φ ∘ c.symm) (c (ψ w)))).restrictScalars ℝ)
        ∘L readDeriv ψ w) w :=
    HasFDerivAt.comp (g := φ ∘ c.symm) (f := fun z => c (ψ z)) w
      ((h2.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      (hasFDerivAt_read hψ hw).1
  rw [(hd.congr_of_eventuallyEq hev).fderiv]
  simp [mul_comm]

omit [RiemannSurface S] in
/-- A path in the disc gives a tangent vector. -/
theorem isTangentVector_of_path (hψ : IsImmersedDisc ψ O) {A : Set S} {w v : ℂ} (hw : w ∈ O)
    {g : ℝ → ℂ} (h0 : g 0 = w) (hA : ∀ t, ψ (g t) ∈ A) (hd : HasDerivAt g v 0) :
    IsTangentVector A (ψ w) (readDeriv ψ w v) :=
  ⟨fun t => ψ (g t), congrArg ψ h0, hA,
    ((hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hw)).continuousAt).comp_of_eq
      hd.continuousAt h0,
    (hasFDerivAt_read hψ hw).1.comp_hasDerivAt_of_eq (0 : ℝ) hd h0.symm⟩

variable {d : ℕ}

/-- The lower coefficients of the monic polynomial with given roots. -/
def rootCoefficients (w : Fin d → ℂ) : Fin d → ℂ :=
  coefficients (fun z : ℂ => z) (mk w)

/-- The coefficients depend continuously differentiably on the roots. -/
theorem contDiff_rootCoefficients : ContDiff ℂ 1 (rootCoefficients (d := d)) := by
  refine contDiff_iff_contDiffAt.2 fun w => contDiffAt_pi.2 fun i => ?_
  simp only [rootCoefficients, coefficients_mk]
  refine Polynomial.contDiffAt_coeff_prod _ _ (fun k _ m => ?_) _
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  refine contDiffAt_const.sub ?_
  by_cases hm : m = 0
  · simpa only [hm, if_true] using contDiffAt_apply (𝕜 := ℂ) (E := ℂ) k w
  · simpa only [hm, if_false] using contDiffAt_const

/-- The coefficients do not see the order of the roots, so neither does their derivative. -/
theorem fderiv_rootCoefficients_comp (σ : Equiv.Perm (Fin d)) (w v : Fin d → ℂ) :
    fderiv ℂ rootCoefficients (w ∘ σ) (v ∘ σ) = fderiv ℂ rootCoefficients w v := by
  set P : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ k)
  have hP : ∀ u, P u = u ∘ σ := fun u => rfl
  have h : rootCoefficients (d := d) ∘ P = rootCoefficients := funext fun u =>
    congrArg _ ((mk_eq_mk_iff _ _).2 ⟨σ⁻¹, funext fun k => by simp [hP]⟩)
  have hd := ((contDiff_rootCoefficients (d := d)).differentiable (by simp) (P w)).hasFDerivAt.comp
    w P.hasFDerivAt
  rw [h] at hd
  rw [hd.fderiv, ← hP, ← hP]
  rfl

variable [Nonempty S]

/-- The quotient map followed by a chart of the symmetric product, at first order. -/
theorem mfderiv_chartAt_mk {x₀ : SymmetricProductSpace S d} {p : Fin d → S}
    (hp : mk p ∈ (chartAt (Fin d → ℂ) x₀).source) (v : Fin d → ℂ) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀) (mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
          (mk : (Fin d → S) → SymmetricProductSpace S d) p v) : Fin d → ℂ) =
      fderiv ℂ rootCoefficients
        (fun k => (Classical.choose (exists_mem_maximalAtlas_forall_mem_source x₀) :
          OpenPartialHomeomorph S ℂ) (p k))
        (fun k => deriv ((Classical.choose (exists_mem_maximalAtlas_forall_mem_source x₀) :
          OpenPartialHomeomorph S ℂ) ∘
          (chartAt ℂ (p k)).symm) (chartAt ℂ (p k) (p k)) * v k) := by
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source x₀) with hφdef
  obtain ⟨hφ, -⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source x₀)
  have hsrc : ∀ k, p k ∈ φ.source := fun k => hp (p k) (mem_points_mk.2 ⟨k, rfl⟩)
  have hc := HasMFDerivAt.comp p
    (mdifferentiableAt_atlas (I := 𝓘(ℂ, Fin d → ℂ)) (chart_mem_atlas _ x₀) hp).hasMFDerivAt
    (mdifferentiable_mk p).hasMFDerivAt
  refine (DFunLike.congr_fun hc.mfderiv v).symm.trans ?_
  set z₀ : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hz₀
  set g : (Fin d → ℂ) → Fin d → ℂ := fun z k => φ ((chartAt ℂ (p k)).symm (z k)) with hg
  have hk : ∀ k, HasFDerivAt (fun z : Fin d → ℂ => g z k)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv (φ ∘ (chartAt ℂ (p k)).symm) (z₀ k))).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k)) z₀ := fun k =>
    HasFDerivAt.comp (g := φ ∘ (chartAt ℂ (p k)).symm) (f := fun z : Fin d → ℂ => z k) z₀
      (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) hφ
        (mem_chart_source ℂ (p k)) (hsrc k)).1.hasDerivAt.hasFDerivAt
      (hasFDerivAt_apply k z₀)
  have hgd := hasFDerivAt_pi.2 hk
  have hgz : g z₀ = fun k => φ (p k) :=
    funext fun k => by simp [hg, hz₀, (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  have hw : writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
      (chartAt (Fin d → ℂ) x₀ ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) =
      rootCoefficients ∘ g := by
    funext z i
    refine Eq.trans ?_ (coefficients_mk _ _ i).symm
    exact coefficients_mk _ _ i
  have hrange : range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = univ :=
    eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hm : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (chartAt (Fin d → ℂ) x₀ ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) p :=
    hc.mdifferentiableAt
  rw [hm.mfderiv, hw, hrange, fderivWithin_univ]
  show fderiv ℂ (rootCoefficients ∘ g) z₀ v = _
  rw [fderiv_comp z₀ ((contDiff_rootCoefficients (d := d)).differentiable (by simp) _)
    hgd.differentiableAt, hgd.fderiv, hgz]
  refine congrArg (fderiv ℂ rootCoefficients _) (funext fun k => ?_)
  simp [hz₀, mul_comm]

/-- The quotient map reads a permuted vector at a permuted tuple as the vector at the tuple. -/
theorem mfderiv_mk_comp (σ : Equiv.Perm (Fin d)) (p : Fin d → S) (v : Fin d → ℂ) :
    (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) (p ∘ σ) (v ∘ σ) : Fin d → ℂ) =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) p v := by
  have hmk : mk (p ∘ σ) = mk p := ((mk_eq_mk_iff p (p ∘ σ)).2 ⟨σ, rfl⟩).symm
  have hp : mk p ∈ (chartAt (Fin d → ℂ) (mk p)).source := mem_chart_source _ _
  have h1 := mfderiv_chartAt_mk (x₀ := mk p) (p := p ∘ σ) (hmk.symm ▸ hp) (v ∘ σ)
  have h2 := mfderiv_chartAt_mk (x₀ := mk p) hp v
  have hcd : (chartAt (Fin d → ℂ) (mk p)).MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) :=
    mdifferentiable_chart _
  refine (hcd.mfderiv_injective hp) ?_
  rw [hmk] at h1
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact fderiv_rootCoefficients_comp σ
    (fun k => (Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk p)) :
      OpenPartialHomeomorph S ℂ) (p k))
    (fun k => deriv ((Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk p)) :
      OpenPartialHomeomorph S ℂ) ∘ (chartAt ℂ (p k)).symm) (chartAt ℂ (p k) (p k)) * v k)

variable {P : Fin d → S} {k₀ : Fin d} {h : ℂ → ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The disc moves the entry `k₀` of `P` along `ψ ∘ h` and keeps the others, the tuples having
distinct entries. -/
structure IsMovingPoint (ψ : ℂ → S) (O : Set ℂ) (h : ℂ → ℂ) (P : Fin d → S) (k₀ : Fin d)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop where
  isDisc : IsImmersedDisc ψ O
  continuousOn : ContinuousOn h (closedBall 0 1)
  mapsTo : MapsTo h (closedBall 0 1) O
  eq : ∀ z ∈ closedBall (0 : ℂ) 1, mk (update P k₀ (ψ (h z))) = diskExtension u z
  injective : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (update P k₀ (ψ (h z)))

/-- **The frame.**  The images of the vertical vector in the moving slot and of the coordinate
vectors in the others trivialise the tangent spaces along the disc. -/
theorem exists_isTrivialization (hM : IsMovingPoint ψ O h P k₀ u) :
    ∃ Ψ, IsTrivialization u Ψ ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k (τ : ℂ),
      Ψ z (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) (update P k₀ (ψ (h z))) (Pi.single k τ)) =
      Pi.single k (τ / update (1 : Fin d → ℂ) k₀ (readDeriv ψ (h z) I) k) := by
  classical
  let diag : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun e =>
    ContinuousLinearMap.pi fun k => e k • ContinuousLinearMap.proj k
  have hdiag : ∀ e v k, diag e v k = e k * v k := fun e v k => rfl
  set W : ℂ → Fin d → ℂ := fun z => update (1 : Fin d → ℂ) k₀ (readDeriv ψ (h z) I) with hW
  have hW0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, W z k ≠ 0 := fun z hz k => by
    rcases eq_or_ne k k₀ with rfl | hk
    · rw [hW]; simp [readDeriv_ne_zero hM.isDisc (hM.mapsTo hz) Complex.I_ne_zero]
    · simp [hW, hk]
  set A : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun z =>
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) (update P k₀ (ψ (h z))) with hA
  set B : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun z => A z * diag (W z) with hB
  have hunit : ∀ T : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), Injective T → IsUnit T := fun T hT =>
    ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hT, LinearMap.injective_iff_surjective (f := T.toLinearMap).1 hT⟩
  have hBu : ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (B z) := fun z hz =>
    hunit _ fun v v' hv => funext fun k => by
      have := congrFun ((bijective_mfderiv_mk (hM.injective z hz)).1 hv) k
      exact mul_left_cancel₀ (hW0 z hz k) this
  refine ⟨fun z => Ring.inverse (B z), fun z₀ hz₀ => ⟨⟨B z₀, ?_⟩, ?_⟩, fun z hz k τ => ?_⟩
  · exact Ring.mul_inverse_cancel _ (hBu z₀ hz₀)
  · set c₀ := chartAt (Fin d → ℂ) (diskExtension u z₀) with hc₀
    set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (diskExtension u z₀))
      with hφ
    have hφat : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
      (Classical.choose_spec
        (exists_mem_maximalAtlas_forall_mem_source (diskExtension u z₀))).1
    have hcu : ContinuousWithinAt (diskExtension u) (closedBall 0 1) z₀ :=
      MultiplicityUnique.continuousOn_diskExtension u z₀ hz₀
    have hev : ∀ᶠ z in 𝓝[closedBall 0 1] z₀, diskExtension u z ∈ c₀.source ∧
        z ∈ closedBall (0 : ℂ) 1 :=
      (hcu.eventually_mem (c₀.open_source.mem_nhds (mem_chart_source _ _))).and
        self_mem_nhdsWithin
    set e : ℂ → Fin d → ℂ := fun z =>
      update (fun k => deriv (φ ∘ (chartAt ℂ (P k)).symm) (chartAt ℂ (P k) (P k))) k₀
        (fderiv ℝ (fun w => φ (ψ w)) (h z) I) with he
    set N : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun z =>
      fderiv ℂ rootCoefficients (fun k => φ (update P k₀ (ψ (h z)) k)) * diag (e z) with hN
    have hsrc : ∀ z, diskExtension u z ∈ c₀.source → z ∈ closedBall (0 : ℂ) 1 →
        ∀ k, update P k₀ (ψ (h z)) k ∈ φ.source := fun z hz hzb k =>
      hz _ (by rw [← hM.eq z hzb]; exact mem_points_mk.2 ⟨k, rfl⟩)
    have hNB : ∀ z, diskExtension u z ∈ c₀.source → z ∈ closedBall (0 : ℂ) 1 →
        N z = (show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) from
          mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c₀ (diskExtension u z)) * B z := by
      intro z hz hzb
      refine ContinuousLinearMap.ext fun v => ?_
      rw [← hM.eq z hzb]
      refine Eq.trans ?_ (mfderiv_chartAt_mk ((hM.eq z hzb).symm ▸ hz) (diag (W z) v)).symm
      refine congrArg (fderiv ℂ rootCoefficients _) (funext fun k => ?_)
      show e z k * v k = _ * (W z k * v k)
      rcases eq_or_ne k k₀ with rfl | hk
      · simp only [he, hW, update_self]
        rw [(hasFDerivAt_chart_comp hM.isDisc hφat (hM.mapsTo hzb)
          (by simpa using hsrc z hz hzb k)).2 I, mul_assoc]
      · simp [he, hW, hk, hφ]
    have hinv : ∀ z, diskExtension u z ∈ c₀.source → z ∈ closedBall (0 : ℂ) 1 →
        (Ring.inverse (B z)).comp (show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) from
          mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c₀.symm (c₀ (diskExtension u z))) =
          Ring.inverse (N z) ∧ IsUnit (N z) := by
      intro z hz hzb
      have hd : c₀.MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) := mdifferentiable_chart _
      have hs := hd.symm_comp_deriv hz
      set T := (Ring.inverse (B z)).comp (show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) from
          mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c₀.symm (c₀ (diskExtension u z)))
      have hT : T * N z = 1 := by
        rw [hNB z hz hzb]
        refine ContinuousLinearMap.ext fun v => ?_
        refine Eq.trans ?_ (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hBu z hzb)) v)
        exact congrArg
          (fun q => (Ring.inverse (B z) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) q)
          (DFunLike.congr_fun hs (B z v))
      have hu : IsUnit (N z) := hunit _ fun v v' hv =>
        (DFunLike.congr_fun hT v).symm.trans ((congrArg T hv).trans (DFunLike.congr_fun hT v'))
      exact ⟨by rw [← mul_one T, ← Ring.mul_inverse_cancel _ hu, ← mul_assoc, hT, one_mul], hu⟩
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_
      (hev.mono fun z hz => (hinv z hz.1 hz.2).1) (hinv z₀ (mem_chart_source _ _) hz₀).1
    obtain ⟨U, hU⟩ := (hinv z₀ (mem_chart_source _ _) hz₀).2
    have hi : ContinuousAt Ring.inverse (N z₀) := hU ▸ NormedRing.inverse_continuousAt U
    refine hi.comp_continuousWithinAt (ContinuousWithinAt.mul ?_ ?_)
    · refine ((contDiff_rootCoefficients (d := d)).continuous_fderiv one_ne_zero).continuousAt
        |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun k => ?_)
      refine ContinuousAt.comp_continuousWithinAt
        (φ.continuousAt (hsrc z₀ (mem_chart_source _ _) hz₀ k)) ?_
      rcases eq_or_ne k k₀ with rfl | hk
      · simp only [update_self]
        exact ((hM.isDisc.contMDiffOn.continuousOn (h z₀) (hM.mapsTo hz₀)).comp
          (hM.continuousOn z₀ hz₀) hM.mapsTo)
      · simp only [update_of_ne hk]; exact continuousWithinAt_const
    · refine (LinearMap.continuous_of_finiteDimensional
        ({ toFun := diag
           map_add' := fun e e' => ContinuousLinearMap.ext fun v => funext fun k =>
             add_mul (e k) (e' k) (v k)
           map_smul' := fun c e => ContinuousLinearMap.ext fun v => funext fun k =>
             mul_assoc c (e k) (v k) } :
          (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_pi.2 fun k => ?_)
      rcases eq_or_ne k k₀ with rfl | hk
      · simp only [he, update_self]
        have hcd := (hasFDerivAt_chart_comp hM.isDisc hφat (hM.mapsTo hz₀)
          (by simpa using hsrc z₀ (mem_chart_source _ _) hz₀ k)).1
        exact ((ContinuousLinearMap.apply ℝ ℂ I).continuous.continuousAt.comp
          (hcd.continuousAt_fderiv one_ne_zero)).comp_continuousWithinAt
          (hM.continuousOn z₀ hz₀)
      · simp only [he, update_of_ne hk]; exact continuousWithinAt_const
  · have hk : Pi.single k τ = diag (W z) (Pi.single k (τ / W z k)) := funext fun j => by
      rw [hdiag]
      rcases eq_or_ne j k with rfl | hj
      · simp [mul_div_cancel₀ _ (hW0 z hz j)]
      · simp [hj]
    rw [hk]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hBu z hz)) _

variable {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

/-- Along an arc on which the moving velocity has the angle `α` in the frame and the other
velocities are fixed, `α` shifted by a constant is an angle of the tangent spaces. -/
theorem exists_isBoundaryAngle (hM : IsMovingPoint ψ O h P k₀ u)
    (hΨ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k (τ : ℂ),
      Ψ z (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) (update P k₀ (ψ (h z))) (Pi.single k τ)) =
      Pi.single k (τ / update (1 : Fin d → ℂ) k₀ (readDeriv ψ (h z) I) k))
    {c : Fin d → Set S} (σ : Equiv.Perm (Fin d)) {τ₀ : Fin d → ℂ} {t₀ t₁ : ℝ} {v : ℝ → ℂ}
    {α : ℝ → ℝ}
    (hrest : ∀ k, k ≠ k₀ → P k ∈ c (σ.symm k) ∧ IsTangentVector (c (σ.symm k)) (P k) (τ₀ k) ∧
      τ₀ k ≠ 0)
    (hmove : ∀ t ∈ Icc t₀ t₁, ψ (h (Complex.exp (t * I))) ∈ c (σ.symm k₀) ∧
      IsTangentVector (c (σ.symm k₀)) (ψ (h (Complex.exp (t * I))))
        (readDeriv ψ (h (Complex.exp (t * I))) (v t)) ∧ v t ≠ 0)
    (hαc : ContinuousOn α (Icc t₀ t₁))
    (hα : ∀ t ∈ Icc t₀ t₁,
      (readDeriv ψ (h (Complex.exp (t * I))) (v t) /
          readDeriv ψ (h (Complex.exp (t * I))) I) ^ 2 =
        (‖readDeriv ψ (h (Complex.exp (t * I))) (v t) /
          readDeriv ψ (h (Complex.exp (t * I))) I‖ ^ 2 : ℝ) * Complex.exp (α t * I)) :
    ∃ κ : ℝ, IsBoundaryAngle SymmetricProductSpace.mk c u Ψ t₀ t₁ fun t => α t + κ := by
  classical
  set C : ℂ := (Equiv.Perm.sign σ : ℤ) * ∏ k ∈ Finset.univ.erase k₀, τ₀ k with hC
  have hC0 : C ≠ 0 := mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign σ).ne_zero)
    (Finset.prod_ne_zero_iff.2 fun k hk => (hrest k (Finset.ne_of_mem_erase hk)).2.2)
  obtain ⟨κ, hκ⟩ := MaslovSplice.exists_angle_sq C
  set w : ℝ → ℂ := fun t => h (Complex.exp (t * I)) with hw
  set τ : ℝ → Fin d → ℂ := fun t => update τ₀ k₀ (readDeriv ψ (w t) (v t)) with hτ
  refine ⟨κ, hαc.add continuousOn_const, fun t => update P k₀ (ψ (w t)) ∘ σ,
    fun t => τ t ∘ σ, fun t => C * (readDeriv ψ (w t) (v t) / readDeriv ψ (w t) I),
    fun t ht => ?_⟩
  set z := Complex.exp (t * I) with hz
  have hzb : z ∈ closedBall (0 : ℂ) 1 := by simp [hz, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨hm1, hm2, hv0⟩ := hmove t ht
  refine ⟨((mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩).symm.trans (hM.eq z hzb), fun k => ?_, ?_, ?_, ?_⟩
  · by_cases hk : σ k = k₀
    · obtain rfl : k = σ.symm k₀ := by simp [← hk]
      simp only [Function.comp_apply, Equiv.apply_symm_apply, hτ, update_self]
      exact ⟨hm1, hm2⟩
    · have := hrest _ hk
      simp only [Equiv.symm_apply_apply] at this
      simp only [Function.comp_apply, hτ, update_of_ne hk]
      exact ⟨this.1, this.2.1⟩
  · set W := update (1 : Fin d → ℂ) k₀ (readDeriv ψ (w t) I) with hW
    have hmat : (Matrix.of fun i k : Fin d => Ψ z
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
          (mk : (Fin d → S) → SymmetricProductSpace S d) (update P k₀ (ψ (w t)) ∘ σ)
          (Pi.single k ((τ t ∘ σ) k))) i) =
        (Matrix.diagonal fun j => τ t j / W j).submatrix id σ := by
      ext i k
      have hs : (Pi.single k ((τ t ∘ σ) k) : Fin d → ℂ) = Pi.single (σ k) (τ t (σ k)) ∘ σ :=
        funext fun j => by
          rcases eq_or_ne j k with rfl | hj
          · simp
          · simp [hj]
      rw [Matrix.of_apply, hs, mfderiv_mk_comp, hΨ z hzb, Matrix.submatrix_apply, id,
        Matrix.diagonal_apply]
      rcases eq_or_ne i (σ k) with rfl | hi
      · simp [W, w, z]
      · simp [hi]
    refine Eq.trans ?_ (congrArg Matrix.det hmat).symm
    rw [Matrix.det_permute', Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      Finset.prod_congr rfl (fun k hk => show τ t k / W k = τ₀ k by
        simp [hτ, hW, Finset.ne_of_mem_erase hk])]
    simp [hC, hτ, hW]
    ring
  · exact mul_ne_zero hC0 (div_ne_zero (readDeriv_ne_zero hM.isDisc (hM.mapsTo hzb) hv0)
      (readDeriv_ne_zero hM.isDisc (hM.mapsTo hzb) Complex.I_ne_zero))
  · beta_reduce
    rw [mul_pow, hκ, hα t ht, norm_mul C, mul_pow, Complex.ofReal_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring

/-- **The index of a moving point.**  The other entries contribute nothing. -/
theorem hasMaslovIndex (hM : IsMovingPoint ψ O h P k₀ u) {a b : Fin d → Set S}
    {x y : SymmetricProductSpace S d} (σ : Equiv.Perm (Fin d)) {ta tb : Fin d → ℂ}
    (hrest : ∀ k, k ≠ k₀ → P k ∈ a k ∧ IsTangentVector (a k) (P k) (ta k) ∧ ta k ≠ 0 ∧
      P k ∈ b (σ.symm k) ∧ IsTangentVector (b (σ.symm k)) (P k) (tb k) ∧ tb k ≠ 0)
    {va vb : ℝ → ℂ} {α β : ℝ → ℝ}
    (ha : ∀ t ∈ Icc (-(π / 2)) (π / 2), ψ (h (Complex.exp (t * I))) ∈ a k₀ ∧
      IsTangentVector (a k₀) (ψ (h (Complex.exp (t * I))))
        (readDeriv ψ (h (Complex.exp (t * I))) (va t)) ∧ va t ≠ 0)
    (hαc : ContinuousOn α (Icc (-(π / 2)) (π / 2)))
    (hα : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      (readDeriv ψ (h (Complex.exp (t * I))) (va t) /
          readDeriv ψ (h (Complex.exp (t * I))) I) ^ 2 =
        (‖readDeriv ψ (h (Complex.exp (t * I))) (va t) /
          readDeriv ψ (h (Complex.exp (t * I))) I‖ ^ 2 : ℝ) * Complex.exp (α t * I))
    (hb : ∀ t ∈ Icc (π / 2) (3 * π / 2), ψ (h (Complex.exp (t * I))) ∈ b (σ.symm k₀) ∧
      IsTangentVector (b (σ.symm k₀)) (ψ (h (Complex.exp (t * I))))
        (readDeriv ψ (h (Complex.exp (t * I))) (vb t)) ∧ vb t ≠ 0)
    (hβc : ContinuousOn β (Icc (π / 2) (3 * π / 2)))
    (hβ : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      (readDeriv ψ (h (Complex.exp (t * I))) (vb t) /
          readDeriv ψ (h (Complex.exp (t * I))) I) ^ 2 =
        (‖readDeriv ψ (h (Complex.exp (t * I))) (vb t) /
          readDeriv ψ (h (Complex.exp (t * I))) I‖ ^ 2 : ℝ) * Complex.exp (β t * I))
    (hx : mk (update P k₀ (ψ (h (-I)))) = x) (hy : mk (update P k₀ (ψ (h I))) = y) {μ : ℤ}
    (hμ : 2 * π * μ = (α (π / 2) - α (-(π / 2))) + (β (3 * π / 2) - β (π / 2)) + 2 *
      (lineAngle (readDeriv ψ (h I) (va (π / 2))) (readDeriv ψ (h I) (vb (π / 2))) -
        lineAngle (readDeriv ψ (h (-I)) (va (-(π / 2))))
          (readDeriv ψ (h (-I)) (vb (3 * π / 2))))) :
    HasMaslovIndex SymmetricProductSpace.mk a b x y u μ := by
  classical
  obtain ⟨Ψ, hΨ, hΨv⟩ := exists_isTrivialization hM
  obtain ⟨κa, hA⟩ := exists_isBoundaryAngle hM hΨv (c := a) 1 (τ₀ := ta)
    (fun k hk => ⟨(hrest k hk).1, (hrest k hk).2.1, (hrest k hk).2.2.1⟩) ha hαc hα
  obtain ⟨κb, hB⟩ := exists_isBoundaryAngle hM hΨv (c := b) σ (τ₀ := tb)
    (fun k hk => ⟨(hrest k hk).2.2.2.1, (hrest k hk).2.2.2.2.1, (hrest k hk).2.2.2.2.2⟩) hb hβc hβ
  have hcorner : ∀ {w ea eb : ℂ}, h w ∈ O → ea ≠ 0 → eb ≠ 0 → ψ (h w) ∈ a k₀ →
      IsTangentVector (a k₀) (ψ (h w)) (readDeriv ψ (h w) ea) →
      IsTangentVector (b (σ.symm k₀)) (ψ (h w)) (readDeriv ψ (h w) eb) →
      IsCornerAngle SymmetricProductSpace.mk a b (mk (update P k₀ (ψ (h w))))
        (lineAngle (readDeriv ψ (h w) ea) (readDeriv ψ (h w) eb) +
          ∑ k ∈ Finset.univ.erase k₀, lineAngle (ta k) (tb k)) := by
    intro w ea eb hw hea heb hmem hta htb
    refine ⟨update P k₀ (ψ (h w)), update ta k₀ (readDeriv ψ (h w) ea),
      update tb k₀ (readDeriv ψ (h w) eb), rfl, fun k => ?_, ?_⟩
    · rcases eq_or_ne k k₀ with rfl | hk
      · simp only [update_self]
        exact ⟨hmem, hta, readDeriv_ne_zero hM.isDisc hw hea,
          MaslovUnique.isTangentVector_of_subset (subset_iUnion b (σ.symm k)) htb,
          readDeriv_ne_zero hM.isDisc hw heb⟩
      · obtain ⟨h1, h2, h3, -, h5, h6⟩ := hrest k hk
        simp only [update_of_ne hk]
        exact ⟨h1, h2, h3, MaslovUnique.isTangentVector_of_subset (subset_iUnion b _) h5, h6⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      simp only [update_self]
      exact congrArg _ (Finset.sum_congr rfl fun k hk => by
        simp [Finset.ne_of_mem_erase hk])
  have hπ := Real.pi_pos
  have hI : Complex.exp ((π / 2 : ℝ) * I) = I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  have hnI : Complex.exp ((-(π / 2) : ℝ) * I) = -I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hI, Complex.inv_I]
  have hnI' : Complex.exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring, Complex.ofReal_add, add_mul,
      Complex.exp_add, hnI]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨hx1, hx2, hx3⟩ := ha _ (left_mem_Icc.2 (by linarith))
  obtain ⟨-, hx5, hx6⟩ := hb _ (right_mem_Icc.2 (by linarith))
  obtain ⟨hy1, hy2, hy3⟩ := ha _ (right_mem_Icc.2 (by linarith))
  obtain ⟨-, hy5, hy6⟩ := hb _ (left_mem_Icc.2 (by linarith))
  rw [hnI] at hx1 hx2
  rw [hnI'] at hx5
  rw [hI] at hy1 hy2 hy5
  refine ⟨Ψ, _, _, _, _, hΨ, hA, hB, hx ▸ hcorner (hM.mapsTo (by simp)) hx3 hx6 hx1 hx2 hx5,
    hy ▸ hcorner (hM.mapsTo (by simp)) hy3 hy6 hy1 hy2 hy5, ?_⟩
  rw [hμ]
  ring

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The tuples of the disc hold a point exactly where an entry does. -/
theorem exists_apply_eq_iff
    (heq : ∀ z ∈ closedBall (0 : ℂ) 1,
      SymmetricProductSpace.mk (update P k₀ (ψ (h z))) = diskExtension u z) {w : S}
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (∃ p : Fin d → S, SymmetricProductSpace.mk p = diskExtension u z ∧ ∃ k, p k = w) ↔
      ∃ k, update P k₀ (ψ (h z)) k = w := by
  refine ⟨fun ⟨p, hp, k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨_, heq z hz, k, hk⟩⟩
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 ((heq z hz).trans hp.symm)
  exact ⟨σ k, by rw [← hk, hσ]; rfl⟩

omit [RiemannSurface S] [Nonempty S] in
/-- **A point passed once, positively.** -/
theorem hasMultiplicity_one (hM : IsMovingPoint ψ O h P k₀ u) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1)
    (honly : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (h z) = ψ (h z₀) → z = z₀)
    (hne : ∀ k, k ≠ k₀ → P k ≠ ψ (h z₀)) {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt h L z₀)
    (hdet : 0 < L.det) :
    HasMultiplicity SymmetricProductSpace.mk (ψ (h z₀)) u 1 := by
  classical
  have hz₀b : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₀.le
  refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [exists_apply_eq_iff hM.eq hz, Finset.mem_singleton]
    refine ⟨fun ⟨k, hk⟩ => honly z hz ?_, fun hzz => ⟨k₀, by simp [hzz]⟩⟩
    rcases eq_or_ne k k₀ with rfl | hne'
    · simpa using hk
    · exact absurd (by simpa [hne'] using hk) (hne k hne')
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨hz₀, fun p hp => ?_, fun z' => ψ (h z'), (readDeriv ψ (h z)).comp L, rfl, ?_, ?_,
      (hasFDerivAt_read hM.isDisc (hM.mapsTo hz₀b)).1.comp z hL, Or.inl rfl, ?_⟩
    · obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 ((hM.eq z hz₀b).trans hp.symm)
      refine ⟨σ.symm k₀, by simp [hσ], fun k hk => ?_⟩
      rw [hσ, Function.comp_apply] at hk
      by_contra hkne
      have hne' : σ k ≠ k₀ := fun e => hkne (by simp [← e])
      exact hne _ hne' (by simpa [hne'] using hk)
    · exact ContinuousAt.comp ((hM.isDisc.contMDiffOn.contMDiffAt
        (hM.isDisc.isOpen.mem_nhds (hM.mapsTo hz₀b))).continuousAt) hL.continuousAt
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with z' hz'
      exact ⟨_, hM.eq z' (ball_subset_closedBall hz'), k₀, update_self _ _ _⟩
    · rw [BP.det_comp, Int.cast_one, one_mul]
      exact mul_pos (hasFDerivAt_read hM.isDisc (hM.mapsTo hz₀b)).2 hdet

omit [RiemannSurface S] [Nonempty S] in
/-- **A point that is not passed.** -/
theorem hasMultiplicity_zero
    (heq : ∀ z ∈ closedBall (0 : ℂ) 1,
      SymmetricProductSpace.mk (update P k₀ (ψ (h z))) = diskExtension u z) {w : S}
    (hne : ∀ k, k ≠ k₀ → P k ≠ w) (havoid : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (h z) ≠ w) :
    HasMultiplicity SymmetricProductSpace.mk w u 0 := by
  refine ⟨∅, fun _ => 1, fun z hz => ?_, by simp, by simp⟩
  rw [exists_apply_eq_iff heq hz]
  simp only [Finset.notMem_empty, iff_false, not_exists]
  intro k
  rcases eq_or_ne k k₀ with rfl | hk
  · simpa using havoid z hz
  · simpa [hk] using hne k hk

end FloerAnalysis.MovingPoint
