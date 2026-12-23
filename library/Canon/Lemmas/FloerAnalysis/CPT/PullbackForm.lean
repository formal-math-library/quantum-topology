/-
The pullback of the symmetrised area form and of a symmetrised primitive by a map of a half plane.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LiftEval
import Canon.Lemmas.FloerAnalysis.CPT.SurfaceForms
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea

/-!
# Pullbacks to a half plane

Let `v` be a map of the half plane `{a ≤ s}` into a symmetric product, near a point where its
values have distinct entries.  Locally it is given by maps `r_k` into the surface, so the
pullback of the form induced by `η × ⋯ × η` and that of the one-form induced by `lam × ⋯ × lam`
are sums of pullbacks to the plane.  If `dlam = η` in charts, the first is the exterior derivative
of the second.

## Main definitions and results

* `FloerAnalysis.halfDeriv a v z`: the derivative within the half plane.
* `FloerAnalysis.pullArea g a v`, `FloerAnalysis.pullOne lam a e v`: the two pullbacks.
* `FloerAnalysis.IsAreaPrimitive g O lam`: `lam` is smooth on `O` with `dlam = η` there.
* `FloerAnalysis.exists_chartLift`: the local maps into the plane and the two sums.
* `FloerAnalysis.pullArea_eq_curl`: the pullback of `η` is the exterior derivative.
* `FloerAnalysis.continuousWithinAt_pullArea`, `FloerAnalysis.continuousWithinAt_pullOne`.
-/

open Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace

/-- The closed half plane `{a ≤ s}`. -/
def halfPlane (a : ℝ) : Set (ℝ × ℝ) := Ici a ×ˢ univ

/-- Membership of the half plane. -/
theorem mem_halfPlane {a : ℝ} {z : ℝ × ℝ} : z ∈ halfPlane a ↔ a ≤ z.1 := by
  simp [halfPlane]

/-- Derivatives within a half plane are unique. -/
theorem uniqueDiffOn_halfPlane (a : ℝ) : UniqueDiffOn ℝ (halfPlane a) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

/-- A neighbourhood met with the half plane is a neighbourhood within it. -/
theorem inter_halfPlane_mem {a : ℝ} {N : Set (ℝ × ℝ)} {z : ℝ × ℝ} (h : N ∈ 𝓝 z) :
    N ∩ halfPlane a ∈ 𝓝[halfPlane a] z :=
  inter_mem (nhdsWithin_le_nhds h) self_mem_nhdsWithin

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

variable [RiemannSurface S]

/-- The one-form `lam` is smooth on the open set `O` and its exterior derivative there is the
area form of the metric `g`, in every chart. -/
structure IsAreaPrimitive
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (O : Set S) (lam : S → ℂ →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen O
  contDiffOn : ∀ c : S,
    ContDiffOn ℝ ∞ (CPT.formPullback lam (chartAt ℂ c).symm)
      ((chartAt ℂ c).target ∩ (chartAt ℂ c).symm ⁻¹' O)
  curl : ∀ c : S, ∀ y ∈ (chartAt ℂ c).target ∩ (chartAt ℂ c).symm ⁻¹' O,
    CPT.planarCurl (CPT.formPullback lam (chartAt ℂ c).symm) y = chartArea g c y

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
  fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The area form on two tangent vectors given in the chart at `c`. -/
theorem inner_chartSymm_eq (hg : IsInvariantI g) {c : S} {y : ℂ}
    (hy : y ∈ (chartAt ℂ c).target) (A B : ℂ) :
    metricAt g ((chartAt ℂ c).symm y) (Complex.I * CPT.mapJac (chartAt ℂ c).symm y A)
        (CPT.mapJac (chartAt ℂ c).symm y B) =
      chartArea g c y * (conj A * B).im := by
  set φ := chartAt ℂ c with hφ
  set T : ℂ →L[ℝ] ℂ := CPT.mapJac (chartAt ℂ c).symm y with hT
  set M : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight A + Complex.imCLM.smulRight B with hM
  set f : ℂ → S := fun w => φ.symm (y + M w) with hf
  have hline : HasFDerivAt (fun w : ℂ => y + M w) M (0 : ℂ) := M.hasFDerivAt.const_add y
  have hy0 : y + M 0 = y := by simp
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y :=
    (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).symm.mdifferentiableAt hy
  have hfd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (0 : ℂ) (T.comp M) := by
    refine HasMFDerivAt.comp (g := φ.symm) (f := fun w : ℂ => y + M w) (0 : ℂ) ?_
      hline.hasMFDerivAt
    rw [hy0]
    exact hsymm.hasMFDerivAt
  have hf0 : f 0 = φ.symm y := by simp [hf]
  have h := areaJacobian_eq_chartArea_mul (g := g) hg hfd.mdifferentiableAt (c := c)
    (by rw [hf0]; exact φ.map_target hy)
  have hev : (fun w => φ (f w)) =ᶠ[𝓝 (0 : ℂ)] fun w => y + M w := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (by rw [hy0]; exact hy))] with w hw
    exact φ.right_inv hw
  rw [hev.fderiv_eq, hline.fderiv, det_eq_im_conj_mul, areaJacobian, hf0, ← hφ,
    φ.right_inv hy, show derivAt f 0 = T.comp M from hfd.mfderiv] at h
  simpa [hM] using h

variable [Nonempty S] {d : ℕ}

/-- The derivative of a map of the plane within the half plane `{a ≤ s}`. -/
def halfDeriv (a : ℝ) (v : ℝ × ℝ → SymmetricProductSpace S d) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] (Fin d → ℂ) :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (halfPlane a) z

variable (g) in
/-- The pullback of the form induced by `η × ⋯ × η`, on `(∂/∂s, ∂/∂t)`. -/
def pullArea (a : ℝ) (v : ℝ × ℝ → SymmetricProductSpace S d) (z : ℝ × ℝ) : ℝ :=
  liftEval (fun p A B => metricAt g p (Complex.I * A) B) (v z) (halfDeriv a v z (1, 0))
    (halfDeriv a v z (0, 1))

/-- The pullback of the one-form induced by `lam × ⋯ × lam`, on the vector `e`. -/
def pullOne (lam : S → ℂ →L[ℝ] ℝ) (a : ℝ) (e : ℝ × ℝ)
    (v : ℝ × ℝ → SymmetricProductSpace S d) (z : ℝ × ℝ) : ℝ :=
  liftEval (fun p A _ => lam p A) (v z) (halfDeriv a v z e) (halfDeriv a v z e)

variable {a : ℝ} {v : ℝ × ℝ → SymmetricProductSpace S d} {U : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}

/-- **The chart lift.**  Near a point of the half plane at which `v` has distinct entries there
are maps `R k` into the charts at these entries, smooth within the half plane, through which
every symmetrised form pulls back as a sum. -/
theorem exists_chartLift (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a))
    (hz₀ : z₀ ∈ U ∩ halfPlane a) {p₀ : Fin d → S} (hp₀ : Function.Injective p₀)
    (hmk : mk p₀ = v z₀) :
    ∃ (N : Set (ℝ × ℝ)) (R : Fin d → ℝ × ℝ → ℂ), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ U ∧
      (∀ k, R k z₀ = chartAt ℂ (p₀ k) (p₀ k)) ∧
      (∀ k, ContDiffOn ℝ ∞ (R k) (N ∩ halfPlane a)) ∧
      (∀ k, ∀ z ∈ N ∩ halfPlane a, R k z ∈ (chartAt ℂ (p₀ k)).target) ∧
      ∀ z ∈ N ∩ halfPlane a,
        mk (fun k => (chartAt ℂ (p₀ k)).symm (R k z)) = v z ∧
        Function.Injective (fun k => (chartAt ℂ (p₀ k)).symm (R k z)) ∧
        ∀ e, mkDeriv (fun k => (chartAt ℂ (p₀ k)).symm (R k z))
          (fun k => CPT.mapJac (chartAt ℂ (p₀ k)).symm (R k z)
            (fderivWithin ℝ (R k) (halfPlane a) z e)) = halfDeriv a v z e := by
  obtain ⟨W, σ, hWo, hW, hσ0, hσs, hσW, hσd⟩ := exists_localSection hp₀
  have hopen : ∃ N, IsOpen N ∧ z₀ ∈ N ∧ N ⊆ U ∧ ∀ z ∈ N ∩ halfPlane a,
      v z ∈ W ∧ ∀ k, σ (v z) k ∈ (chartAt ℂ (p₀ k)).source := by
    have hvc : ContinuousWithinAt v (halfPlane a) z₀ :=
      ((hv.continuousOn z₀ hz₀).mono_of_mem_nhdsWithin
        (inter_halfPlane_mem (hU.mem_nhds hz₀.1)))
    have h₁ : ∀ᶠ z in 𝓝[halfPlane a] z₀,
        v z ∈ W ∧ ∀ k, σ (v z) k ∈ (chartAt ℂ (p₀ k)).source := by
      refine (hvc.eventually_mem (hWo.mem_nhds (hmk ▸ hW))).and (eventually_all.2 fun k => ?_)
      have hσc : ContinuousAt (fun x => σ x k) (v z₀) :=
        ((hσs k).continuousOn.continuousAt (hWo.mem_nhds (hmk ▸ hW)))
      exact (hσc.comp_continuousWithinAt hvc).eventually_mem
        ((chartAt ℂ (p₀ k)).open_source.mem_nhds
          (by simp only [Function.comp_apply, ← hmk, hσ0]; exact mem_chart_source ℂ _))
    obtain ⟨N, hNo, hzN, hN⟩ := mem_nhdsWithin.1 h₁
    exact ⟨N ∩ U, hNo.inter hU, ⟨hzN, hz₀.1⟩, inter_subset_right,
      fun z hz => hN ⟨hz.1.1, hz.2⟩⟩
  obtain ⟨N, hNo, hzN, hNU, hN⟩ := hopen
  set R : Fin d → ℝ × ℝ → ℂ := fun k z => chartAt ℂ (p₀ k) (σ (v z) k) with hR
  have hRs : ∀ k, ContDiffOn ℝ ∞ (R k) (N ∩ halfPlane a) := fun k => by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p₀ k)).comp
      ((hσs k).comp (hv.mono (inter_subset_inter_left _ hNU)) fun z hz => (hN z hz).1)
      fun z hz => (hN z hz).2 k
  refine ⟨N, R, hNo, hzN, hNU, fun k => ?_, hRs,
    fun k z hz => (chartAt ℂ (p₀ k)).map_source ((hN z hz).2 k), fun z hz => ?_⟩
  · simp [hR, ← hmk, hσ0]
  obtain ⟨hzW, hzs⟩ := hN z hz
  have hpt : (fun k => (chartAt ℂ (p₀ k)).symm (R k z)) = σ (v z) :=
    funext fun k => (chartAt ℂ (p₀ k)).left_inv (hzs k)
  rw [hpt]
  refine ⟨(hσW _ hzW).1, (hσW _ hzW).2, fun e => ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (halfPlane a) z :=
    (uniqueDiffOn_halfPlane a z hz.2).uniqueMDiffWithinAt
  have hmem : N ∩ halfPlane a ∈ 𝓝[halfPlane a] z :=
    inter_halfPlane_mem (hNo.mem_nhds hz.1)
  have hvd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (halfPlane a) z :=
    ((hv.mono (inter_subset_inter_left _ hNU)) z hz).mdifferentiableWithinAt (by simp)
      |>.mono_of_mem_nhdsWithin hmem
  have key : ∀ k, CPT.mapJac (chartAt ℂ (p₀ k)).symm (R k z)
      (fderivWithin ℝ (R k) (halfPlane a) z e) =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y => σ y k) (v z) : (Fin d → ℂ) →L[ℝ] ℂ)
        (halfDeriv a v z e) := fun k => by
    have hσd' : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y => σ y k) (v z) :=
      ((hσs k).contMDiffAt (hWo.mem_nhds hzW)).mdifferentiableAt (by simp)
    have h₁ := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ × ℝ)) (s := halfPlane a)
      (g := fun y => σ y k) (f := v) (x := z) hσd' hvd hu
    have hev : (fun y => σ y k) ∘ v =ᶠ[𝓝[halfPlane a] z]
        (chartAt ℂ (p₀ k)).symm ∘ R k := by
      filter_upwards [hmem] with w hw
      exact ((chartAt ℂ (p₀ k)).left_inv ((hN w hw).2 k)).symm
    rw [hev.mfderivWithin_eq_of_mem hz.2] at h₁
    have hRd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (R k) (halfPlane a) z :=
      (((hRs k z hz).contMDiffWithinAt).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        hmem
    have h₂ := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ × ℝ)) (s := halfPlane a)
      (g := (chartAt ℂ (p₀ k)).symm) (f := R k) (x := z)
      ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) (p₀ k)).symm.mdifferentiableAt
        ((chartAt ℂ (p₀ k)).map_source (hzs k))) hRd hu
    rw [h₂, mfderivWithin_eq_fderivWithin] at h₁
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L e) h₁
  simp only [key]
  exact hσd _ hzW _

/-- The two pullbacks as sums over the chart lift. -/
theorem exists_chartSums (hg : IsInvariantI g) (lam : S → ℂ →L[ℝ] ℝ) (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a))
    (hz₀ : z₀ ∈ U ∩ halfPlane a) {p₀ : Fin d → S} (hp₀ : Function.Injective p₀)
    (hmk : mk p₀ = v z₀) :
    ∃ (N : Set (ℝ × ℝ)) (R : Fin d → ℝ × ℝ → ℂ), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ U ∧
      (∀ k, R k z₀ = chartAt ℂ (p₀ k) (p₀ k)) ∧
      (∀ k, ContDiffOn ℝ ∞ (R k) (N ∩ halfPlane a)) ∧
      (∀ k, ∀ z ∈ N ∩ halfPlane a, R k z ∈ (chartAt ℂ (p₀ k)).target) ∧
      (∀ k, ∀ z ∈ N ∩ halfPlane a, (chartAt ℂ (p₀ k)).symm (R k z) ∈ points (v z)) ∧
      (∀ z ∈ N ∩ halfPlane a, pullArea g a v z = ∑ k, chartArea g (p₀ k) (R k z) *
        (conj (fderivWithin ℝ (R k) (halfPlane a) z (1, 0)) *
          fderivWithin ℝ (R k) (halfPlane a) z (0, 1)).im) ∧
      ∀ z ∈ N ∩ halfPlane a, ∀ e, pullOne lam a e v z =
        ∑ k, CPT.formPullback lam (chartAt ℂ (p₀ k)).symm (R k z)
          (fderivWithin ℝ (R k) (halfPlane a) z e) := by
  obtain ⟨N, R, hNo, hzN, hNU, hR0, hRs, hRt, hlift⟩ := exists_chartLift hU hv hz₀ hp₀ hmk
  refine ⟨N, R, hNo, hzN, hNU, hR0, hRs, hRt,
    fun k z hz => by rw [← (hlift z hz).1]; exact mem_points_mk.2 ⟨k, rfl⟩, fun z hz => ?_,
    fun z hz e => ?_⟩
  · obtain ⟨hz₁, hinj, hd⟩ := hlift z hz
    rw [pullArea, liftEval_eq hz₁ hinj (hd _) (hd _)]
    exact Finset.sum_congr rfl fun k _ => inner_chartSymm_eq hg (hRt k z hz) _ _
  · obtain ⟨hz₁, hinj, hd⟩ := hlift z hz
    rw [pullOne, liftEval_eq hz₁ hinj (hd e) (hd e)]
    rfl

/-- The pullback of `η × ⋯ × η` is continuous within the half plane. -/
theorem continuousWithinAt_pullArea (hg : IsInvariantI g) (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a))
    (hz₀ : z₀ ∈ U ∩ halfPlane a) (hnd : (points (v z₀)).Nodup) :
    ContinuousWithinAt (pullArea g a v) (halfPlane a) z₀ := by
  obtain ⟨p₀, hp⟩ := mk_surjective (v z₀)
  obtain ⟨N, R, hNo, hzN, -, -, hRs, hRt, -, hA, -⟩ := exists_chartSums hg (fun _ => 0) hU hv hz₀
    (nodup_points_mk.1 (hp ▸ hnd)) hp
  have hmem : N ∩ halfPlane a ∈ 𝓝[halfPlane a] z₀ := inter_halfPlane_mem (hNo.mem_nhds hzN)
  refine ((ContinuousOn.congr ?_ hA) z₀ ⟨hzN, hz₀.2⟩).mono_of_mem_nhdsWithin hmem
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hD : ContinuousOn (fderivWithin ℝ (R k) (halfPlane a)) (N ∩ halfPlane a) := by
    refine ((hRs k).continuousOn_fderivWithin (inter_comm (halfPlane a) N ▸
      (uniqueDiffOn_halfPlane a).inter hNo) (by simp)).congr fun z hz => ?_
    rw [inter_comm, fderivWithin_inter (hNo.mem_nhds hz.1)]
  exact ((continuousOn_chartArea (g := g) (p₀ k)).comp (hRs k).continuousOn (hRt k)).mul
    (Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn
      (hD.clm_apply continuousOn_const)).mul (hD.clm_apply continuousOn_const)))

/-- The pullback of `lam × ⋯ × lam` is continuous within the half plane. -/
theorem continuousWithinAt_pullOne (hg : IsInvariantI g) {O : Set S} {lam : S → ℂ →L[ℝ] ℝ}
    (hlam : IsAreaPrimitive g O lam) (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a))
    (hz₀ : z₀ ∈ U ∩ halfPlane a) (hnd : (points (v z₀)).Nodup)
    (hO : ∀ z ∈ U ∩ halfPlane a, ∀ p ∈ points (v z), p ∈ O) (e : ℝ × ℝ) :
    ContinuousWithinAt (pullOne lam a e v) (halfPlane a) z₀ := by
  obtain ⟨p₀, hp⟩ := mk_surjective (v z₀)
  obtain ⟨N, R, hNo, hzN, hNU, -, hRs, hRt, hRp, -, hP⟩ := exists_chartSums hg lam hU hv hz₀
    (nodup_points_mk.1 (hp ▸ hnd)) hp
  have hmem : N ∩ halfPlane a ∈ 𝓝[halfPlane a] z₀ := inter_halfPlane_mem (hNo.mem_nhds hzN)
  refine ((ContinuousOn.congr ?_ fun z hz => hP z hz e) z₀ ⟨hzN, hz₀.2⟩).mono_of_mem_nhdsWithin
    hmem
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hD : ContinuousOn (fderivWithin ℝ (R k) (halfPlane a)) (N ∩ halfPlane a) := by
    refine ((hRs k).continuousOn_fderivWithin (inter_comm (halfPlane a) N ▸
      (uniqueDiffOn_halfPlane a).inter hNo) (by simp)).congr fun z hz => ?_
    rw [inter_comm, fderivWithin_inter (hNo.mem_nhds hz.1)]
  exact (((hlam.contDiffOn (p₀ k)).continuousOn.comp (hRs k).continuousOn fun z hz =>
    ⟨hRt k z hz, hO z ⟨hNU hz.1, hz.2⟩ _ (hRp k z hz)⟩)).clm_apply
      (hD.clm_apply continuousOn_const)

/-- The value of the exterior derivative of a pulled back form on the coordinate vectors. -/
theorem fderiv_pullback_sub_eq {L : ℂ → ℂ →L[ℝ] ℝ} {R : ℝ × ℝ → ℂ} {z : ℝ × ℝ}
    (hL : DifferentiableAt ℝ L (R z)) (hR : ContDiffAt ℝ 2 R z) :
    DifferentiableAt ℝ (fun w => L (R w) (fderiv ℝ R w (1, 0))) z ∧
    DifferentiableAt ℝ (fun w => L (R w) (fderiv ℝ R w (0, 1))) z ∧
    fderiv ℝ (fun w => L (R w) (fderiv ℝ R w (0, 1))) z (1, 0) -
        fderiv ℝ (fun w => L (R w) (fderiv ℝ R w (1, 0))) z (0, 1) =
      CPT.planarCurl L (R z) * (conj (fderiv ℝ R z (1, 0)) * fderiv ℝ R z (0, 1)).im := by
  have hR1 : DifferentiableAt ℝ R z := hR.differentiableAt (by norm_num)
  have hDR : DifferentiableAt ℝ (fderiv ℝ R) z :=
    (hR.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hLR : HasFDerivAt (fun w => L (R w)) ((fderiv ℝ L (R z)).comp (fderiv ℝ R z)) z :=
    hL.hasFDerivAt.comp z hR1.hasFDerivAt
  have h := fun e : ℝ × ℝ => hLR.clm_apply (hDR.hasFDerivAt.clm_apply (hasFDerivAt_const e z))
  refine ⟨(h (1, 0)).differentiableAt, (h (0, 1)).differentiableAt, ?_⟩
  have hsym : fderiv ℝ (fderiv ℝ R) z (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ R) z (0, 1) (1, 0) :=
    hR.isSymmSndFDerivAt (by simp) _ _
  rw [(h (1, 0)).fderiv, (h (0, 1)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add]
  rw [hsym, CPT.planarCurl]
  have key := CPT.sub_eq_mul_sub (fderiv ℝ L (R z)) (fderiv ℝ R z (1, 0)) (fderiv ℝ R z (0, 1))
  have him : (conj (fderiv ℝ R z (1, 0)) * fderiv ℝ R z (0, 1)).im =
      (fderiv ℝ R z (1, 0)).re * (fderiv ℝ R z (0, 1)).im -
        (fderiv ℝ R z (1, 0)).im * (fderiv ℝ R z (0, 1)).re := by
    simp [Complex.mul_im]; ring
  rw [him]
  linarith

/-- **The pullback of the area form is the exterior derivative of the pullback of a primitive**
at the points inside the half plane whose images have distinct entries. -/
theorem pullArea_eq_curl (hg : IsInvariantI g) {O : Set S} {lam : S → ℂ →L[ℝ] ℝ}
    (hlam : IsAreaPrimitive g O lam) (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a))
    (hzU : z₀ ∈ U) (hz : a < z₀.1) (hnd : (points (v z₀)).Nodup)
    (hO : ∀ z ∈ U ∩ halfPlane a, ∀ p ∈ points (v z), p ∈ O) :
    DifferentiableAt ℝ (pullOne lam a (1, 0) v) z₀ ∧
    DifferentiableAt ℝ (pullOne lam a (0, 1) v) z₀ ∧
    pullArea g a v z₀ = fderiv ℝ (pullOne lam a (0, 1) v) z₀ (1, 0) -
      fderiv ℝ (pullOne lam a (1, 0) v) z₀ (0, 1) := by
  have hz₀ : z₀ ∈ U ∩ halfPlane a := ⟨hzU, mem_halfPlane.2 hz.le⟩
  obtain ⟨p₀, hp⟩ := mk_surjective (v z₀)
  obtain ⟨N, R, hNo, hzN, hNU, -, hRs, hRt, hRp, hA, hP⟩ := exists_chartSums hg lam hU hv hz₀
    (nodup_points_mk.1 (hp ▸ hnd)) hp
  have hin : ∀ w : ℝ × ℝ, a < w.1 → halfPlane a ∈ 𝓝 w := fun w hw =>
    mem_of_superset ((isOpen_Ioi.preimage continuous_fst).mem_nhds hw)
      fun y hy => mem_halfPlane.2 (le_of_lt hy)
  have hnhds : N ∩ {w : ℝ × ℝ | a < w.1} ∈ 𝓝 z₀ :=
    inter_mem (hNo.mem_nhds hzN) ((isOpen_Ioi.preimage continuous_fst).mem_nhds hz)
  have hR2 : ∀ k, ContDiffAt ℝ 2 (R k) z₀ := fun k =>
    ((hRs k).contDiffAt (inter_mem (hNo.mem_nhds hzN) (hin z₀ hz))).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hL : ∀ k, DifferentiableAt ℝ (CPT.formPullback lam (chartAt ℂ (p₀ k)).symm) (R k z₀) :=
    fun k => by
    have hopen : IsOpen ((chartAt ℂ (p₀ k)).target ∩ (chartAt ℂ (p₀ k)).symm ⁻¹' O) :=
      (chartAt ℂ (p₀ k)).isOpen_inter_preimage_symm hlam.isOpen
    exact ((hlam.contDiffOn (p₀ k)).differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds ⟨hRt k z₀ ⟨hzN, hz₀.2⟩, hO z₀ hz₀ _ (hRp k z₀ ⟨hzN, hz₀.2⟩)⟩)
  have heq : ∀ e, pullOne lam a e v =ᶠ[𝓝 z₀]
      fun w => ∑ k, CPT.formPullback lam (chartAt ℂ (p₀ k)).symm (R k w)
        (fderiv ℝ (R k) w e) := fun e => by
    filter_upwards [hnhds] with w hw
    rw [hP w ⟨hw.1, mem_halfPlane.2 hw.2.le⟩ e]
    simp only [fderivWithin_of_mem_nhds (hin w hw.2)]
  have hk := fun k => fderiv_pullback_sub_eq (hL k) (hR2 k)
  have h₁ : DifferentiableAt ℝ
      (fun w => ∑ k, CPT.formPullback lam (chartAt ℂ (p₀ k)).symm (R k w)
        (fderiv ℝ (R k) w (1, 0))) z₀ :=
    DifferentiableAt.fun_sum fun k _ => (hk k).1
  have h₂ : DifferentiableAt ℝ
      (fun w => ∑ k, CPT.formPullback lam (chartAt ℂ (p₀ k)).symm (R k w)
        (fderiv ℝ (R k) w (0, 1))) z₀ :=
    DifferentiableAt.fun_sum fun k _ => (hk k).2.1
  refine ⟨h₁.congr_of_eventuallyEq (heq _), h₂.congr_of_eventuallyEq (heq _), ?_⟩
  rw [(heq _).fderiv_eq, (heq _).fderiv_eq, hA z₀ ⟨hzN, hz₀.2⟩,
    fderiv_fun_sum fun k _ => (hk k).2.1, fderiv_fun_sum fun k _ => (hk k).1]
  simp only [sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hk k).2.2, hlam.curl (p₀ k) (R k z₀) ⟨hRt k z₀ ⟨hzN, hz₀.2⟩,
    hO z₀ hz₀ _ (hRp k z₀ ⟨hzN, hz₀.2⟩)⟩]
  simp only [fderivWithin_of_mem_nhds (hin z₀ hz)]

end FloerAnalysis
