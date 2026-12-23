/-
Isotopies which squeeze a disc of a surface towards its centre.
-/
import Canon.Lemmas.Clasper.RootedSlab.FamilyIsotopy
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial squeezes

In the coordinates of an interior disc with centre `c` the radial squeeze multiplies `z - c` by a
factor which is `k` within distance `r` of the centre and `1` beyond distance `R`; run in time it
is an isotopy of the surface supported in the disc.

## Main definitions

* `DefectTQFT.Net.squeezeFactor`, `DefectTQFT.Net.squeeze`: the squeeze of the plane.

## Main results

* `DefectTQFT.Net.Disc.exists_squeeze`: the isotopy of the surface.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.Net

/-- The factor of the squeeze at time `s` at the squared distance `u` from the centre. -/
def squeezeFactor (r R k s u : ℝ) : ℝ :=
  1 + Real.smoothTransition s * (k - 1) *
    (1 - Real.smoothTransition ((u - r ^ 2) / (R ^ 2 - r ^ 2)))

/-- The radial squeeze of the plane about `c`. -/
def squeeze (c : Plane) (r R k s : ℝ) (z : Plane) : Plane :=
  c + squeezeFactor r R k s (‖z - c‖ ^ 2) • (z - c)

variable {c : Plane} {r R k : ℝ}

/-- The factor is smooth. -/
theorem contDiff_squeezeFactor :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => squeezeFactor r R k p.1 p.2 :=
  contDiff_const.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub contDiff_const).div_const _))))

/-- The squeeze is smooth in time and point together. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ fun p : ℝ × Plane => squeeze c r R k p.1 p.2 :=
  contDiff_const.add ((contDiff_squeezeFactor.comp (contDiff_fst.prodMk
    ((contDiff_snd.sub contDiff_const).norm_sq ℝ))).smul (contDiff_snd.sub contDiff_const))

/-- The factor is at least `k`. -/
theorem le_squeezeFactor (hk : k ≤ 1) (s u : ℝ) : k ≤ squeezeFactor r R k s u := by
  set σ := Real.smoothTransition s
  set T := Real.smoothTransition ((u - r ^ 2) / (R ^ 2 - r ^ 2))
  have h1 : σ * (1 - T) ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (sub_le_self _ (Real.smoothTransition.nonneg _))
  show k ≤ 1 + σ * (k - 1) * (1 - T)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hk)]

/-- The factor increases with the distance. -/
theorem monotone_squeezeFactor (hr : 0 < r) (hrR : r < R) (hk : k ≤ 1) (s : ℝ) :
    Monotone (squeezeFactor r R k s) := by
  intro u v huv
  have hT : Real.smoothTransition ((u - r ^ 2) / (R ^ 2 - r ^ 2)) ≤
      Real.smoothTransition ((v - r ^ 2) / (R ^ 2 - r ^ 2)) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by nlinarith))
  simp only [squeezeFactor]
  nlinarith [mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 hk))
    (sub_nonneg.2 hT)]

/-- Within distance `r` the factor does not depend on the point. -/
theorem squeezeFactor_of_le (hrR : r ^ 2 < R ^ 2) {s u : ℝ} (hu : u ≤ r ^ 2) :
    squeezeFactor r R k s u = 1 + Real.smoothTransition s * (k - 1) := by
  rw [squeezeFactor, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero, mul_one]

/-- Beyond distance `R` the squeeze rests. -/
theorem squeeze_of_le (hr : 0 < r) (hrR : r < R) (s : ℝ) {z : Plane} (hz : R ≤ dist z c) :
    squeeze c r R k s z = z := by
  have hu : R ^ 2 ≤ ‖z - c‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ (by linarith) hz 2
  rw [squeeze, squeezeFactor, Real.smoothTransition.one_of_one_le
    ((one_le_div (by nlinarith)).2 (by linarith)), sub_self, mul_zero, add_zero, one_smul,
    add_sub_cancel]

/-- The distance from the centre after the squeeze. -/
theorem dist_squeeze (hk0 : 0 < k) (hk : k ≤ 1) (s : ℝ) (z : Plane) :
    dist (squeeze c r R k s z) c = squeezeFactor r R k s (dist z c ^ 2) * dist z c := by
  rw [squeeze, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hk0.trans_le (le_squeezeFactor hk s _)), ← dist_eq_norm]

/-- The squeezed distance increases with the distance. -/
theorem strictMonoOn_squeezedDist (hr : 0 < r) (hrR : r < R) (hk0 : 0 < k) (hk : k ≤ 1) (s : ℝ) :
    StrictMonoOn (fun ρ => squeezeFactor r R k s (ρ ^ 2) * ρ) (Ici 0) := by
  intro ρ hρ ρ' hρ' hlt
  have h1 := monotone_squeezeFactor hr hrR hk s
    (pow_le_pow_left₀ (mem_Ici.1 hρ) hlt.le 2)
  have h2 := hk0.trans_le (le_squeezeFactor (r := r) (R := R) hk s (ρ ^ 2))
  show _ * ρ < _ * ρ'
  nlinarith [mem_Ici.1 hρ]

/-- The squeeze is injective. -/
theorem injective_squeeze (hr : 0 < r) (hrR : r < R) (hk0 : 0 < k) (hk : k ≤ 1) (s : ℝ) :
    Function.Injective (squeeze c r R k s) := by
  intro z w h
  have hd : dist z c = dist w c := (strictMonoOn_squeezedDist hr hrR hk0 hk s).injOn
    (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg)
    ((dist_squeeze hk0 hk s z).symm.trans ((congrArg (dist · c) h).trans (dist_squeeze hk0 hk s w)))
  simp only [squeeze, dist_eq_norm] at h hd
  rw [hd, add_right_inj] at h
  exact sub_left_injective (smul_right_injective Plane
    (hk0.trans_le (le_squeezeFactor hk s _)).ne' h)

/-- The differentials of the squeeze are injective. -/
theorem injective_fderiv_squeeze (hr : 0 < r) (hrR : r < R) (hk0 : 0 < k) (hk : k ≤ 1) (s : ℝ)
    (z : Plane) : Function.Injective (fderiv ℝ (squeeze c r R k s) z) := by
  set m := squeezeFactor r R k s
  have hm : HasDerivAt m (deriv m (‖z - c‖ ^ 2)) (‖z - c‖ ^ 2) :=
    ((contDiff_squeezeFactor.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt
  have hm0 : 0 ≤ deriv m (‖z - c‖ ^ 2) := (monotone_squeezeFactor hr hrR hk s).deriv_nonneg
  have hpos : 0 < m (‖z - c‖ ^ 2) := hk0.trans_le (le_squeezeFactor hk s _)
  have hsub : HasFDerivAt (fun w : Plane => w - c) (ContinuousLinearMap.id ℝ Plane) z :=
    (hasFDerivAt_id z).sub_const c
  have hu := hm.comp_hasFDerivAt z (f := fun w : Plane => ‖w - c‖ ^ 2) hsub.norm_sq
  have hf := (hu.smul hsub).const_add c
  change HasFDerivAt (squeeze c r R k s) _ z at hf
  rw [hf.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Function.comp_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat] at hv
  have hi := congrArg (fun w => ⟪z - c, w⟫) hv
  simp only [inner_add_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at hi
  have h0 : ⟪z - c, v⟫ = 0 := by
    have hne : 0 < m (‖z - c‖ ^ 2) + deriv m (‖z - c‖ ^ 2) * 2 * ‖z - c‖ ^ 2 := by positivity
    have : (m (‖z - c‖ ^ 2) + deriv m (‖z - c‖ ^ 2) * 2 * ‖z - c‖ ^ 2) * ⟪z - c, v⟫ = 0 := by
      linear_combination hi
    exact (mul_eq_zero.1 this).resolve_left hne.ne'
  rw [h0, mul_zero, mul_zero, zero_smul, add_zero] at hv
  exact (smul_eq_zero.1 hv).resolve_left hpos.ne'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X]

omit [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] in
/-- An interior disc is off the boundary line. -/
theorem Disc.radius_lt_centre {D : Disc X} (hD : D.carrier ⊆ (𝓡∂ 2).interior X) :
    D.radius < D.centre 0 :=
  D.centred.resolve_left fun h => disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
    (hD (D.openPart_subset_carrier D.centrePt_mem_openPart))
    (D.isBoundaryPoint_centrePt_iff.2 h)

omit [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] in
/-- The inverse coordinates of a disc are a smooth parametrisation near the points of the disc
off the boundary line. -/
theorem Disc.parametrisation (D : Disc X) (hD : D.radius < D.centre 0) :
    ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ D.coord.symm (ball D.centre D.radius) ∧
      ball D.centre D.radius ⊆ D.coord.target ∧
      ∀ z ∈ ball D.centre D.radius,
        Function.Bijective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) D.coord.symm z) := by
  have hup : ∀ z ∈ ball D.centre D.radius, z ∈ upper := fun z hz => by
    have h := PiLp.dist_apply_le (p := 2) z D.centre 0
    rw [Real.dist_eq] at h
    have := mem_ball.1 hz
    show 0 ≤ z 0
    linarith [(abs_le.1 h).1]
  have ht : ball D.centre D.radius ⊆ D.coord.target := fun z hz =>
    D.mem_target (ball_subset_closedBall hz) (hup z hz)
  have hs : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ D.coord.symm (ball D.centre D.radius) :=
    (contMDiffOn_extend_symm D.chart_mem).mono fun z hz => by
      rw [← D.chart.extend_target' (I := 𝓡∂ 2)]
      exact ht hz
  refine ⟨hs, ht, fun z hz => ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, Plane) (𝓡∂ 2) D.coord.symm z :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hsrc : D.coord.symm z ∈ D.chart.source := D.coord_source ▸ D.coord.map_target (ht hz)
  have hc : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Plane) D.coord (D.coord.symm z) :=
    ((D.chart.contMDiffOn_extend D.chart_mem).contMDiffAt
      (D.chart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hev : (D.coord ∘ D.coord.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact D.coord.right_inv (ht hw)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) D.coord.symm z) := fun v w h => by
    have h1 := congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Plane)))
    have h2 := congrArg (fun L => L w) (hev.mfderiv_eq (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Plane)))
    simp only [mfderiv_comp z hc hd, mfderiv_id] at h1 h2
    exact h1.symm.trans ((congrArg _ h).trans h2)
  let L : Plane →ₗ[ℝ] Plane := (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) D.coord.symm z).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L)).1 hinj⟩

/-- **The squeeze of a disc.** -/
theorem Disc.exists_squeeze (D : Disc X) (hD : D.radius < D.centre 0) (hr : 0 < r) (hrR : r < R)
    (hR : R < D.radius) (hk0 : 0 < k) (hk : k ≤ 1) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X,
      ψ.support = D.coord.symm '' closedBall D.centre R ∧
      ∀ s, ∀ z ∈ ball D.centre D.radius,
        ψ.toFun s (D.coord.symm z) = D.coord.symm (squeeze D.centre r R k s z) := by
  obtain ⟨φ, hφs, hφ⟩ := Clasper.SupportedIsotopy.exists_ofFamily
    (κ := fun s => squeeze D.centre r R k s) contDiff_squeeze
    (isCompact_closedBall D.centre R) (fun z => by
      simp [squeeze, squeezeFactor, Real.smoothTransition.zero_of_nonpos le_rfl])
    (fun s z hz => squeeze_of_le hr hrR s (by simp at hz; exact hz.le))
    (injective_squeeze hr hrR hk0 hk) (injective_fderiv_squeeze hr hrR hk0 hk)
  obtain ⟨hs, ht, hbij⟩ := D.parametrisation hD
  have hinj : InjOn D.coord.symm (ball D.centre D.radius) :=
    D.coord.symm.injOn.mono ht
  obtain ⟨ψ, hψs, hψ, -⟩ := φ.exists_push isOpen_ball (by simp [ModelWithCorners.interior_eq_univ])
    hs hinj hbij (hφs ▸ closedBall_subset_ball hR)
  refine ⟨ψ, hψs.trans (by rw [hφs]), fun s z hz => ?_⟩
  rw [hψ s z hz, hφ]

end DefectTQFT.Net

end
