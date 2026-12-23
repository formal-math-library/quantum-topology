/-
The divisor of a point of a Riemann surface in the polynomial coordinates of the symmetric
product, and transverse crossings read in these coordinates.
-/
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# The divisor of a point in polynomial coordinates

In the coordinates of the symmetric product given by a chart `φ` of the surface, the divisor of a
point `w` of the domain of `φ` is the zero set of the affine function `e ↦ P_e (φ w)`, where
`P_e` is the monic polynomial with the lower coefficients `e`, and `w` is a single entry of the
tuple where the slope `P_e' (φ w)` does not vanish.

## Main results

* `FloerAnalysis.CLS.mem_points_iff`: the divisor in coordinates.
* `FloerAnalysis.CLS.exists_isTransverseCrossing`: a map into the symmetric product along which
  the affine function has a non-degenerate zero with non-zero slope crosses the divisor
  transversally there.
-/

open Set Filter Polynomial Metric
open HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.CLS

variable {d : ℕ}

/-- The value at `ζ` of the monic polynomial with the lower coefficients `e`. -/
def value (ζ : ℂ) (e : Fin d → ℂ) : ℂ :=
  ζ ^ d + ∑ i : Fin d, e i * ζ ^ (i : ℕ)

/-- The value at `ζ` of the derivative of the monic polynomial with the lower coefficients
`e`. -/
def slope (ζ : ℂ) (e : Fin d → ℂ) : ℂ :=
  d * ζ ^ (d - 1) + ∑ i : Fin d, e i * ((i : ℕ) * ζ ^ ((i : ℕ) - 1))

/-- The value is that of the polynomial. -/
theorem eval_eq_value (ζ : ℂ) (e : Fin d → ℂ) :
    (SymmetricProductSpace.monicPolynomial e).eval ζ = value ζ e :=
  SymmetricProductSpace.eval_monicPolynomial e ζ

/-- The slope is that of the polynomial. -/
theorem eval_derivative_eq_slope (ζ : ℂ) (e : Fin d → ℂ) :
    (SymmetricProductSpace.monicPolynomial e).derivative.eval ζ = slope ζ e := by
  simp [SymmetricProductSpace.monicPolynomial, slope, eval_finsetSum, 
    derivative_X_pow]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

omit [ChartedSpace ℂ S] in
/-- In the coordinates of a chart whose domain contains the tuple and `w`, the divisor of `w` is
the zero set of the value at the image of `w`. -/
theorem mem_points_iff {φ : OpenPartialHomeomorph S ℂ} {s : SymmetricProductSpace S d} {w : S}
    (hs : ∀ x ∈ SymmetricProductSpace.points s, x ∈ φ.source) (hw : w ∈ φ.source) :
    w ∈ SymmetricProductSpace.points s ↔
      value (φ w) (SymmetricProductSpace.coefficients φ s) = 0 := by
  rw [← eval_eq_value, ← SymmetricProductSpace.mem_roots_monicPolynomial,
    SymmetricProductSpace.roots_monicPolynomial_coefficients, Multiset.mem_map]
  exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨x, hx, he⟩ => φ.injOn (hs x hx) hw he ▸ hx⟩

omit [ChartedSpace ℂ S] in
/-- Where the value vanishes and the slope does not, exactly one entry of the tuple is `w`. -/
theorem existsUnique_entry {φ : OpenPartialHomeomorph S ℂ} {p : Fin d → S} {w : S}
    (hp : ∀ k, p k ∈ φ.source) (hw : w ∈ φ.source)
    (hv : value (φ w) (SymmetricProductSpace.coefficients φ (SymmetricProductSpace.mk p)) = 0)
    (hs : slope (φ w) (SymmetricProductSpace.coefficients φ (SymmetricProductSpace.mk p)) ≠ 0) :
    ∃! k, p k = w := by
  classical
  set P := SymmetricProductSpace.monicPolynomial
    (SymmetricProductSpace.coefficients φ (SymmetricProductSpace.mk p)) with hP
  have hne : P ≠ 0 := (SymmetricProductSpace.monic_monicPolynomial _).ne_zero
  have hroot : P.IsRoot (φ w) := (eval_eq_value _ _).trans hv
  have hmult : P.rootMultiplicity (φ w) = 1 := by
    refine le_antisymm (not_lt.1 fun h => hs ?_) ((rootMultiplicity_pos hne).2 hroot)
    rw [← eval_derivative_eq_slope]
    exact ((one_lt_rootMultiplicity_iff_isRoot hne).1 h).2
  rw [← count_roots, hP, SymmetricProductSpace.roots_monicPolynomial_coefficients,
    SymmetricProductSpace.points_mk, Multiset.map_coe, List.map_ofFn, ← Fin.univ_val_map,
    Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one] at hmult
  obtain ⟨k, hk⟩ := hmult
  have hmem : ∀ j, φ w = φ (p j) ↔ j = k := fun j => by
    simpa [Finset.mem_filter] using Finset.ext_iff.1 hk j
  exact ⟨k, φ.injOn (hp k) hw ((hmem k).2 rfl).symm, fun j hj => (hmem j).1 (by rw [hj])⟩

variable [RiemannSurface S] [Nonempty S]

omit [RiemannSurface S] [Nonempty S] in
/-- The change between two charts of the maximal atlas is differentiable over the reals. -/
theorem differentiableAt_transition {φ ψ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    DifferentiableAt ℝ (ψ ∘ φ.symm) (φ p) := by
  have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas hφ hψ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.symm ≫ₕ ψ).source := by
    simpa [contDiffPregroupoid, Function.comp_def] using h.1
  have hmem : φ p ∈ (φ.symm ≫ₕ ψ).source := by
    refine ⟨φ.map_source hpφ, ?_⟩
    simpa [φ.left_inv hpφ] using hpψ
  exact ((h1.differentiableOn (by simp)).differentiableAt
    ((φ.symm ≫ₕ ψ).open_source.mem_nhds hmem)).restrictScalars ℝ

/-- A map of the plane into the symmetric product, differentiable at `z₀` in the coordinates of a
chart `φ` whose domain contains the tuple over `z₀` and `w`, crosses the divisor of `w`
transversally at `z₀` when the value at `φ w` vanishes there with invertible derivative and the
slope does not vanish. -/
theorem exists_isTransverseCrossing {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w : S} (hw : w ∈ φ.source)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {z₀ : ℂ}
    (hu : diskExtension u z₀ ∈ (SymmetricProductSpace.chart (d := d) φ).source)
    (hd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) 1 (diskExtension u) z₀)
    {L : ℂ →L[ℝ] ℂ}
    (hv : value (φ w) (SymmetricProductSpace.coefficients φ (diskExtension u z₀)) = 0)
    (hs : slope (φ w) (SymmetricProductSpace.coefficients φ (diskExtension u z₀)) ≠ 0)
    (hL : HasFDerivAt
      (fun z => value (φ w) (SymmetricProductSpace.coefficients φ (diskExtension u z))) L z₀)
    (hdet : L.det ≠ 0) :
    ∃ ε, IsTransverseCrossing SymmetricProductSpace.mk w u z₀ ε := by
  set f := diskExtension u with hf
  obtain ⟨p₀, hp₀⟩ := SymmetricProductSpace.mk_surjective (f z₀)
  have hpsrc : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∈
      (SymmetricProductSpace.chart (d := d) φ).source → ∀ k, p k ∈ φ.source :=
    fun p hp k => hp _ (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
  have hone : ∀ p, SymmetricProductSpace.mk p = f z₀ → ∃! k, p k = w := fun p hp =>
    existsUnique_entry (hpsrc p (hp ▸ hu)) hw (hp ▸ hv) (hp ▸ hs)
  obtain ⟨k₀, hk₀, huniq⟩ := hone p₀ hp₀
  obtain ⟨F, U, W, hU, hwU, hW, hxW, hF, hFU⟩ :=
    MultiplicityPositive.exists_analyticAt_entry hk₀ huniq
  rw [hp₀] at hxW hF hFU
  set cw := chartAt ℂ w
  -- the entry near `w`
  set O : Set S := U ∩ (φ.source ∩ cw.source)
  have hO : IsOpen O := hU.inter (φ.open_source.inter cw.open_source)
  have hwO : w ∈ O := ⟨hwU, hw, mem_chart_source ℂ w⟩
  set box : Set (SymmetricProductSpace S d) :=
    (SymmetricProductSpace.mk '' {p : Fin d → S | p k₀ ∈ O}) ∩
      (W ∩ (SymmetricProductSpace.chart (d := d) φ).source)
  have hbox : IsOpen box :=
    (SymmetricProductSpace.isOpenMap_mk _ (hO.preimage (continuous_apply k₀))).inter
      (hW.inter (SymmetricProductSpace.chart (d := d) φ).open_source)
  have hzbox : f z₀ ∈ box := ⟨⟨p₀, show p₀ k₀ ∈ O by rw [hk₀]; exact hwO, hp₀⟩, hxW, hu⟩
  set R : ℂ → ℂ := fun z => F (chartAt (Fin d → ℂ) (f z₀) (f z)) with hR
  set r : ℂ → S := fun z => cw.symm (R z) with hr
  have hnear : ∀ᶠ z in 𝓝 z₀, ∃ p, SymmetricProductSpace.mk p = f z ∧ p k₀ = r z ∧
      p k₀ ∈ O ∧ f z ∈ (SymmetricProductSpace.chart (d := d) φ).source ∧ cw (r z) = R z := by
    filter_upwards [hd.continuousAt (hbox.mem_nhds hzbox)] with z ⟨⟨p, hp, hpz⟩, hzW, hzs⟩
    have hRz : R z = cw (p k₀) := by
      simp only [hR, ← hpz]
      exact hFU p (hpz ▸ hzW) k₀ hp.1
    have hrz : r z = p k₀ := by
      simp only [hr, hRz]
      exact cw.left_inv hp.2.2
    exact ⟨p, hpz, hrz.symm, hp, hzs, by rw [hrz, hRz]⟩
  have hR0 : R z₀ = cw w := by
    have h := hFU p₀ (hp₀ ▸ hxW) k₀ (hk₀.symm ▸ hwU)
    simp only [hp₀, hk₀] at h
    exact h
  have hr0 : r z₀ = w := by
    simp only [hr, hR0]
    exact cw.left_inv (mem_chart_source ℂ w)
  have hchart : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d),
      f z₀ ∈ e.source → DifferentiableAt ℝ (fun z => e (f z)) z₀ := fun e he hes =>
    (((contMDiffAt_of_mem_maximalAtlas he hes).of_le (WithTop.coe_le_coe.2 le_top)).comp z₀
      hd).contDiffAt.differentiableAt (by simp)
  have hRd : DifferentiableAt ℝ R z₀ :=
    (hF.differentiableAt.restrictScalars ℝ).comp z₀
      (hchart _ (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _))
  obtain ⟨M, hM⟩ : ∃ M, HasFDerivAt R M z₀ := ⟨_, hRd.hasFDerivAt⟩
  have hcw : HasFDerivAt (fun z => cw (r z)) M z₀ :=
    hM.congr_of_eventuallyEq (hnear.mono fun z ⟨_, _, _, _, _, h⟩ => h)
  have hrc : ContinuousAt r z₀ := by
    refine ContinuousAt.comp ?_ hRd.continuousAt
    rw [hR0]
    exact cw.continuousAt_symm (cw.map_source (mem_chart_source ℂ w))
  -- the root of the polynomial near `φ w`
  set T := fderiv ℝ (φ ∘ cw.symm) (cw w)
  have hT : HasFDerivAt (φ ∘ cw.symm) T (cw w) := (differentiableAt_transition
    (IsManifold.chart_mem_maximalAtlas w) hφ (mem_chart_source ℂ w) hw).hasFDerivAt
  have hρ : HasFDerivAt (fun z => φ (r z)) (T.comp M) z₀ := (hR0 ▸ hT).comp z₀ hM
  have hroot : ∀ᶠ z in 𝓝 z₀,
      value (φ (r z)) (SymmetricProductSpace.coefficients φ (f z)) = 0 := by
    filter_upwards [hnear] with z ⟨p, hpz, hpr, hpO, hzs, _⟩
    exact (mem_points_iff hzs (hpr ▸ hpO.2.1)).1
      (hpz ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k₀, hpr⟩)
  have hC : DifferentiableAt ℝ (fun z => SymmetricProductSpace.coefficients φ (f z)) z₀ :=
    hchart (SymmetricProductSpace.chart φ)
      (IsManifold.subset_maximalAtlas ⟨φ, hφ, rfl⟩) hu
  -- a direction killed by `M` is killed by `L`
  have hker : ∀ v, M v = 0 → L v = 0 := by
    intro v hv0
    set C := SymmetricProductSpace.coefficients (d := d) φ with hCdef
    set Q : ℂ × (Fin d → ℂ) → ℂ := fun a => value a.1 a.2 with hQ
    have hQd : Differentiable ℝ Q := by
      intro a
      simp only [hQ, value]
      fun_prop
    obtain ⟨DC, hDC⟩ : ∃ D, HasFDerivAt (fun z => C (f z)) D z₀ := ⟨_, hC.hasFDerivAt⟩
    have h1 := ((hQd _).hasFDerivAt (x := (φ (r z₀), C (f z₀)))).comp z₀ (hρ.prodMk hDC)
    have h2 : HasFDerivAt (fun z => Q (φ (r z), C (f z))) (0 : ℂ →L[ℝ] ℂ) z₀ :=
      (hasFDerivAt_const (0 : ℂ) z₀).congr_of_eventuallyEq hroot
    have h3 := ((hQd _).hasFDerivAt (x := (φ w, C (f z₀)))).comp z₀
      ((hasFDerivAt_const (φ w) z₀).prodMk hDC)
    have e1 := congrArg (fun D : ℂ →L[ℝ] ℂ => D v) (h1.unique h2)
    have e3 := congrArg (fun D : ℂ →L[ℝ] ℂ => D v) (hL.unique h3)
    rw [hr0] at e1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hv0, map_zero,
      zero_apply] at e1 e3
    rw [e3]
    exact e1
  have hMdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hne⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (M : ℂ →ₗ[ℝ] ℂ)) h0).ne'
    obtain ⟨v', hv', hne'⟩ : ∃ v, L v = 0 ∧ v ≠ 0 := ⟨v, hker v (LinearMap.mem_ker.1 hv0), hne⟩
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2
      ((Submodule.ne_bot_iff _).2 ⟨v', LinearMap.mem_ker.2 hv', hne'⟩))
  refine ⟨if 0 < M.det then 1 else -1, hone, r, M, hr0, hrc, ?_, hcw, ?_, ?_⟩
  · filter_upwards [hnear] with z ⟨p, hpz, hpr, _⟩ using ⟨p, hpz, k₀, hpr⟩
  · split_ifs <;> simp
  · split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.1 h) hMdet

end FloerAnalysis.CLS
