/-
Coordinates on a group by conjugates of the fixed directions of one element.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Canon.Lemmas.Goldman.LieGroup.Velocity

/-!
# The conjugation slice at a group element

Near an element `u₀` of a compact Lie group every element is `ex X * (u₀ * ex Z) * (ex X)⁻¹`
with `Z` fixed by `Ad u₀` and `X` orthogonal to such vectors, smoothly in the element.

## Main results

* `Goldman.CompactErgodicity.rightLogDeriv_exp_zero`: the exponential is tangent to the identity.
* `Goldman.CompactErgodicity.exists_conjugationSlice`: the coordinates along a family.
* `Goldman.CompactErgodicity.chartAd_exp_eq_self`: a commuting vector is fixed.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  {ex : E → G} (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
include hexs in
/-- A map whose lines have their vectors as velocities is tangent to the identity at zero. -/
theorem rightLogDeriv_exp_zero
    (hexvel : ∀ v, rightLogDeriv 𝓘(ℝ, E) (fun t : ℝ => ex (t • v)) 0 1 = v) :
    rightLogDeriv 𝓘(ℝ, E) ex (0 : E) = ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext fun v => by
    have hl : HasFDerivAt (fun s : ℝ => s • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight v).hasFDerivAt
    have h := rightLogDeriv_comp 𝓘(ℝ, E) (y := ex) (f := fun s : ℝ => s • v) (q := 0)
      (hexs _) hl.differentiableAt
    have h' := DFunLike.congr_fun h 1
    rw [hexvel, hl.fderiv, zero_smul] at h'
    simpa using h'.symm

/-- A vector commuting with `v` is fixed by the exponential of `v`. -/
theorem chartAd_exp_eq_self (hφ : Continuous φ) (hinj : Injective φ)
    (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v)) {v y : E}
    (hy : structureForm 𝓘(ℝ, E) G v y = 0) : chartAd 𝓘(ℝ, E) (ex v) y = y := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hc : Commute (repDeriv (E := E) φ v) (repDeriv φ y) := by
    have h := repDeriv_structureForm hφ v y
    rw [hy, map_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  refine repDeriv_injective hφ hinj ?_
  rw [repDeriv_chartAd hφ, hex, hc.exp_left.eq, mul_assoc, ← hex, ← map_mul, mul_inv_cancel,
    map_one, mul_one]

omit [T2Space G] [CompactSpace G] in
include hexs hex0 in
/-- **The conjugation slice along a family.**  A projection `π` onto the vectors fixed by
`Ad (η p)`, along their orthogonal, and coordinates `e` of the family with their velocities. -/
theorem exists_conjugationSlice (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    (hexd : rightLogDeriv 𝓘(ℝ, E) ex (0 : E) = ContinuousLinearMap.id ℝ E)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {η : P → G} {p : P}
    (hη : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ η p) :
    ∃ (π : E →L[ℝ] E) (e : P → E),
      (∀ y, chartAd 𝓘(ℝ, E) (η p) (π y) = π y) ∧
      (∀ y, chartAd 𝓘(ℝ, E) (η p) y = y → π y = y) ∧
      (∀ y, ∃ a, y - π y = a - chartAd 𝓘(ℝ, E) (η p) a) ∧
      ContDiffAt ℝ ∞ e p ∧ e p = 0 ∧
      (∀ᶠ q in 𝓝 p, η q = ex (e q - π (e q)) * (η p * ex (π (e q))) * (ex (e q - π (e q)))⁻¹) ∧
      ∀ u, rightLogDeriv 𝓘(ℝ, E) η p u = π (fderiv ℝ e p u) +
        ((fderiv ℝ e p u - π (fderiv ℝ e p u)) -
          chartAd 𝓘(ℝ, E) (η p) (fderiv ℝ e p u - π (fderiv ℝ e p u))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set u₀ := η p
  -- the fixed algebra and the image of `1 - Ad`
  let D₁ : E →ₗ[ℝ] E := LinearMap.id - (chartAd 𝓘(ℝ, E) u₀).toLinearMap
  let L := D₁.ker
  let R := D₁.range
  have hD₁ : ∀ y, D₁ y = y - chartAd 𝓘(ℝ, E) u₀ y := fun y => rfl
  have hL : ∀ {y}, y ∈ L ↔ chartAd 𝓘(ℝ, E) u₀ y = y := fun {y} => by
    simp [L, D₁, sub_eq_zero, eq_comm (a := y)]
  have hRL : ∀ {y}, y ∈ R → y ∈ L → y = 0 := by
    rintro _ ⟨a, rfl⟩ hy
    refine by_contra fun hne => (hpos _ hne).ne' ?_
    have h := hB u₀ a (D₁ a)
    rw [hL.1 hy] at h
    rw [hD₁] at h ⊢
    simp only [map_sub, sub_apply] at h ⊢
    linarith
  have hdisj : Disjoint L R :=
    disjoint_iff_inf_le.2 fun y hy => (Submodule.mem_bot ℝ).2 (hRL hy.2 hy.1)
  have hcompl : IsCompl L R := ⟨hdisj, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _
    (by rw [← D₁.finrank_range_add_finrank_ker, add_comm]) hdisj)⟩
  let π₀ : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (L.subtype ∘ₗ L.projectionOnto R hcompl)
  let π₁ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - π₀
  have hπL : ∀ y, chartAd 𝓘(ℝ, E) u₀ (π₀ y) = π₀ y := fun y =>
    hL.1 (L.projectionOnto R hcompl y).2
  have hπ₀ : ∀ {y}, y ∈ L → π₀ y = y := fun {y} hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨y, hy⟩)
  have hπ₁ : ∀ y, π₁ y ∈ R := fun y => by
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : y ∈ L ⊔ R)
    have hb0 : π₀ b = 0 := congrArg Subtype.val
      (Submodule.projectionOnto_apply_right hcompl ⟨b, hb⟩)
    simpa [π₁, hπ₀ ha, hb0] using hb
  -- the slice at the value
  let Ψ : E → G := fun v => ex (π₁ v) * (u₀ * ex (π₀ v)) * (ex (π₁ v))⁻¹
  have hexl : ∀ (M : E →L[ℝ] E) v, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun r => ex (M r)) v :=
    fun M v => (hexs _).comp v M.contDiff.contDiffAt.contMDiffAt
  have hexld : ∀ M : E →L[ℝ] E, rightLogDeriv 𝓘(ℝ, E) (fun r => ex (M r)) 0 = M := fun M => by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (hexs _) M.differentiableAt, M.fderiv, map_zero, hexd,
      ContinuousLinearMap.id_comp]
  have hΨs : ∀ v, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ v := fun v =>
    ((hexl π₁ v).mul (contMDiffAt_const.mul (hexl π₀ v))).mul (hexl π₁ v).inv
  have hΨ0 : Ψ 0 = u₀ := by simp [Ψ, hex0]
  have hΨd : ∀ v, rightLogDeriv 𝓘(ℝ, E) Ψ 0 v =
      π₀ v + (π₁ v - chartAd 𝓘(ℝ, E) u₀ (π₁ v)) := fun v => by
    have hi : rightLogDeriv 𝓘(ℝ, E) (fun r => (ex (π₁ r))⁻¹) 0 = -π₁ := by
      have h := rightLogDeriv_mul 𝓘(ℝ, E) (hexl π₁ 0) (hexl π₁ 0).inv
      simp only [mul_inv_cancel, rightLogDeriv_const, hexld, map_zero, hex0, chartAd_one,
        ContinuousLinearMap.id_comp] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun r => u₀ * ex (π₀ r)) 0 :=
      contMDiffAt_const.mul (hexl π₀ 0)
    have hxc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun r => ex (π₁ r) * (u₀ * ex (π₀ r))) 0 :=
      (hexl π₁ 0).mul hc
    have hxi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun r => (ex (π₁ r))⁻¹) 0 := (hexl π₁ 0).inv
    show rightLogDeriv 𝓘(ℝ, E) (fun r => ex (π₁ r) * (u₀ * ex (π₀ r)) * (ex (π₁ r))⁻¹) 0 v = _
    rw [rightLogDeriv_mul 𝓘(ℝ, E) hxc hxi, rightLogDeriv_mul 𝓘(ℝ, E) (hexl π₁ 0) hc,
      rightLogDeriv_mul 𝓘(ℝ, E) (x := fun _ : E => u₀) contMDiffAt_const (hexl π₀ 0), hexld, hexld,
      hi, rightLogDeriv_const]
    simp [hex0, hπL]
    abel
  let f : E → E := fun v => chart 𝓘(ℝ, E) G (u₀⁻¹ * Ψ v)
  have hfs : ContDiffAt ℝ ∞ f 0 := contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E)
    (contMDiffAt_const.mul (hΨs 0)) (by rw [hΨ0, inv_mul_cancel])
  have hf' : ∀ v, chartAd 𝓘(ℝ, E) u₀ (fderiv ℝ f 0 v) = rightLogDeriv 𝓘(ℝ, E) Ψ 0 v := fun v => by
    show _ = chartAd 𝓘(ℝ, E) (Ψ 0) (ChartCalculus.logDeriv 𝓘(ℝ, E) Ψ 0 v)
    rw [ChartCalculus.logDeriv, hΨ0]
  have hinj : Injective (fderiv ℝ f 0) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h := hf' v
    rw [hv, map_zero, hΨd] at h
    have h0 : π₀ v = 0 := hRL
      (by rw [eq_neg_of_add_eq_zero_left h.symm]; exact R.neg_mem ⟨π₁ v, hD₁ _⟩) (hL.2 (hπL v))
    rw [h0, zero_add, eq_comm, sub_eq_zero] at h
    have h1 := hRL (hπ₁ v) (hL.2 h.symm)
    simpa [π₁, h0] using h1
  let f' : E ≃L[ℝ] E := ((fderiv ℝ f 0).toLinearMap.linearEquivOfInjective hinj rfl
    ).toContinuousLinearEquiv
  have hfd : HasFDerivAt f (f' : E →L[ℝ] E) 0 := (hfs.differentiableAt (by simp)).hasFDerivAt
  let ζ : P → E := fun q => chart 𝓘(ℝ, E) G (u₀⁻¹ * η q)
  have hζ : ContDiffAt ℝ ∞ ζ p := contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E)
    (contMDiffAt_const.mul hη) (inv_mul_cancel _)
  let e : P → E := fun q => hfs.localInverse hfd (by simp) (ζ q)
  have hζp : ζ p = f 0 := by simp [ζ, f, hΨ0, u₀]
  have hep : e p = 0 := by
    show hfs.localInverse hfd _ (ζ p) = 0
    rw [hζp, hfs.localInverse_apply_image]
  have he : ContDiffAt ℝ ∞ e p :=
    (hζp ▸ hfs.to_localInverse hfd (by simp)).comp p hζ
  have hev : ∀ᶠ q in 𝓝 p, η q = Ψ (e q) := by
    have h1 : ∀ᶠ q in 𝓝 p, f (e q) = ζ q := (hζp ▸ hζ.continuousAt.tendsto).eventually
      (hfs.hasStrictFDerivAt' hfd (by simp)).eventually_right_inverse
    have h2 := eventually_mem_chart 𝓘(ℝ, E)
      ((contMDiffAt_const (c := u₀⁻¹)).mul hη).continuousAt (inv_mul_cancel _)
    have h3 := eventually_mem_chart 𝓘(ℝ, E) (f := fun q => u₀⁻¹ * Ψ (e q)) (p := p)
      (continuousAt_const.mul ((hΨs _).continuousAt.comp he.continuousAt))
      (by rw [hep, hΨ0, inv_mul_cancel])
    filter_upwards [h1, h2, h3] with q hq hq2 hq3
    exact (mul_left_cancel ((extChartAt 𝓘(ℝ, E) (1 : G)).injOn hq3 hq2 hq)).symm
  have hde : DifferentiableAt ℝ e p := he.differentiableAt (by simp)
  have hvel : ∀ u, rightLogDeriv 𝓘(ℝ, E) η p u = π₀ (fderiv ℝ e p u) +
      (π₁ (fderiv ℝ e p u) - chartAd 𝓘(ℝ, E) u₀ (π₁ (fderiv ℝ e p u))) := fun u => by
    rw [rightLogDeriv_congr 𝓘(ℝ, E) hev, rightLogDeriv_comp 𝓘(ℝ, E) (hΨs _) hde, hep]
    exact hΨd _
  refine ⟨π₀, e, hπL, fun y hy => hπ₀ (hL.2 hy), fun y => ?_, he, hep, hev, hvel⟩
  obtain ⟨a, ha⟩ := hπ₁ y
  exact ⟨a, ha.symm⟩

end Goldman.CompactErgodicity
