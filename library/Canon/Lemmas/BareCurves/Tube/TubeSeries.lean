/-
The value of a function of links for the curves in the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.CurveValue
import Canon.Lemmas.BareCurves.Tube.Forms
import Canon.Lemmas.BareCurves.Tube.RegularFamily
import Canon.Lemmas.BareCurves.Value.BraneUnique
import Canon.Lemmas.BareCurves.Value.Existence
import Canon.Lemmas.BareCurves.Value.MapValue

/-!
# The series of the tube

A function of links over the two rings, with power series as values, has a value for the curves in
the standard tube that wind `k` times around it: a Laurent series, which does not depend on the
stretching and on the form.

## Main results

* `BareCurves.IsBoundaryFunction.eq_of_isValue`: the value depends on the function of links only.
* `BareCurves.exists_tubeSeries`: the value exists.
-/

open AlgebraicTopology Filter HahnSeries Manifold Set SkeinCount Topology
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

variable {closes : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
  {Φ : ClosedLink tubeRegion → ℚ⟦X⟧}

/-- Functions of curves that are given by one function of links have **the same value**. -/
theorem IsBoundaryFunction.eq_of_isValue {l c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    {f f' : BareMap (range tubeBrane) → ℚ⸨X⸩} (hf : IsBoundaryFunction Φ l f)
    (hf' : IsBoundaryFunction Φ l f') (hcl : IsSpinTest closes) (hl : 0 < l)
    (hσ : IsProductForm c c' σ) {k : ℕ} {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {T : ℚ⸨X⸩ → V} {y y' : V}
    (hy : IsValue closes (areaClass σ (k * (2 * Real.pi * Real.log 2 * c))) n σ
      (productStructure l 1) (fun u => T (f u)) y)
    (hy' : IsValue closes (areaClass σ (k * (2 * Real.pi * Real.log 2 * c))) n σ
      (productStructure l 1) (fun u => T (f' u)) y') : y = y' := by
  obtain ⟨ε, ⟨⟨-, h1⟩, -, h2⟩, hε⟩ := ((hy.and hy').and self_mem_nhdsWithin).exists
  obtain ⟨Λ, h3, h4, h5⟩ := exists_family_hasBraids hcl hl hσ k n hε
  obtain ⟨⟨m, u, hu⟩, h6⟩ := h1 Λ h3 h4
  choose w hw using fun j => (h4 (u j) (hu.1 j)).2
  rw [← h6 m u w hu hw, ← (h2 Λ h3 h4).2 m u w hu hw]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h7, h8, -, β, β', h9, h10, D, L, -, -, -, h11⟩ := h5 (u j) (hu.1 j)
  exact congrArg (fun x => w j • T x)
    ((hf.1 _ L h7 h8 h9 h10 h11).trans (hf'.1 _ L h7 h8 h9 h10 h11).symm)

/-- A function of links gives functions of curves for paths of stretched structures. -/
private theorem exists_isBoundaryFunction {a : Fin 2 → ℚ⟦X⟧ˣ}
    (hΦ : IsSkeinValue tubeIndex a PowerSeries.X Φ) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hl0 : ∀ t, 0 < l t) : ∃ T : ℝ × BareMap (range tubeBrane) → ℚ⸨X⸩,
      (∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → IsCurveValue (fun t => productStructure (l (τ t)) 1) tubeBrane
        (thickeningOrientation tubeRegion) fun q => T (τ q.1, q.2)) ∧
      ∀ t, IsBoundaryFunction Φ (l t) fun u => T (t, u) := by
  let ψ : ℚ⟦X⟧ →+* ℚ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℚ
  let z : ℚ⸨X⸩ˣ := ⟨single 1 1, single (-1) 1, by simp, by simp⟩
  have hz (n : ℤ) : ((z ^ n : ℚ⸨X⸩ˣ) : ℚ⸨X⸩) = single n 1 :=
    (Units.val_zpow_eq_zpow_val z n).trans (RatFunc.single_zpow n).symm
  have h1 : IsSkeinValue tubeIndex (fun j => Units.map (ψ : ℚ⟦X⟧ →* ℚ⸨X⸩) (a j)) (z : ℚ⸨X⸩)
      fun D => ψ (Φ D) := by
    have := (isSkeinValue_comp_iff (ψ := ψ) HahnSeries.ofPowerSeries_injective).2 hΦ
    rwa [HahnSeries.ofPowerSeries_X] at this
  obtain ⟨T, h2, h3, h4⟩ := exists_isCurveValue_tube h1 hl hl0
  refine ⟨T, h2, fun t => ⟨fun u L h5 h6 h7 h8 h9 => ?_, fun u => ?_⟩⟩
  · exact (h3 t u L h5 h6 h7 h8 h9).trans (congrArg (· * _) (hz _))
  · obtain ⟨v, ⟨v, rfl⟩, h5⟩ := h4 ψ.range ψ.range.toAddSubgroup
      (fun r hr v hv => ψ.range.mul_mem hr hv) (fun D => ⟨Φ D, rfl⟩)
      (fun j => ⟨⟨a j, rfl⟩, ((a j)⁻¹ : ℚ⟦X⟧ˣ), rfl⟩) (t, u)
    exact ⟨v, h5.trans (congrArg (· * _) (hz _))⟩

/-- A path of positive numbers. -/
private def ratioPath (x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((1 - t) * Real.log (x 0) + t * Real.log (x 1))

private theorem ratioPath_eq {x : Fin 2 → ℝ} (hx : ∀ j, 0 < x j) :
    ratioPath x 0 = x 0 ∧ ratioPath x 1 = x 1 := by
  simp [ratioPath, Real.exp_log (hx _)]

private theorem contDiff_ratioPath (x : Fin 2 → ℝ) : ContDiff ℝ ∞ (ratioPath x) := by
  unfold ratioPath
  fun_prop

/-- The value is the same for any two stretchings and forms. -/
private theorem exists_isValue_tube {a : Fin 2 → ℚ⟦X⟧ˣ} (hcl : IsSpinTest closes)
    (hΦ : IsSkeinValue tubeIndex a PowerSeries.X Φ) (k : ℕ) {l c c' : Fin 2 → ℝ}
    {σ : Fin 2 → SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} (hl : ∀ j, 0 < l j)
    (hσ : ∀ j, IsProductForm (c j) (c' j) (σ j)) :
    ∃ f : Fin 2 → BareMap (range tubeBrane) → ℚ⸨X⸩, (∀ j, IsBoundaryFunction Φ (l j) (f j)) ∧
      ∀ n, ∃ y : ℚ⸨X⸩, ∀ j,
        IsValue closes (areaClass (σ j) (k * (2 * Real.pi * Real.log 2 * c j))) n (σ j)
          (productStructure (l j) 1) (fun u => truncLT (1 - n) (f j u)) y := by
  have h0 (z : Fin 3 → ℂ) (hz : z ∈ tube) : z 0 ≠ 0 := tube_apply_zero_ne_zero ⟨z, hz⟩
  have hc := ratioPath_eq fun j => (hσ j).1
  have hc' := ratioPath_eq fun j => (hσ j).2.1
  have h1 (t : ℝ) : ∃ τ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube,
      IsProductForm (ratioPath c t) (ratioPath c' t) τ ∧ (t = 0 → τ = σ 0) ∧ (t = 1 → τ = σ 1) := by
    by_cases h : t = 0
    · exact ⟨σ 0, by rw [h, hc.1, hc'.1]; exact hσ 0, fun _ => rfl, fun h' => by simp [h'] at h⟩
    by_cases h' : t = 1
    · exact ⟨σ 1, by rw [h', hc.2, hc'.2]; exact hσ 1, fun h'' => absurd h'' h, fun _ => rfl⟩
    obtain ⟨τ, hτ⟩ := exists_isProductForm h0 (Real.exp_pos _) (Real.exp_pos _)
    exact ⟨τ, hτ, fun h'' => absurd h'' h, fun h'' => absurd h'' h'⟩
  choose τ hτ hτ0 hτ1 using h1
  obtain ⟨T, h2, h3⟩ := exists_isBoundaryFunction hΦ (contDiff_ratioPath l) fun _ => Real.exp_pos _
  have hl' := ratioPath_eq hl
  refine ⟨fun j u => T (![0, 1] j, u), Fin.forall_fin_two.2 ⟨hl'.1 ▸ h3 0, hl'.2 ▸ h3 1⟩,
    fun n => ?_⟩
  obtain ⟨K, hK, A, ε₀, hε₀, hA⟩ := exists_isConfined_tube (contDiff_ratioPath l)
    (fun _ => Real.exp_pos _) (contDiff_ratioPath c).continuous (contDiff_ratioPath c').continuous
    hτ k n
  have h4 (t : ℝ) : areaClass (L := range tubeBrane) (τ t)
      (k * (2 * Real.pi * Real.log 2 * ratioPath c t)) =
        areaClass (σ 0) (k * (2 * Real.pi * Real.log 2 * c 0)) := areaClass_eq (hτ t) (hσ 0) _ _
  choose Ω hΩ using fun t => exists_isRealVolumeForm_tube (l := ratioPath l t) (Real.exp_pos _)
  have hJ := isSmoothFamily_productStructure h0 (contDiff_ratioPath l) (fun _ => Real.exp_pos _)
    (ρ := fun _ => 1) contDiff_const fun _ _ => one_pos
  obtain ⟨y, hy⟩ := exists_isValue hcl hJ
    (fun t => isTamed_productStructure h0 (Real.exp_pos _) (fun _ => one_pos) (hτ t)
      (hJ t).isAlmostComplexStructure)
    (isContinuousFamily_productForm h0 (contDiff_ratioPath c).continuous
      (contDiff_ratioPath c').continuous (fun _ => Real.exp_pos _) (fun _ _ => one_pos) hτ)
    (fun t => (isLagrangianEmbedding_tubeBrane (hτ t)).2)
    (isLagrangianEmbedding_tubeBrane (hτ 0)).1
    (isLocalDiffeomorph_subtype_val (SkeinCount.thickening tubeRegion)) hΩ
    (IsSmoothEmbedding.of_opens tube) hK hε₀
    (𝒜 := areaClass (σ 0) (k * (2 * Real.pi * Real.log 2 * c 0))) (n := n)
    (fun t ht => by simpa [h4] using hA t ht)
    (fun s hs => (h2 s hs).map (truncLTLinearMap ℚ (1 - n)).toAddMonoidHom) fun q hq =>
      (h3 q.1).truncLT_eq_zero hq
  refine ⟨y, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have := hy 0 ⟨le_rfl, zero_le_one⟩
    rwa [hτ0 0 rfl, hl'.1] at this
  · have := hy 1 ⟨zero_le_one, le_rfl⟩
    rwa [hτ1 1 rfl, hl'.2, ← h4 1, hτ1 1 rfl, hc.2] at this

/-- **The series of the tube**: the value of a function of links for the curves that wind `k` times
around the tube. -/
theorem exists_tubeSeries {a : Fin 2 → ℚ⟦X⟧ˣ} (hcl : IsSpinTest closes)
    (hΦ : IsSkeinValue tubeIndex a PowerSeries.X Φ) (k : ℕ) :
    ∃ Y : ℚ⸨X⸩, ∀ {l c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}, 0 < l →
      IsProductForm c c' σ → ∃ f, IsBoundaryFunction Φ l f ∧ ∀ n,
        IsValue closes (areaClass σ (k * (2 * Real.pi * Real.log 2 * c))) n σ (productStructure l 1)
          (fun u => truncLT (1 - n) (f u)) (truncLT (1 - n) Y) := by
  have h0 (z : Fin 3 → ℂ) (hz : z ∈ tube) : z 0 ≠ 0 := tube_apply_zero_ne_zero ⟨z, hz⟩
  obtain ⟨τ, hτ⟩ := exists_isProductForm h0 one_pos one_pos
  obtain ⟨f, hf, h1⟩ := exists_isValue_tube hcl hΦ k (fun _ : Fin 2 => one_pos) fun _ => hτ
  choose y hy using h1
  obtain ⟨Y, hY⟩ := exists_truncLT_eq (y := y) fun n n' hn => by
    have h2 : IsValue closes (areaClass τ (k * (2 * Real.pi * Real.log 2 * 1))) n' τ
        (productStructure 1 1) (fun u => truncLT (1 - n) (f 0 u)) (truncLT (1 - n) (y n')) :=
      ((hy n' 0).map (truncLTLinearMap ℚ (1 - n))).congr fun u _ _ _ => by
        ext j
        simp only [coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
        split_ifs <;> first | rfl | omega
    exact h2.eq_of_le (hy n 0) hn fun u hu => (hf 0).truncLT_eq_zero hu
  refine ⟨Y, fun {l c c' σ} hl hσ => ?_⟩
  obtain ⟨g, hg, h2⟩ := exists_isValue_tube hcl hΦ k (l := ![1, l]) (c := ![1, c]) (c' := ![1, c'])
    (σ := ![τ, σ]) (by simp [Fin.forall_fin_two, hl]) (by simp [Fin.forall_fin_two, hσ, hτ])
  refine ⟨g 1, hg 1, fun n => ?_⟩
  obtain ⟨x, hx⟩ := h2 n
  rw [hY, (hf 0).eq_of_isValue (hg 0) hcl one_pos hτ (hy n 0) (hx 0)]
  exact hx 1

end BareCurves
