import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The discriminant of a lattice is not zero

For a period pair `L` the cubic `4 X³ - g₂ X - g₃` has no repeated root. If `a` were one, then
`(deriv ℘)² = 4 (℘ - a)² (℘ + 2 a)`; comparing orders of vanishing shows that `℘` omits the value `a`,
so `(℘ - a)⁻¹` extends to a bounded entire function that vanishes on the lattice, which is absurd.
-/

noncomputable section

open Filter Topology Bornology

namespace PeriodPair

variable (L : PeriodPair)

/-- The complement of the lattice in `ℂ` is connected. -/
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ := by
  refine Set.Countable.isConnected_compl_of_one_lt_rank ?_ ?_
  · rw [Complex.rank_real_complex]; norm_num
  · exact Set.countable_coe_iff.1 (inferInstance : Countable L.lattice)

/-- The function `℘` tends to infinity at each point of the lattice. -/
lemma tendsto_weierstrassP_cobounded {x : ℂ} (hx : x ∈ L.lattice) :
    Tendsto ℘[L] (𝓝[≠] x) (cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg (by rw [L.order_weierstrassP x hx]; decide)

/-- If `(deriv ℘)² = 4 (℘ - a)² (℘ + 2 a)` off the lattice, then `℘` omits the value `a`. -/
lemma weierstrassP_ne_of_repeated_root (a : ℂ)
    (h : ∀ z ∉ L.lattice, L.derivWeierstrassP z ^ 2 = 4 * (℘[L] z - a) ^ 2 * (℘[L] z + 2 * a))
    {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) : ℘[L] z₀ ≠ a := by
  intro ha
  set f : ℂ → ℂ := fun z => ℘[L] z - a with hf
  have hfan : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ := fun z hz =>
    (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  have hU : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hfin : analyticOrderAt f z₀ ≠ ⊤ := fun htop => by
    have h0 : Set.EqOn f 0 (L.lattice : Set ℂ)ᶜ :=
      hfan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        L.isConnected_compl_lattice.isPreconnected hz₀ (analyticOrderAt_eq_top.1 htop)
    have h1 := L.tendsto_weierstrassP_cobounded (zero_mem L.lattice)
    have h2 : ℘[L] =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => a := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with w hw hw'
      have : w ∉ L.lattice := by simp_all
      simpa [hf, sub_eq_zero] using h0 this
    exact (h1.congr' h2).not_tendsto (Metric.disjoint_nhds_cobounded a).symm tendsto_const_nhds
  have hfz : AnalyticAt ℂ f z₀ := hfan z₀ hz₀
  have hderiv : deriv f = L.derivWeierstrassP := by
    funext z
    rw [hf, deriv_sub_const, L.deriv_weierstrassP]
  have heq : (deriv f) ^ 2 =ᶠ[𝓝 z₀] (fun z => 4 * (℘[L] z + 2 * a)) * f ^ 2 := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    simp only [Pi.pow_apply, Pi.mul_apply, hderiv]
    rw [h z hz]
    simp only [hf]
    ring
  have hP : AnalyticAt ℂ (fun z => 4 * (℘[L] z + 2 * a)) z₀ := by
    have := L.analyticOnNhd_weierstrassP z₀ hz₀
    fun_prop
  have e : 2 • analyticOrderAt (deriv f) z₀ =
      analyticOrderAt (fun z => 4 * (℘[L] z + 2 * a)) z₀ + 2 • analyticOrderAt f z₀ := by
    rw [← analyticOrderAt_pow hfz.deriv 2, analyticOrderAt_congr heq,
      analyticOrderAt_mul hP (hfz.pow 2), analyticOrderAt_pow hfz 2]
  have e' : analyticOrderAt (deriv f) z₀ + 1 = analyticOrderAt f z₀ := by
    rw [hfz.analyticOrderAt_deriv_add_one]
    congr 1
    funext z
    simp [hf, ha]
  have hle : 2 • analyticOrderAt f z₀ ≤ 2 • analyticOrderAt (deriv f) z₀ :=
    e ▸ le_add_self
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hn] at e' hle
  cases hd : analyticOrderAt (deriv f) z₀ with
  | top => simp [hd] at e'
  | coe d =>
    rw [hd] at e' hle
    norm_cast at e'
    simp only [nsmul_eq_mul] at hle
    norm_cast at hle
    omega

/-- The function `℘` takes every complex value off the lattice. -/
theorem exists_weierstrassP_eq (a : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = a := by
  by_contra! hne
  classical
  set F : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (℘[L] z - a)⁻¹ with hF
  have hoff : ∀ z ∉ L.lattice, DifferentiableAt ℂ F z := by
    intro z hz
    have : (fun w => (℘[L] w - a)⁻¹) =ᶠ[𝓝 z] F := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      rw [hF]
      exact (if_neg hw).symm
    exact ((((L.analyticOnNhd_weierstrassP z hz).differentiableAt).sub_const a).inv
      (sub_ne_zero.2 (hne z hz))).congr_of_eventuallyEq this.symm
  have hdiff : Differentiable ℂ F := by
    intro x
    by_cases hx : x ∈ L.lattice
    · have hnear : ∀ᶠ w in 𝓝[≠] x, w ∉ L.lattice := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (L.compl_lattice_sdiff_singleton_mem_nhds x)] with w hw hw'
        simp_all
      have hFx : F x = 0 := if_pos hx
      have hT : Tendsto F (𝓝[≠] x) (𝓝 (F x)) := by
        rw [hFx]
        refine (tendsto_inv₀_cobounded.comp
          ((tendsto_sub_const_cobounded a).comp (L.tendsto_weierstrassP_cobounded hx))).congr' ?_
        filter_upwards [hnear] with w hw
        simp [hF, hw]
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (hnear.mono hoff) (continuousWithinAt_compl_self.1 hT)).differentiableAt
    · exact hoff x hx
  have hper : ∀ z w, w ∈ L.lattice → F (z + w) = F z := by
    intro z w hw
    lift w to L.lattice using hw
    simp only [hF, L.weierstrassP_add_coe]
    rw [L.lattice.add_mem_iff_left w.2]
  have hb : IsBounded (Set.range F) :=
    (IsZLattice.isCompact_range_of_periodic L.lattice F hdiff.continuous hper).isBounded
  have := hdiff.apply_eq_apply_of_bounded hb (L.ω₁ / 2) 0
  simp [hF, L.ω₁_div_two_notMem_lattice, sub_ne_zero.2 (hne _ L.ω₁_div_two_notMem_lattice)] at this

/-- The discriminant `g₂³ - 27 g₃²` of a lattice is not zero, so its Weierstrass cubic is
non-singular. -/
theorem g₂_cube_sub_g₃_sq_ne_zero : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  intro hΔ
  obtain ⟨a, ha2, ha3⟩ : ∃ a : ℂ, L.g₂ = 12 * a ^ 2 ∧ L.g₃ = -8 * a ^ 3 := by
    rcases eq_or_ne L.g₂ 0 with h2 | h2
    · have h3 : L.g₃ = 0 := by
        simpa [h2] using hΔ
      exact ⟨0, by simp [h2], by simp [h3]⟩
    · refine ⟨-3 * L.g₃ / (2 * L.g₂), ?_, ?_⟩
      · field_simp
        linear_combination 4 * hΔ
      · field_simp
        linear_combination 8 * L.g₃ * hΔ
  have hrel : ∀ z ∉ L.lattice, L.derivWeierstrassP z ^ 2 = 4 * (℘[L] z - a) ^ 2 * (℘[L] z + 2 * a) :=
    fun z hz => by rw [L.derivWeierstrassP_sq z hz, ha2, ha3]; ring
  obtain ⟨z, hz, h⟩ := L.exists_weierstrassP_eq a
  exact L.weierstrassP_ne_of_repeated_root a hrel hz h

end PeriodPair
