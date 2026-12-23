import Canon.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Submersions of submanifolds are open

## Main results

* `HigherBord.IsSubmersiveOnAt.eventually_exists_eq`: near its value at a point where it is
  submersive, a linear map on a submanifold takes all values that it may take.
-/

open Filter Topology

namespace HigherBord

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Submersions of submanifolds are open.**  If the linear map `p`, which maps the set `S` to a
translate of `D`, is submersive at `x`, then near `p x` every value in the translate is taken near
`x`. -/
theorem IsSubmersiveOnAt.eventually_exists_eq {m : ℕ} {S : Set E} {p : E →ₗ[ℝ] V}
    {D : Submodule ℝ V} {x : E} (h : IsSubmersiveOnAt m S p D x) (hS : ∀ e ∈ S, p e - p x ∈ D)
    {W : Set E} (hW : W ∈ 𝓝 x) : ∀ᶠ v in 𝓝 (p x), v - p x ∈ D → ∃ e ∈ S ∩ W, p e = v := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ D
  obtain ⟨hx, c, F, -, ⟨hF, hsurj, U, hU, hxU, hSU⟩, -, hD⟩ := h
  obtain ⟨ρ, hρ⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  have hρD (v : V) (hv : v ∈ D) : (ρ v : V) = v :=
    congrArg Subtype.val (LinearMap.congr_fun hρ ⟨v, hv⟩)
  let π : E →L[ℝ] D := LinearMap.toContinuousLinearMap (ρ.comp p)
  have hΦ : HasStrictFDerivAt (fun e => (F e, π e)) ((fderiv ℝ F x).prod π) x :=
    (hF.contDiffAt.hasStrictFDerivAt (by simp)).prodMk π.hasStrictFDerivAt
  have hrange : ((fderiv ℝ F x).prod π).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, w⟩ -
    obtain ⟨e₁, he₁⟩ := hsurj u
    obtain ⟨e₂, he₂, hpe₂⟩ := hD (w - π e₁ : D) (w - π e₁).2
    refine ⟨e₁ + e₂, Prod.ext ?_ ?_⟩
    · change fderiv ℝ F x (e₁ + e₂) = u
      rw [map_add, he₁, he₂, add_zero]
    · change π (e₁ + e₂) = w
      have h₂ : π e₂ = w - π e₁ := (congrArg ρ hpe₂).trans (LinearMap.congr_fun hρ (w - π e₁))
      rw [map_add, h₂, add_sub_cancel]
  have hFx : F x = 0 := ((Set.ext_iff.1 hSU x).1 ⟨hx, hxU⟩).1
  have hUW : (fun e => (F e, π e)) '' (U ∩ W) ∈ 𝓝 (F x, π x) := by
    rw [← hΦ.map_nhds_eq_of_surj hrange]
    exact image_mem_map (inter_mem (hU.mem_nhds hxU) hW)
  have hg : Continuous fun v : V => ((0 : Fin c → ℝ), ρ v) :=
    continuous_const.prodMk ρ.continuous_of_finiteDimensional
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := p x) (by rw [← hFx]; exact hUW)]
    with v hv hvD
  obtain ⟨e, ⟨heU, heW⟩, he⟩ := hv
  have heS : e ∈ S := ((Set.ext_iff.1 hSU e).2 ⟨congrArg Prod.fst he, heU⟩).1
  refine ⟨e, ⟨heS, heW⟩, sub_eq_zero.1 ?_⟩
  have h₁ : p e - v ∈ D := by simpa using D.sub_mem (hS e heS) hvD
  rw [← hρD _ h₁, map_sub]
  have h₂ : ρ (p e) = ρ v := congrArg Prod.snd he
  rw [h₂, sub_self, Submodule.coe_zero]

end HigherBord
