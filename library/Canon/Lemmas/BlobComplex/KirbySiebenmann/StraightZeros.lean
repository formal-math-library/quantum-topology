/-
Zeros of a piecewise-linear map that is a coordinate along a straight direction.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs

/-!
# Zeros of piecewise-linear maps as manifolds

A piecewise-linear map `g` is a coordinate along a straight direction near `x` if there is a linear
map `s` with `g (y + s w) = g y + w` for `y` near `x` and small `w`.  Then its zeros near `x` form
a piecewise-linear manifold.

## Main results

* `PLTopology.sameGerm_of_section`
* `PLTopology.sameGerm_univ`: vector spaces of the same dimension have the same germs.
-/

open Set Filter Topology PLBlob Module

namespace PLTopology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The zeros of a piecewise-linear map** that is a coordinate along a straight direction near
the zero `x` form a piecewise-linear manifold there. -/
theorem sameGerm_of_section {g : E → F} {x : E} {s : F →ₗ[ℝ] E} (hg : ∃ U ∈ 𝓝 x, IsPLOn g U)
    (h0 : g x = 0) (hs : ∀ᶠ y in 𝓝 (x, (0 : F)), g (y.1 + s y.2) = g y.1 + y.2)
    (hd : finrank ℝ G + finrank ℝ F = finrank ℝ E) :
    SameGerm {y | g y = 0} x (univ : Set G) 0 := by
  have hinj : LinearMap.ker s = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    have h1 : Tendsto (fun c : ℝ => (x, c • w)) (𝓝 0) (𝓝 (x, (0 : F))) := by
      have : Continuous fun c : ℝ => (x, c • w) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨c, hc, hc0⟩ := ((h1.eventually hs).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ)) |>.exists
    have h2 : g (x + s (c • w)) = g x + c • w := hc
    rw [map_smul, hw, smul_zero, add_zero, left_eq_add] at h2
    exact (smul_eq_zero.1 h2).resolve_left hc0
  obtain ⟨l, hl⟩ := s.exists_leftInverse_of_injective hinj
  have hl' : ∀ w, l (s w) = w := fun w => LinearMap.congr_fun hl w
  have hls : Function.Surjective l := fun w => ⟨s w, hl' w⟩
  let P : E →ₗ[ℝ] LinearMap.ker l := (LinearMap.id - s ∘ₗ l).codRestrict _ fun v => by simp [hl']
  have hP : ∀ v, (P v : E) = v - s (l v) := fun v => rfl
  have hfr : finrank ℝ (LinearMap.ker l) = finrank ℝ G := by
    have := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hls, finrank_top] at this
    omega
  let e : LinearMap.ker l ≃ₗ[ℝ] G := LinearEquiv.ofFinrankEq _ _ hfr
  let k : G →ₗ[ℝ] E := (LinearMap.ker l).subtype ∘ₗ e.symm.toLinearMap
  have hk : ∀ w, l (k w) = 0 := fun w => (e.symm w).2
  have hPk : ∀ w, P (k w) = e.symm w := fun w => Subtype.ext (by
    rw [hP, hk, map_zero, sub_zero]; rfl)
  have hPs : ∀ w, P (s w) = 0 := fun w => Subtype.ext (by rw [hP, hl', sub_self]; rfl)
  have hkc : Continuous k := k.continuous_of_finiteDimensional
  have hsc : Continuous s := s.continuous_of_finiteDimensional
  have hlc : Continuous l := l.continuous_of_finiteDimensional
  obtain ⟨U, hU, hgU⟩ := hg
  have hgc : ContinuousAt g x := (hgU.1 x (mem_of_mem_nhds hU)).continuousAt hU
  have hkx : Tendsto (fun w : G => x + k w) (𝓝 0) (𝓝 x) := by
    have : Continuous fun w : G => x + k w := by fun_prop
    simpa using this.tendsto 0
  refine ⟨fun y => e (P (y - x)), fun w => x + k w - s (g (x + k w)), .of_affine h0 (by simp)
    ⟨univ, univ_mem, ?_⟩ ⟨_, hkx hU, ?_⟩ ?_ ?_⟩
  · exact (isPLOn_of_isLinearMap (e.toLinearMap ∘ₗ P).isLinear univ).comp
      ((isPLOn_id univ).sub (isPLOn_const x univ)) fun _ _ => mem_univ _
  · have h1 : IsPLOn (fun w : G => x + k w) ((fun w : G => x + k w) ⁻¹' U) :=
      (isPLOn_const x _).add (isPLOn_of_isLinearMap k.isLinear _)
    exact h1.sub ((isPLOn_of_isLinearMap s.isLinear univ).comp
      (hgU.comp h1 fun _ h => h) fun _ _ => mem_univ _)
  · have h1 : Tendsto (fun y => (y, -l (y - x))) (𝓝 x) (𝓝 (x, (0 : F))) := by
      have : Continuous fun y => (y, -l (y - x)) := by fun_prop
      simpa using this.tendsto x
    filter_upwards [h1.eventually hs] with y hy hy0
    refine ⟨mem_univ _, ?_⟩
    have h2 : k (e (P (y - x))) = y - x - s (l (y - x)) := by
      simp only [k, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact hP _
    have h3 : x + k (e (P (y - x))) = y + s (-l (y - x)) := by rw [h2, map_neg]; abel
    have h4 : g (y + s (-l (y - x))) = g y + -l (y - x) := hy
    change x + k (e (P (y - x))) - s (g (x + k (e (P (y - x))))) = y
    rw [h3, h4, show g y = 0 from hy0, zero_add, add_sub_cancel_right]
  · have h1 : Tendsto (fun w : G => (x + k w, -g (x + k w))) (𝓝 0) (𝓝 (x, (0 : F))) := by
      have := hkx.prodMk_nhds (hgc.tendsto.comp hkx).neg
      simpa [h0] using this
    filter_upwards [h1.eventually hs] with w hw _
    refine ⟨?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, hw, add_neg_cancel]
    · have : x + k w - s (g (x + k w)) - x = k w - s (g (x + k w)) := by abel
      simp only [this, map_sub, hPk, hPs, sub_zero, LinearEquiv.apply_symm_apply]

/-- Vector spaces of the same dimension have the same germs. -/
theorem sameGerm_univ (x : E) (hd : finrank ℝ G = finrank ℝ E) :
    SameGerm (univ : Set E) x (univ : Set G) 0 := by
  have h : {y : E | (0 : Fin 0 → ℝ) = 0} = univ :=
    Set.ext fun y => ⟨fun _ => mem_univ y, fun _ => rfl⟩
  rw [← h]
  exact sameGerm_of_section (g := fun _ : E => (0 : Fin 0 → ℝ)) (s := 0)
    ⟨univ, univ_mem, isPLOn_const _ _⟩ rfl (.of_forall fun _ => Subsingleton.elim _ _)
    (by simp [hd])

end PLTopology
