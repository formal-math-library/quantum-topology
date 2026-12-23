/-
The values that a map takes at several points near a given point, read in coordinates.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Values taken at several points

A map that reads `N` in coordinates of the source and of the target takes near a point a value at
`m` points exactly if `N` does. So the set of these values is the same in all coordinates, which
tells the versions of a normal form apart.

* `ComplementaryLemmas.SingularityIndex.multipleValues`: the values taken at `m` different points.
* `ComplementaryLemmas.SingularityIndex.eventually_mem_multipleValues_iff`: they agree in two normal
  forms of one map.
* `ComplementaryLemmas.SingularityIndex.tendsto_root`: the roots of a polynomial are small when its
  coefficients are.
-/

open Set Filter
open scoped Topology

namespace ComplementaryLemmas.SingularityIndex

/-- The values that a map takes at (at least) `m` different points. -/
def multipleValues {Z W : Type*} (N : Z → W) (m : ℕ) : Set W :=
  {w | ∃ z : Fin m ↪ Z, ∀ i, N (z i) = w}

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- Let `f` read `N` near `p` in coordinates `u` of the source and `ψ` of the target, where the
solutions `z` of `N z = w` are near `u p` when `w` is near `ψ (f p)`. Then `f` takes a value `y`
near `f p` at `m` points near `p` exactly if `N` takes the value `ψ y` at `m` points. -/
theorem exists_forall_eventually_iff {f : X → Y} {p : X} (hf : ContinuousAt f p) {u : X → Z}
    (hu : 𝓝 (u p) ≤ map u (𝓝 p)) (hui : ∃ V ∈ 𝓝 p, InjOn u V) {ψ : Y → W}
    (hψ : ContinuousAt ψ (f p)) (hinj : ∃ U ∈ 𝓝 (f p), InjOn ψ U) {N : Z → W}
    (hN : comap N (𝓝 (ψ (f p))) ≤ 𝓝 (u p)) (h : ∀ᶠ x in 𝓝 p, ψ (f x) = N (u x)) (m : ℕ) :
    ∃ V₀ ∈ 𝓝 p, ∀ V ∈ 𝓝 p, V ⊆ V₀ → ∀ᶠ y in 𝓝 (f p),
      (∃ x : Fin m ↪ X, ∀ i, x i ∈ V ∧ f (x i) = y) ↔ ψ y ∈ multipleValues N m := by
  obtain ⟨U, hU, hi⟩ := hinj
  obtain ⟨V₁, hV₁, hi'⟩ := hui
  refine ⟨_, inter_mem hV₁ (inter_mem h (hf hU)), fun V hV hV₀ => ?_⟩
  obtain ⟨D, hD, hDW⟩ := mem_comap.1 (hN (hu (image_mem_map hV)))
  filter_upwards [hU, hψ hD] with y hy hyD
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨fun i => u (x i), fun i j hij => x.injective ?_⟩, fun i => ?_⟩
    · exact hi' (hV₀ (hx i).1).1 (hV₀ (hx j).1).1 hij
    · have h1 : ψ (f (x i)) = N (u (x i)) := (hV₀ (hx i).1).2.1
      exact h1.symm.trans (congrArg ψ (hx i).2)
  · rintro ⟨z, hz⟩
    have hzV : ∀ i, z i ∈ u '' V := fun i => hDW (by rw [mem_preimage, hz i]; exact hyD)
    choose x hxV hxz using hzV
    refine ⟨⟨x, fun i j hij => z.injective ?_⟩, fun i => ⟨hxV i, ?_⟩⟩
    · rw [← hxz i, ← hxz j, hij]
    · have hx := hV₀ (hxV i)
      refine hi hx.2.2 hy ?_
      have h1 : ψ (f (x i)) = N (u (x i)) := hx.2.1
      rw [h1, hxz, hz i]

/-- If a map reads `N` and `N'` near a point in two ways, then `N` and `N'` take corresponding
values at `m` points. -/
theorem eventually_mem_multipleValues_iff {Z' W' : Type*} [TopologicalSpace Z']
    [TopologicalSpace W'] {f : X → Y} {p : X} (hf : ContinuousAt f p) {u : X → Z}
    (hu : 𝓝 (u p) ≤ map u (𝓝 p)) (hui : ∃ V ∈ 𝓝 p, InjOn u V) {ψ : Y → W}
    (hψ : ContinuousAt ψ (f p)) (hinj : ∃ U ∈ 𝓝 (f p), InjOn ψ U) {N : Z → W}
    (hN : comap N (𝓝 (ψ (f p))) ≤ 𝓝 (u p)) (h : ∀ᶠ x in 𝓝 p, ψ (f x) = N (u x))
    {u' : X → Z'} (hu' : 𝓝 (u' p) ≤ map u' (𝓝 p)) (hui' : ∃ V ∈ 𝓝 p, InjOn u' V) {ψ' : Y → W'}
    (hψ' : ContinuousAt ψ' (f p)) (hinj' : ∃ U ∈ 𝓝 (f p), InjOn ψ' U) {N' : Z' → W'}
    (hN' : comap N' (𝓝 (ψ' (f p))) ≤ 𝓝 (u' p)) (h' : ∀ᶠ x in 𝓝 p, ψ' (f x) = N' (u' x))
    (m : ℕ) : ∀ᶠ y in 𝓝 (f p), ψ y ∈ multipleValues N m ↔ ψ' y ∈ multipleValues N' m := by
  obtain ⟨V, hV, hV₁⟩ := exists_forall_eventually_iff hf hu hui hψ hinj hN h m
  obtain ⟨V', hV', hV₂⟩ := exists_forall_eventually_iff hf hu' hui' hψ' hinj' hN' h' m
  filter_upwards [hV₁ _ (inter_mem hV hV') inter_subset_left,
    hV₂ _ (inter_mem hV hV') inter_subset_right] with y h₁ h₂
  exact h₁.symm.trans h₂

/-- The roots of `x ^ d = a + b x + c x ^ 2`, where `d ≥ 3`, tend to zero with the
coefficients. -/
theorem tendsto_root {α : Type*} {l : Filter α} {x a b c : α → ℝ} {d : ℕ} (hd : 3 ≤ d)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0))
    (h : ∀ t, x t ^ d = a t + b t * x t + c t * x t ^ 2) : Tendsto x l (𝓝 0) := by
  have hs : Tendsto (fun t => |a t| + |b t| + |c t|) l (𝓝 0) := by
    simpa using (ha.abs.add hb.abs).add hc.abs
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  have hr' : 0 < min r 1 := lt_min hr one_pos
  filter_upwards [hs.eventually (gt_mem_nhds (pow_pos hr' d))] with t hst
  rw [Real.dist_eq, sub_zero]
  set s := |a t| + |b t| + |c t|
  have hs1 : s < 1 := hst.trans_le (pow_le_one₀ hr'.le (min_le_right _ _))
  have h0 : |x t| ^ d ≤ |a t| + |b t| * |x t| + |c t| * |x t| ^ 2 := by
    rw [← abs_pow, h, ← abs_mul, ← abs_pow, ← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hx1 : |x t| < 1 := by
    by_contra hx
    rw [not_lt] at hx
    have h1 : |x t| ^ 3 ≤ |x t| ^ d := pow_le_pow_right₀ hx hd
    have h2 : |x t| ^ 3 ≤ s * |x t| ^ 2 := by
      refine (h1.trans h0).trans ?_
      have e1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hx : (1 : ℝ) ≤ |x t| ^ 2)
        (abs_nonneg (a t))
      have e2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hx two_ne_zero) (abs_nonneg (b t))
      simp only [s]
      linarith
    have h3 : 0 < |x t| ^ 2 := by positivity
    have h4 : |x t| ≤ s := le_of_mul_le_mul_right (by linarith [pow_succ |x t| 2]) h3
    linarith
  have h1 : |x t| ^ d ≤ s := by
    refine h0.trans ?_
    have e1 := mul_le_mul_of_nonneg_left hx1.le (abs_nonneg (b t))
    have e2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (abs_nonneg _) hx1.le)
      (abs_nonneg (c t))
    simp only [s]
    linarith
  exact (lt_of_pow_lt_pow_left₀ d hr'.le (h1.trans_lt hst)).trans_le (min_le_left _ _)

end ComplementaryLemmas.SingularityIndex
