/-
McShane's extension formula for a continuous family of functions on a family of compact sets.
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Basic

/-!
# McShane's Lipschitz extension with a parameter

For a compact parameter space `S`, a continuous family of maps `p u : S → X` into a metric space
and a continuous family of real functions `g u : S → ℝ`, the formula
`infExt p g L u x = inf over σ of (g u σ + L * dist x (p u σ))` is `L`-Lipschitz in `x`, jointly
continuous in `(u, x)`, and on the image of `p u` it gives back `g u` as soon as `g u` is
`L`-Lipschitz there for the distance of `X`.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace ParametricMcShane

variable {U S X : Type*} [TopologicalSpace U] [TopologicalSpace S] [CompactSpace S]
  [PseudoMetricSpace X]

/-- McShane's extension formula for a family of functions given along a family of compact sets:
at the parameter `u` the set is the image of `p u`, the function on it is `g u`. -/
noncomputable def infExt (p : U → S → X) (g : U → S → ℝ) (L : ℝ≥0) (u : U) (x : X) : ℝ :=
  sInf ((fun σ => g u σ + L * dist x (p u σ)) '' univ)

variable {p : U → S → X} {g : U → S → ℝ} {L : ℝ≥0}

/-- The extension is jointly continuous in the parameter and the point. -/
theorem continuous_infExt (hp : Continuous fun q : U × S => p q.1 q.2)
    (hg : Continuous fun q : U × S => g q.1 q.2) :
    Continuous fun q : U × X => infExt p g L q.1 q.2 := by
  have h : Continuous (Function.uncurry fun (q : U × X) (σ : S) => g q.1 σ + L * dist q.2 (p q.1 σ)) := by
    have h1 : Continuous fun r : (U × X) × S => g r.1.1 r.2 :=
      hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous fun r : (U × X) × S => p r.1.1 r.2 :=
      hp.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h3 : Continuous fun r : (U × X) × S => dist r.1.2 (p r.1.1 r.2) :=
      (continuous_snd.comp continuous_fst).dist h2
    exact h1.add (continuous_const.mul h3)
  exact isCompact_univ.continuous_sInf h

/-- The values whose infimum defines the extension are bounded below. -/
theorem bddBelow_infExt (hp : Continuous fun q : U × S => p q.1 q.2)
    (hg : Continuous fun q : U × S => g q.1 q.2) (u : U) (x : X) :
    BddBelow ((fun σ => g u σ + L * dist x (p u σ)) '' univ) := by
  refine (isCompact_univ.image ?_).bddBelow
  have h1 : Continuous fun σ : S => g u σ := hg.comp (Continuous.prodMk_right u)
  have h2 : Continuous fun σ : S => p u σ := hp.comp (Continuous.prodMk_right u)
  exact h1.add (continuous_const.mul (continuous_const.dist h2))

/-- For each value of the parameter the extension is `L`-Lipschitz. -/
theorem lipschitzWith_infExt (hp : Continuous fun q : U × S => p q.1 q.2)
    (hg : Continuous fun q : U × S => g q.1 q.2) (u : U) :
    LipschitzWith L (infExt p g L u) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have : infExt p g L u = fun _ => sInf (∅ : Set ℝ) := by
      funext x
      simp [infExt, Set.eq_empty_of_isEmpty]
    rw [this]
    exact LipschitzWith.const' _
  refine LipschitzWith.of_le_add_mul L fun x y => ?_
  rw [← sub_le_iff_le_add]
  refine le_csInf ((univ_nonempty).image _) ?_
  rintro _ ⟨σ, -, rfl⟩
  rw [sub_le_iff_le_add]
  calc infExt p g L u x ≤ g u σ + L * dist x (p u σ) :=
        csInf_le (bddBelow_infExt hp hg u x) ⟨σ, mem_univ _, rfl⟩
    _ ≤ g u σ + L * dist y (p u σ) + L * dist x y := by
        rw [add_assoc, ← mul_add, add_comm (dist y (p u σ))]
        gcongr
        exact dist_triangle _ _ _

/-- On the set, the extension returns the given function, provided that function is Lipschitz
for the distance of the ambient space. -/
theorem infExt_apply (hp : Continuous fun q : U × S => p q.1 q.2)
    (hg : Continuous fun q : U × S => g q.1 q.2) {u : U}
    (hL : ∀ σ σ' : S, g u σ - g u σ' ≤ L * dist (p u σ) (p u σ')) (σ₀ : S) :
    infExt p g L u (p u σ₀) = g u σ₀ := by
  have hS : Nonempty S := ⟨σ₀⟩
  refine le_antisymm ?_ ?_
  · have := csInf_le (bddBelow_infExt (L := L) hp hg u (p u σ₀)) ⟨σ₀, mem_univ _, rfl⟩
    simpa [infExt] using this
  · refine le_csInf ((univ_nonempty).image _) ?_
    rintro _ ⟨σ, -, rfl⟩
    have := hL σ₀ σ
    show g u σ₀ ≤ g u σ + L * dist (p u σ₀) (p u σ)
    exact sub_le_iff_le_add'.1 this

end ParametricMcShane
