/-
The winding class of products, powers and lifts of maps to the circle.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.FibersOverCircle

/-!
# The class of a map to the circle

The winding number of the image of a loop is additive in the map, depends only on its homotopy
class, and is not identically zero for a locally trivial map on a compact connected space.

## Main results

* `Circle.windingNumber_mul_apply`, `Circle.windingNumber_zpow_apply`,
  `Circle.windingNumber_eq_of_homotopic_maps`
* `Circle.ne_one_of_trivializations`
-/

open scoped Topology
open Filter Bundle

namespace Circle

variable {N : Type*} [TopologicalSpace N] {x₀ : N}

/-- The class of a pointwise product is the sum of the classes. -/
theorem windingNumber_mul_apply (f g : C(N, Circle)) (γ : FundamentalGroup N x₀) :
    windingNumber ((f * g) x₀) (FundamentalGroup.map (f * g) x₀ γ) =
      windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) *
        windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) := by
  have h : ∀ z (δ : FundamentalGroup Circle z), windingNumber z δ = fundamentalGroupEquiv z δ :=
    ofAdd_round_monodromy_exp
  rw [h, h, h, fundamentalGroupEquiv_map_mul]

/-- Homotopic maps have one class. -/
theorem windingNumber_eq_of_homotopic_maps {f g : C(N, Circle)} (hfg : f.Homotopic g)
    (γ : FundamentalGroup N x₀) :
    windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) =
      windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) := by
  have h : ∀ z (δ : FundamentalGroup Circle z), windingNumber z δ = fundamentalGroupEquiv z δ :=
    ofAdd_round_monodromy_exp
  rw [h, h, fundamentalGroupEquiv_map_eq_of_homotopic hfg]

/-- The class of a power is that multiple of the class. -/
theorem windingNumber_zpow_apply (n : ℤ) (f : C(N, Circle)) (γ : FundamentalGroup N x₀) :
    windingNumber ((f ^ n) x₀) (FundamentalGroup.map (f ^ n) x₀ γ) =
      windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) ^ n := by
  have h : ∀ z (δ : FundamentalGroup Circle z), windingNumber z δ = fundamentalGroupEquiv z δ :=
    ofAdd_round_monodromy_exp
  have e : f ^ n = (⟨fun w => w ^ n, continuous_zpow n⟩ : C(Circle, Circle)).comp f :=
    ContinuousMap.ext fun _ => rfl
  rw [h, h, e, FundamentalGroup.map_comp_apply]
  exact fundamentalGroupEquiv_map_zpow n _ _

/-- A locally trivial map on a compact connected space has a non-trivial class. -/
theorem ne_one_of_trivializations [CompactSpace N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ, windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) : φ ≠ 1 := by
  rintro rfl
  have h1 : ∀ γ : FundamentalGroup N x₀, FundamentalGroup.map f x₀ γ = 1 := fun γ => by
    have h := (ofAdd_round_monodromy_exp (f x₀) _).symm.trans (hφ γ)
    exact (fundamentalGroupEquiv (f x₀)).injective (h.trans (map_one _).symm)
  have : Nonempty N := ⟨x₀⟩
  obtain ⟨x₁, hx₁⟩ := exists_map_nhds_ne_of_map_eq_one f x₀ h1
  obtain ⟨e, he⟩ := hf (f x₁)
  exact hx₁ (e.map_proj_nhds (e.mem_source.2 he))

end Circle
