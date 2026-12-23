/-
Filters that run into points of the unit circle through a map into the open disc.
-/
import Canon.Lemmas.FareySet.Circular
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact

/-!
# Cusps at points of the boundary circle

Let a space `E` be drawn in the open unit disc by a map `h`, and let `h` run into the point
`e ^ (i θ c)` of the unit circle along a filter `cusp c`, for every point `c` of a cyclically
ordered set, three points being in strict cyclic order exactly when their angles are.  This
file draws the first consequences, which hold for any such family of filters: the angles of
different points are different, the filters of different points are disjoint, the angle of a
point is determined by the map, and the filters leave every compact set of `E`.

## Main statements

* `FareySet.angle_injective_of_sbtw_iff`: a map to the circle of angles that preserves and
  reflects the strict cyclic order of at least three points is injective.
* `FareySet.disjoint_of_tendsto_toCircle`: the filters of different points are disjoint.
* `FareySet.le_cocompact_of_tendsto_toCircle`: a filter along which a continuous map into the
  open unit disc runs into a point of the unit circle leaves every compact set.
* `FareySet.angle_eq_of_tendsto_toCircle`: the point of the circle is determined by the filter.
-/

open Filter Topology

namespace FareySet

variable {E C : Type*}

/-- Among three distinct points, one is different from two given points. -/
theorem exists_ne_ne_of_three (h3 : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) (x y : C) :
    ∃ z : C, z ≠ x ∧ z ≠ y := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := h3
  by_cases ha : a = x ∨ a = y
  · by_cases hb : b = x ∨ b = y
    · refine ⟨c, ?_, ?_⟩
      · rintro rfl
        rcases ha with rfl | rfl
        · exact hac rfl
        · rcases hb with rfl | rfl
          · exact hbc rfl
          · exact hab rfl
      · rintro rfl
        rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact hab rfl
          · exact hbc rfl
        · exact hac rfl
    · push Not at hb
      exact ⟨b, hb.1, hb.2⟩
  · push Not at ha
    exact ⟨a, ha.1, ha.2⟩

variable [CircularOrder C]

/-- A map from a cyclically ordered set with at least three points to the circle of angles that
preserves and reflects the strict cyclic order is injective. -/
theorem angle_injective_of_sbtw_iff {θ : C → Real.Angle}
    (hθ : ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c))
    (h3 : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) : Function.Injective θ := by
  intro x y hxy
  by_contra hne
  obtain ⟨z, hzx, hzy⟩ := exists_ne_ne_of_three h3 x y
  rcases sbtw_or_sbtw hzx hzy hne with h | h
  · have := (hθ z x y).1 h
    rw [hxy] at this
    exact sbtw_irrefl_right this
  · have := (hθ z y x).1 h
    rw [hxy] at this
    exact sbtw_irrefl_right this

/-- Different angles give different points of the unit circle in the complex plane. -/
theorem toCircle_coe_injective : Function.Injective fun α : Real.Angle => (α.toCircle : ℂ) := by
  intro α β h
  have h' := congrArg (fun z : ℂ => (Complex.arg z : Real.Angle)) h
  simpa only [Real.Angle.arg_toCircle] using h'

/-- **A chart in the disc separates the cusps.**  If a map runs into the point `e ^ (i θ c)` of
the unit circle along the filter `cusp c` for every point `c` of a cyclically ordered set with
at least three points, and three points are in strict cyclic order exactly when their angles
are, then the filters of two different points are disjoint. -/
theorem disjoint_of_tendsto_toCircle {cusp : C → Filter E} {h : E → ℂ} {θ : C → Real.Angle}
    (hlim : ∀ c : C, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ)))
    (hθ : ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c))
    (h3 : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) {c d : C} (hcd : c ≠ d) :
    Disjoint (cusp c) (cusp d) := by
  have hne : ((θ c).toCircle : ℂ) ≠ (θ d).toCircle := fun e =>
    hcd (angle_injective_of_sbtw_iff hθ h3 (toCircle_coe_injective e))
  exact (hlim c).disjoint (disjoint_nhds_nhds.2 hne) (hlim d)

variable [TopologicalSpace E]

/-- **A chart in the disc sends the cusps to infinity.**  A filter along which a continuous map
into the open unit disc runs into a point of the unit circle leaves every compact set. -/
theorem le_cocompact_of_tendsto_toCircle {F : Filter E} {h : E → ℂ} {α : Real.Angle}
    (hc : Continuous h) (hlt : ∀ e : E, ‖h e‖ < 1)
    (hlim : Tendsto h F (𝓝 ((α.toCircle : ℂ)))) : F ≤ cocompact E := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  have hKc : IsClosed (h '' K) := (hK.image hc).isClosed
  have hmem : (α.toCircle : ℂ) ∉ h '' K := by
    rintro ⟨e, -, he⟩
    have := hlt e
    rw [he, Circle.norm_coe] at this
    exact lt_irrefl _ this
  refine mem_of_superset (hlim (hKc.isOpen_compl.mem_nhds hmem)) fun e he => hKs fun heK => ?_
  exact he (Set.mem_image_of_mem h heK)

omit [TopologicalSpace E] in
/-- The point of the unit circle into which a map runs along a proper filter is determined by
the map and the filter. -/
theorem angle_eq_of_tendsto_toCircle {F : Filter E} [F.NeBot] {h : E → ℂ} {α β : Real.Angle}
    (hα : Tendsto h F (𝓝 ((α.toCircle : ℂ)))) (hβ : Tendsto h F (𝓝 ((β.toCircle : ℂ)))) :
    α = β :=
  toCircle_coe_injective (tendsto_nhds_unique hα hβ)

end FareySet
