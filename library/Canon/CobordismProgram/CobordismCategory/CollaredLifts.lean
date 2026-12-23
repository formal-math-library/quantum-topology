import Canon.CobordismProgram.CobordismCategory.Embedded
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Cobordisms whose tangential structure is constant near the walls

A morphism of the cobordism category `C_θ` is a manifold `W ⊂ [a₀, a₁] × ℝ^∞` that is a product near
the two walls, with a lift `l : W → B` of its Gauss map through `θ : B → BO(d)`. The Gauss map is
constant in time near the walls, but `l` may move with the time unless `θ` is injective. The
morphisms whose lift is constant there as well, so that it restricts to the given lifts on the
collars, are closed under composition and form a subcategory.

## Main definition

* `ComparisonTheorems.CobordismCategory.collaredLifts θ`: the morphisms whose lift is constant near the
  walls.
-/

open CategoryTheory Set

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {x y z : Obj θ}

namespace Cobordism

/-- For some `ε > 0` the `θ`-structure of the cobordism is that of the source `M₀` on
`[a₀, a₀ + ε) × M₀` and that of the target `M₁` on `(a₁ - ε, a₁] × M₁`. -/
def IsCollared (f : Cobordism x y) : Prop :=
  ∃ ε > 0, ∀ v b,
    (∀ t ∈ Ico x.time (x.time + ε), (atTime t v, b) ∈ f.graph ↔ (atTime x.time v, b) ∈ x.graph) ∧
    ∀ t ∈ Ioc (y.time - ε) y.time, (atTime t v, b) ∈ f.graph ↔ (atTime y.time v, b) ∈ y.graph

/-- The composite of two collared cobordisms is collared. -/
theorem IsCollared.comp {f : Cobordism x y} {g : Cobordism y z} (hf : f.IsCollared)
    (hg : g.IsCollared) : (f.comp g).IsCollared := by
  obtain ⟨ε, hε, h⟩ := hf
  obtain ⟨ε', hε', h'⟩ := hg
  refine ⟨min (min ε ε') (min (y.time - x.time) (z.time - y.time)), lt_min (lt_min hε hε')
    (lt_min (sub_pos.2 f.time_lt) (sub_pos.2 g.time_lt)), fun v b ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have := lt_min_iff.1 (sub_lt_iff_lt_add'.2 ht.2)
    rw [← (h v b).1 t ⟨ht.1, by linarith [(lt_min_iff.1 this.1).1]⟩]
    refine or_iff_left fun hq ↦ ?_
    linarith [(g.time_mem hq).1, atTime_zero t v, (lt_min_iff.1 this.2).1]
  · have := lt_min_iff.1 (sub_lt_comm.1 ht.1)
    rw [← (h' v b).2 t ⟨by linarith [(lt_min_iff.1 this.1).2], ht.2⟩]
    refine or_iff_right fun hq ↦ ?_
    linarith [(f.time_mem hq).2, atTime_zero t v, (lt_min_iff.1 this.2).2]

end Cobordism

/-- The morphisms of the cobordism category `C_θ` whose `θ`-structure **restricts to the given ones
on the collars**: the identities, and the cobordisms `(W, l)` from `(M₀, a₀, l₀)` to `(M₁, a₁, l₁)`
for which some `ε > 0` has `l (t, p) = l₀ p` on `[a₀, a₀ + ε) × M₀` and `l (t, p) = l₁ p` on
`(a₁ - ε, a₁] × M₁`.

See more: gmtw-homotopy-type-cobordism p.21
Convention: the source's C_θ has all lifts, also those that move with the time near the walls; these are the ones that agree with the given lifts near the boundary, as the bundle maps in Bun^∂ do; θ is any continuous map, for the source a Serre fibration. -/
inductive collaredLifts (θ : C(B, TopCat.infiniteGrassmannian d)) : MorphismProperty (Obj θ)
  | id (x : Obj θ) : collaredLifts θ (𝟙 x)
  | cobordism {x y : Obj θ} {f : Cobordism x y} (h : f.IsCollared) :
    collaredLifts θ (Hom.cobordism f : x ⟶ y)

/-- A cobordism belongs to them if and only if its `θ`-structure is constant near the walls. -/
theorem collaredLifts_cobordism_iff {f : Cobordism x y} :
    collaredLifts θ (Hom.cobordism f : x ⟶ y) ↔ f.IsCollared :=
  ⟨fun | .cobordism h => h, .cobordism⟩

/-- The identities and the composites belong to them. -/
instance : (collaredLifts θ).IsMultiplicative where
  id_mem := .id
  comp_mem f g hf hg := by
    cases hf with
    | id => simpa
    | cobordism hf =>
      cases hg with
      | id => exact .cobordism hf
      | cobordism hg => exact .cobordism (hf.comp hg)

end ComparisonTheorems.CobordismCategory
