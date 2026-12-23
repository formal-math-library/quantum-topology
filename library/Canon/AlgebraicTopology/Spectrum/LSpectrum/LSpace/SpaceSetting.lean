import Canon.Lemmas.Topology.CompactlyGeneratedTopology
import Mathlib.Topology.Algebra.MulAction

/-!
# Topological and compactly generated spaces

Constructions that mix products, quotients and mapping spaces are carried out among topological
spaces or among compactly generated spaces. In the second setting a product carries the compactly
generated topology made from the product topology. `SpaceSetting` says which setting is meant, so
that such a construction is written once.

## Main definitions

* `SpaceSetting`: topological spaces or compactly generated spaces.
* `SpaceSetting.Space`: the space of a setting made from a topological space.
* `SpaceSetting.IsSpace`: the spaces of a setting.
* `SpaceSetting.ContinuousSMul`: a monoid action that is continuous on the product of the setting.
-/

universe u v w

open Topology TopologicalSpace

namespace AdditionalLemmas

/-- The kind of spaces in which a construction is carried out. -/
inductive SpaceSetting
  /-- Topological spaces. A product has the product topology. -/
  | topological
  /-- Compactly generated spaces, with no separation condition. A product has the compactly
  generated topology made from the product topology. -/
  | compactlyGenerated

namespace SpaceSetting

/-- A topological space `X` as a space of a setting: `X` itself, or `X` with the compactly generated
topology made from its topology. The product of a setting is `𝒯.Space (X × Y)`. -/
def Space (_𝒯 : SpaceSetting) (X : Type w) : Type w := X

variable (𝒯 : SpaceSetting)

/-- The topology that a setting makes from a topology. -/
instance (X : Type w) [TopologicalSpace X] : TopologicalSpace (𝒯.Space X) :=
  match 𝒯 with
  | .topological => inferInstanceAs (TopologicalSpace X)
  | .compactlyGenerated => .compactlyGenerated.{w} X

/-- A space of a setting: any topological space, or a compactly generated space. -/
class IsSpace (𝒯 : SpaceSetting) (X : Type w) [TopologicalSpace X] : Prop where
  /-- The setting makes no new open sets. -/
  continuous_id : Continuous (Y := 𝒯.Space X) (id : X → X)

/-- An action `M × X → X` that is continuous on the product of a setting. -/
class ContinuousSMul (𝒯 : SpaceSetting) (M : Type u) (X : Type v) [TopologicalSpace M]
    [TopologicalSpace X] [SMul M X] : Prop where
  /-- `(m, x) ↦ m • x` is continuous on the product of the setting. -/
  continuous_smul : Continuous fun p : 𝒯.Space (M × X) => p.1 • p.2

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The topology that a setting makes is finer. -/
theorem continuous_id : Continuous (X := 𝒯.Space X) (id : X → X) := by
  cases 𝒯
  · exact _root_.continuous_id
  · exact continuous_id_iff_le.2 compactlyGenerated_le_self

/-- A continuous map is continuous for the topologies that a setting makes. -/
theorem continuous_map {f : X → Y} (hf : Continuous f) :
    Continuous (X := 𝒯.Space X) (Y := 𝒯.Space Y) f := by
  cases 𝒯
  · exact hf
  · have h := continuous_compactlyGenerated_map hf
    exact h

/-- A continuous map from a space of a setting is continuous for the topology that the setting makes
on its target. -/
theorem IsSpace.continuous_rng [𝒯.IsSpace X] {f : X → Y} (hf : Continuous f) :
    Continuous (Y := 𝒯.Space Y) f :=
  (𝒯.continuous_map hf).comp (IsSpace.continuous_id (𝒯 := 𝒯))

/-- Every topological space is a space of the setting of topological spaces. -/
instance : topological.IsSpace X := ⟨_root_.continuous_id⟩

instance [DiscreteTopology X] : 𝒯.IsSpace X := ⟨continuous_of_discreteTopology⟩

instance (M : Type u) (X : Type v) [TopologicalSpace M] [TopologicalSpace X] [SMul M X]
    [_root_.ContinuousSMul M X] : topological.ContinuousSMul M X :=
  ⟨_root_.ContinuousSMul.continuous_smul⟩

/-- The space of a setting made from a topological space is a space of that setting. -/
instance : 𝒯.IsSpace (𝒯.Space X) := by
  cases 𝒯
  · exact ⟨_root_.continuous_id⟩
  · have h := continuous_from_compactlyGenerated (X := X)
      (Y := compactlyGenerated.Space (compactlyGenerated.Space X)) id fun S g => by
        have hg := continuous_compactlyGenerated_of_compactSpace g.continuous
        have hg' := continuous_compactlyGenerated_of_compactSpace
          (X := compactlyGenerated.Space X) hg
        exact hg'
    exact ⟨h⟩

/-- A quotient of a space of a setting is a space of that setting. -/
theorem IsSpace.coinduced [𝒯.IsSpace X] {Y : Type w} (f : X → Y) :
    @IsSpace 𝒯 Y (.coinduced f inferInstance) := by
  let : TopologicalSpace Y := .coinduced f inferInstance
  have h : Continuous (Y := 𝒯.Space Y) f := IsSpace.continuous_rng 𝒯 continuous_coinduced_rng
  exact @IsSpace.mk 𝒯 Y _ (continuous_coinduced_dom.2 h)

/-- A disjoint union of spaces of a setting is a space of that setting. -/
instance {ι : Type} {X : ι → Type w} [∀ i, TopologicalSpace (X i)] [∀ i, 𝒯.IsSpace (X i)] :
    𝒯.IsSpace (Σ i, X i) := by
  have h i := IsSpace.continuous_rng 𝒯 (continuous_sigmaMk (σ := X) (i := i))
  exact ⟨continuous_sigma h⟩

/-- A compact Hausdorff space is a space of every setting. -/
instance [CompactSpace X] [T2Space X] : 𝒯.IsSpace X := by
  cases 𝒯
  · infer_instance
  · have h := continuous_compactlyGenerated_of_compactSpace (_root_.continuous_id (X := X))
    exact ⟨h⟩

/-- A map out of the compactly generated space made from `X` is continuous as soon as its composites
with the continuous maps from compact Hausdorff spaces to `X` are. -/
theorem continuous_of_forall_compHaus {Y : Type v} [TopologicalSpace Y] {f : X → Y}
    (h : ∀ (S : CompHaus.{w}) (g : C(S, X)), Continuous fun s => f (g s)) :
    Continuous (X := compactlyGenerated.Space X) f := by
  have hf := continuous_from_compactlyGenerated f h
  exact hf

end SpaceSetting

end AdditionalLemmas
