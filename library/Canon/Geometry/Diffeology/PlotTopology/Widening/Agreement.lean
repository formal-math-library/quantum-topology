import Canon.Geometry.Diffeology.PlotTopology

universe u v w

namespace TopologicalSpace

open Topology

variable {X : Type u} {ι : Type v} {J : ι → Type w} [∀ i, TopologicalSpace (J i)]

/-- The printed open sets of the plot topology: `U ⊆ X` is open iff every preimage `p i ⁻¹' U`
is open. This is the description of the open sets as stated in the source.
See more: Schommer-Pries, Invertible topological field theories, Definition 2.1 (p. 15). -/
def IsPrintedPlotOpen (p : ∀ i, J i → X) (U : Set X) : Prop :=
  ∀ i, IsOpen (p i ⁻¹' U)

/-- The printed extremal property: `t` makes every plot continuous, and it is finer (`≤` in
Mathlib's order) than every topology making every plot continuous. This records the
characterisation of the plot topology as the finest topology making all plots continuous.
See more: Schommer-Pries, Invertible topological field theories, Definition 2.1 (p. 15). -/
def IsPrintedFinestPlotTopology (p : ∀ i, J i → X) (t : TopologicalSpace X) : Prop :=
  (∀ i, Continuous[_, t] (p i)) ∧
    ∀ t' : TopologicalSpace X, (∀ i, Continuous[_, t'] (p i)) → t ≤ t'

/-- A set is open in the plot topology iff its preimage under every plot is open. -/
theorem isOpen_plotTopology_iff (p : ∀ i, J i → X) (U : Set X) :
    IsOpen[plotTopology p] U ↔ ∀ i, IsOpen (p i ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

/-- The plot topology is finer than `t` iff every plot is continuous into `(X, t)`. -/
theorem plotTopology_le_iff (p : ∀ i, J i → X) (t : TopologicalSpace X) :
    plotTopology p ≤ t ↔ ∀ i, Continuous[_, t] (p i) :=
  iSup_le_iff.trans (forall_congr' fun _ => continuous_iff_coinduced_le.symm)

/-- Every plot is continuous into `(X, τ)` iff the plot topology is finer than `τ`. -/
theorem forall_continuous_iff_plotTopology_le (p : ∀ i, J i → X) (τ : TopologicalSpace X) :
    (∀ i, Continuous[_, τ] (p i)) ↔ plotTopology p ≤ τ :=
  (plotTopology_le_iff p τ).symm

/-- Every plot `p i` is continuous for the plot topology. -/
theorem continuous_plotTopology (p : ∀ i, J i → X) (i : ι) :
    Continuous[_, plotTopology p] (p i) :=
  (plotTopology_le_iff p (plotTopology p)).1 le_rfl i

/-- The open sets of the plot topology are the printed ones. -/
theorem isOpen_plotTopology_iff_isPrintedPlotOpen (p : ∀ i, J i → X) (U : Set X) :
    IsOpen[plotTopology p] U ↔ IsPrintedPlotOpen p U :=
  isOpen_plotTopology_iff p U

/-- A topology on `X` has exactly the printed open sets iff it is the plot topology. -/
theorem forall_isOpen_iff_isPrintedPlotOpen_iff (p : ∀ i, J i → X) (t : TopologicalSpace X) :
    (∀ U : Set X, IsOpen[t] U ↔ IsPrintedPlotOpen p U) ↔ t = plotTopology p := by
  rw [TopologicalSpace.ext_iff]
  exact forall_congr' fun U => by rw [isOpen_plotTopology_iff_isPrintedPlotOpen]

/-- A topology on `X` is the finest one making every plot continuous iff it is the plot
topology. -/
theorem isPrintedFinestPlotTopology_iff (p : ∀ i, J i → X) (t : TopologicalSpace X) :
    IsPrintedFinestPlotTopology p t ↔ t = plotTopology p := by
  refine ⟨fun h => le_antisymm (h.2 _ (continuous_plotTopology p))
    ((plotTopology_le_iff p t).2 h.1), ?_⟩
  rintro rfl
  exact ⟨continuous_plotTopology p, fun t' ht' => (plotTopology_le_iff p t').2 ht'⟩

end TopologicalSpace
