/-
Sections of the canonical bundle over the nonzero vectors.
-/
import Canon.Topology.VectorBundle.CanonicalQuotient

/-!
# Families of vectors and the canonical bundle over the nonzero vectors

Let `E` be a complex vector bundle over `B` and `g : Y → B`.  A continuous family `v` of nonzero
vectors of the fibres `E (g y)` is a map of `Y` to the nonzero vectors of `E`, and a second family
`w` gives the family of classes of `w y` modulo `v y`, a family of vectors of the canonical bundle.

## Main results

* `ComparisonTheorems.FramingNumber.nonzeroMap`: the map.
* `ComparisonTheorems.FramingNumber.continuous_mkQ`: the classes are continuous.
-/

open Bundle Bundle.canonicalQuotient Set Filter
open scoped Topology

namespace ComparisonTheorems.FramingNumber

variable {Y B F : Type} [TopologicalSpace Y] [TopologicalSpace B] {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace F E)]

/-- The map to the nonzero vectors given by a family of nonzero vectors. -/
def nonzeroMap (g : Y → B) (v : ∀ y, E (g y))
    (hv : Continuous fun y => (⟨g y, v y⟩ : TotalSpace F E)) (h0 : ∀ y, v y ≠ 0) :
    C(Y, nonzeroVectors F E) :=
  ⟨fun y => ⟨⟨g y, v y⟩, h0 y⟩, hv.subtype_mk _⟩

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]

/-- **The classes of a continuous family of vectors** modulo a continuous family of nonzero ones are
continuous. -/
theorem continuous_mkQ {g : Y → B} {v : ∀ y, E (g y)}
    (hv : Continuous fun y => (⟨g y, v y⟩ : TotalSpace F E)) (h0 : ∀ y, v y ≠ 0)
    {w : ∀ y, E (g y)} (hw : Continuous fun y => (⟨g y, w y⟩ : TotalSpace F E)) :
    Continuous fun y => (⟨nonzeroMap g v hv h0 y, mkQ (nonzeroMap g v hv h0 y) (w y)⟩ :
      TotalSpace (ModelFiber F) (Fiber F E)) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(nonzeroMap g v hv h0).continuous.continuousAt, ?_⟩
  set e := trivializationAt F E (g y₀)
  obtain ⟨Ψ, hfun⟩ : ∃ Ψ : F ≃L[ℂ] ℂ × ModelFiber F, ∀ z,
      trivializationAt (ModelFiber F) (Fiber F E) (nonzeroMap g v hv h0 y₀) z = chartFun e Ψ z :=
    ⟨_, fun _ => rfl⟩
  have hb₀ : g y₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E _
  have hg : ContinuousAt g y₀ := ((FiberBundle.continuous_proj F E).comp hv).continuousAt
  have hev : ∀ᶠ y in 𝓝 y₀, g y ∈ e.baseSet := hg (e.open_baseSet.mem_nhds hb₀)
  have h1 : ContinuousAt (fun y => (e (⟨g y, v y⟩ : TotalSpace F E)).2) y₀ :=
    (ContinuousAt.comp (e.continuousAt (e.mem_source.2 hb₀)) hv.continuousAt).snd
  have h2 : ContinuousAt (fun y => (e (⟨g y, w y⟩ : TotalSpace F E)).2) y₀ :=
    (ContinuousAt.comp (e.continuousAt (e.mem_source.2 hb₀)) hw.continuousAt).snd
  refine (((continuous_coord Ψ).continuousAt.comp h1).clm_apply h2).congr (hev.mono fun y hy => ?_)
  show coord Ψ _ _ = (trivializationAt (ModelFiber F) (Fiber F E) _ _).2
  rw [hfun]
  exact (congrArg₂ (fun w u => coord Ψ w u) (chartVec_eq e (v := nonzeroMap g v hv h0 y) hy)
    (congrFun (e.coe_linearMapAt_of_mem hy) (w y))).symm

end ComparisonTheorems.FramingNumber
