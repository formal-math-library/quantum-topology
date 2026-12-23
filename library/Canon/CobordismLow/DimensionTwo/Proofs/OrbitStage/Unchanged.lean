import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitJet

/-!
# Points which a move leaves as they are

Where a move does nothing near a point of a member and the label there is kept, the moved family
has the same member near the point with the same value, so the point is critical for both or for
neither, with the same critical data.

## Main results

* `CobordismLow.DimensionTwo.Framed.IsMovedExtension.value_eq_of_eventuallyEq`.
* `CobordismLow.DimensionTwo.Framed.IsMovedExtension.mem_criticalSet_iff_of_eventuallyEq`.
* `CobordismLow.DimensionTwo.Framed.IsMovedExtension.isCriticalIn_of_eventuallyEq`.
-/

open Set Filter Canon.Bordism
open CobordismLow.Generic (Move)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure labelType) m k b}
  {W W' : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  {F : Move 2 N (Canon.TopologicalSimplex b.len)}
  {q : Coords N × Canon.TopologicalSimplex b.len}

/-- A point near which the move does nothing stays where it is. -/
theorem chartMap_eq_of_eventuallyEq (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0) :
    (F.chartMap q, q.2) = q := by
  simp [Move.chartMap, h0.self_of_nhds]

/-- The moved family has the same value at such a point, when the label is kept. -/
theorem IsMovedExtension.value_eq_of_eventuallyEq (hM : IsMovedExtension F x W f y W' f')
    (hf : IsFrameExtension x W f) (hq : q ∈ W) (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0)
    (hlab : ∀ hx hy, (value y ⟨inclPoint N (F.chartMap q, q.2), hy⟩).2 =
      (value x ⟨inclPoint N q, hx⟩).2)
    (hx : inclPoint N q ∈ x.family.total) (hy : inclPoint N q ∈ y.family.total) :
    value y ⟨inclPoint N q, hy⟩ = value x ⟨inclPoint N q, hx⟩ := by
  have he := chartMap_eq_of_eventuallyEq h0
  have hd : fibreDeriv F.chartMap q = ContinuousLinearMap.id ℝ (Coords N) :=
    (Filter.EventuallyEq.fderiv_eq (f₁ := fun e ↦ F.chartMap (e, q.2)) (f := id)
      (h0.mono fun e he ↦ by simp [Move.chartMap, he])).trans fderiv_id
  have hq' : q ∈ W' := he ▸ (hM.mem_open q).2 hq
  have hf' : ∀ i, f' q i = f q i := Fin.forall_fin_two.2 ⟨by
    have := hM.frame_eq q hq
    rwa [he, hd, ContinuousLinearMap.id_apply] at this, by
    have := hM.field_eq q hq
    rwa [he, hd, ContinuousLinearMap.id_apply] at this⟩
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · rw [hM.extension.2.2 q hq' hy i, hf', hf.2.2 q hq hx i]
  · have hy' : inclPoint N (F.chartMap q, q.2) ∈ y.family.total := (hM.mem_total q).2 hx
    rw [← hlab hx hy']
    exact congrArg (fun p ↦ (value y p).2) (Subtype.ext (congrArg (inclPoint N) he).symm)

/-- Such a point is critical for both families or for neither. -/
theorem IsMovedExtension.mem_criticalSet_iff_of_eventuallyEq
    (hM : IsMovedExtension F x W f y W' f') (hf : IsFrameExtension x W f) (hq : q ∈ W)
    (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0)
    (hlab : ∀ hx hy, (value y ⟨inclPoint N (F.chartMap q, q.2), hy⟩).2 =
      (value x ⟨inclPoint N q, hx⟩).2) :
    q ∈ criticalSet y N ↔ q ∈ criticalSet x N := by
  have hmem : inclPoint N q ∈ y.family.total ↔ inclPoint N q ∈ x.family.total := by
    have := hM.mem_total q
    rwa [chartMap_eq_of_eventuallyEq h0] at this
  refine ⟨fun ⟨hy, h⟩ ↦ ⟨hmem.1 hy, fun i ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨hmem.2 hx, fun i ↦ ?_⟩⟩
  · rw [← hM.value_eq_of_eventuallyEq hf hq h0 hlab (hmem.1 hy) hy]
    exact h i
  · rw [hM.value_eq_of_eventuallyEq hf hq h0 hlab hx (hmem.2 hx)]
    exact h i

/-- Such a point keeps its critical data. -/
theorem IsMovedExtension.isCriticalIn_of_eventuallyEq (hM : IsMovedExtension F x W f y W' f')
    (hf : IsFrameExtension x W f) (hq : q ∈ W)
    (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0)
    (hlab : ∀ hx hy, (value y ⟨inclPoint N (F.chartMap q, q.2), hy⟩).2 =
      (value x ⟨inclPoint N q, hx⟩).2)
    {Q : CriticalData → Prop} {hx : inclPoint N q ∈ x.family.total}
    {hy : inclPoint N q ∈ y.family.total} (h : IsCriticalIn Q x ⟨_, hx⟩) :
    IsCriticalIn Q y ⟨_, hy⟩ := by
  intro c hc hcrit
  rw [hM.value_eq_of_eventuallyEq hf hq h0 hlab hx hy] at hc ⊢
  have hfst : (inclPoint N q).1 = inclLinear 2 N q.1 := by rw [inclPoint_eq]
  have hsnd : (inclPoint N q).2 = q.2 := by rw [inclPoint_eq]
  have hproj : Tendsto (fun ξ ↦ projLinear 2 N (c ξ)) (𝓝 0) (𝓝 q.1) := by
    have h₁ := (projLinear 2 N).continuous.continuousAt.tendsto.comp
      (hc.apply_zero ▸ hc.continuousAt.tendsto : Tendsto c (𝓝 0) (𝓝 (inclPoint N q).1))
    rwa [hfst, projLinear_inclLinear] at h₁
  refine h c { hc with eventually_mem := ?_ } hcrit
  filter_upwards [hc.eventually_mem, hproj.eventually h0] with ξ hξ h0ξ
  obtain ⟨q₁, hq₁⟩ := exists_inclPoint (hM.chartBound.zero _ hξ)
  have hq₁' : q₁ = (projLinear 2 N (c ξ), q.2) := by
    rw [inclPoint_eq] at hq₁
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hq₁
    refine Prod.ext ?_ (e₂.trans hsnd)
    show q₁.1 = projLinear 2 N (c ξ)
    rw [← show inclLinear 2 N q₁.1 = c ξ from e₁, projLinear_inclLinear]
  have hmem := hM.mem_total q₁
  rw [show (F.chartMap q₁, q₁.2) = q₁ by simp [Move.chartMap, hq₁', h0ξ], hq₁] at hmem
  exact hmem.1 hξ

end CobordismLow.DimensionTwo.Framed
