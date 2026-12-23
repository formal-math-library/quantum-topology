/-
Chains for a path of almost complex structures and another parameter of the path.
-/
import Canon.Lemmas.BareCurves.CurveValue

/-!
# Chains at other times

Four-chains for the parts of a threefold, along a path of almost complex structures, are also chains
for the path with another parameter, for example for a constant path.

## Main definition

* `BareCurves.ChainSystem.comp`: the chains at the times `τ t`.

## Main result

* `BareCurves.ChainSystem.value_comp`: the values of curves for these chains.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type}
  {part : EuclideanSpace ℝ (Fin 3) → ι} {J : ℝ → EndoField E X} {i : thickening F → X}

namespace ChainSystem

/-- The chains at the times `τ t`. -/
def comp (C : ChainSystem part J i) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ChainSystem part (J ∘ τ) i where
  room := C.room
  piece := C.piece
  piece_le := C.piece_le
  scale := C.scale ∘ Prod.map τ id
  direction := C.direction ∘ Prod.map τ id
  carrier := C.carrier
  orientation := C.orientation
  edge k := C.edge k ∘ τ
  toFun k := C.toFun k ∘ Prod.map τ id
  isOpenEmbedding_room := C.isOpenEmbedding_room
  contMDiff_room := C.contMDiff_room
  mem_piece_iff := C.mem_piece_iff
  isCore t := C.isCore (τ t)
  scale_pos q := C.scale_pos _
  contDiffOn_scale := C.contDiffOn_scale.comp (hτ.prodMap contDiff_id).contDiffOn fun _ h => h
  direction_eq t := C.direction_eq (τ t)
  direction_ne_zero t := C.direction_ne_zero (τ t)
  contDiffOn_direction := C.contDiffOn_direction.comp (hτ.prodMap contDiff_id).contDiffOn
    fun _ h => h
  isWall k t := C.isWall k (τ t)
  contMDiffOn_toFun k := (C.contMDiffOn_toFun k).comp
    ((hτ.prodMap contDiff_id).contMDiff.prodMap contMDiff_id).contMDiffOn fun _ h => h
  notMem k t := C.notMem k (τ t)
  exists_isCompact k T hT Z hZ hZ' := by
    obtain ⟨Y, hY, h⟩ := C.exists_isCompact k (τ '' T) (hT.image hτ.continuous) Z hZ hZ'
    exact ⟨Y, hY, fun t ht => h (τ t) (mem_image_of_mem τ ht)⟩

/-- The value of a curve at the time `t` for the chains at the times `τ t`. -/
theorem value_comp {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]
    (C : ChainSystem part J i) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (a : ι → Rˣ) (z : Rˣ)
    (b : BareMap (∅ : Set X) → R) (Φ : Homfly.ClosedLink F → V) (t : ℝ)
    (u : BareMap (range i)) :
    (C.comp hτ).value a z b Φ (t, u) = C.value a z b Φ (τ t, u) :=
  rfl

end ChainSystem

end BareCurves
