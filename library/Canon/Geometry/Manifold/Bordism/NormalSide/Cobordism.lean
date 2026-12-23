import Canon.Geometry.Manifold.Bordism.NormalSide.Closed
import Mathlib.LinearAlgebra.Basis.SMul

noncomputable section

universe u

namespace NormalSide

open Set Topology Filter Module
open scoped Manifold ContDiff

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

section Linear

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Two bases of `V` that begin with the images of bases of `U` inside the kernel of a form `l`,
with last vectors on which `l` takes values of one sign: if one is positive for `o` iff its first
part is positive for `σ`, so is the other. -/
theorem orientation_iff_of_mul_pos (l : V →ₗ[ℝ] ℝ) (T : U →ₗ[ℝ] V) (hT : ∀ u, l (T u) = 0)
    (o : Orientation ℝ V (Fin (n + 1))) (σ : Orientation ℝ U (Fin n))
    (e e' : Basis (Fin n) ℝ U) (c c' : Basis (Fin (n + 1)) ℝ V)
    (hc : ∀ i, c i.castSucc = T (e i)) (hc' : ∀ i, c' i.castSucc = T (e' i))
    (hpos : 0 < l (c (Fin.last n)) * l (c' (Fin.last n)))
    (ho' : c'.orientation = o ↔ e'.orientation = σ) :
    c.orientation = o ↔ e.orientation = σ := by
  set a := c'.repr (c (Fin.last n)) (Fin.last n)
  have hlc : l (c (Fin.last n)) = a * l (c' (Fin.last n)) := by
    conv_lhs => rw [← c'.sum_repr (c (Fin.last n))]
    rw [map_sum, Fin.sum_univ_castSucc]
    simp [hc', hT, a]
  have ha : 0 < a := by
    rw [hlc] at hpos
    by_contra hna
    have : a * l (c' (Fin.last n)) * l (c' (Fin.last n)) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hna) (mul_self_nonneg _)
    linarith
  have := Module.Finite.of_basis c
  have := Module.Finite.of_basis e
  have hV : Fintype.card (Fin (n + 1)) = finrank ℝ V := (Module.finrank_eq_card_basis c).symm
  have hU : Fintype.card (Fin n) = finrank ℝ U := (Module.finrank_eq_card_basis e).symm
  have hdet : c'.det c = a * e'.det e := det_eq T e' e c' c hc' hc
  have hcc : c'.orientation = c.orientation ↔ e'.orientation = e.orientation := by
    rw [c'.orientation_eq_iff_det_pos c, e'.orientation_eq_iff_det_pos e, hdet]
    exact ⟨fun h => pos_of_mul_pos_right h ha.le, fun h => mul_pos ha h⟩
  rw [orientation_eq_iff_iff hV c'.orientation c.orientation o,
    orientation_eq_iff_iff hU e'.orientation e.orientation σ] at hcc
  tauto

/-- The basis `c` with its last vector negated. -/
def negLast (c : Basis (Fin (n + 1)) ℝ V) : Basis (Fin (n + 1)) ℝ V :=
  c.unitsSMul (Function.update 1 (Fin.last n) (-1))

/-- Negating the last vector leaves the first vectors as they are. -/
theorem negLast_castSucc (c : Basis (Fin (n + 1)) ℝ V) (i : Fin n) :
    negLast c i.castSucc = c i.castSucc := by
  rw [negLast, Basis.unitsSMul_apply, Function.update_of_ne (Fin.castSucc_ne_last i)]
  simp

/-- The last vector of `negLast c` is the opposite of that of `c`. -/
theorem negLast_last (c : Basis (Fin (n + 1)) ℝ V) :
    negLast c (Fin.last n) = -c (Fin.last n) := by
  rw [negLast, Basis.unitsSMul_apply, Function.update_self]
  simp

end Linear

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

/-- Out-boundaries against the boundary orientation: along a smooth embedding into the boundary,
some positive normal points outward at every point iff `σ` is the boundary orientation. -/
theorem lemmaCobOut : LemmaCobOut n M Y := by
  intro o σ ι hι hrange
  constructor
  · intro h y c e hc hneg
    have hb := lastCoord_eq_zero_of_mem_boundary (hrange (mem_range_self y))
    obtain ⟨w, ⟨e', c', hc', hcw', ho'⟩, hout⟩ := h y
    have hw : lastCoord n w < 0 := (pointsOutward_iff.1 hout).2
    have hneg' : lastCoord n (c (Fin.last n)) < 0 := hneg
    refine orientation_iff_of_mul_pos (U := TangentSpace (𝓡 n) y)
      (V := TangentSpace (𝓑 n) (ι y)) (lastCoord n : ModelE n →ₗ[ℝ] ℝ)
      (mfderiv (𝓡 n) (𝓑 n) ι y).toLinearMap (fun u => lastCoord_mfderiv ι y hb u)
      (o.toFun (ι y)) (σ.toFun y) e e' c c' hc hc' ?_ ho'
    have hm := mul_pos_of_neg_of_neg hneg' hw
    rw [← hcw'] at hm
    exact hm
  · intro h y
    have hb := lastCoord_eq_zero_of_mem_boundary (hrange (mem_range_self y))
    obtain ⟨w, hw⟩ := positiveNormalExists o.toFun σ.toFun ι hι y
    have hsq := mul_pos_of_isPositiveNormal hb hw hw
    obtain ⟨e, c, hc, hcw, -⟩ := hw
    have key : ∀ c₀ : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y)),
        (∀ i, c₀ i.castSucc = mfderiv (𝓡 n) (𝓑 n) ι y (e i)) →
        lastCoord n (c₀ (Fin.last n)) < 0 →
        ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w ∧
          PointsOutward (𝓑 n) (ι y) w :=
      fun c₀ hc₀ hl =>
        ⟨c₀ (Fin.last n), ⟨e, c₀, hc₀, rfl, h y c₀ e hc₀ hl⟩, pointsOutward_iff.2 ⟨hb, hl⟩⟩
    have hne : lastCoord n w ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hsq
      exact hsq.false
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact key c hc (hcw ▸ hlt)
    · refine key (negLast c) (fun i => by rw [negLast_castSucc]; exact hc i) ?_
      rw [negLast_last, lastCoord_neg, hcw]
      linarith

/-- The outgoing end of every cobordism is an out-boundary for the orientations carried. -/
theorem cobOut : CobOut.{u} n := by
  intro Y₀ Y₁ W
  have hbd : range W.inclOut ⊆ (𝓑 n).boundary W.W := by
    rw [← W.range_union]
    exact subset_union_right
  refine ⟨inferInstance, inferInstance, W.isSmoothEmbedding_inclOut, fun y => ?_,
    (lemmaCobOut W.orientation Y₁.orientation W.inclOut W.isSmoothEmbedding_inclOut hbd).2
      W.isBoundaryOrientation_out⟩
  have hIn : IsClosed (range W.inclIn) :=
    (isCompact_range W.isSmoothEmbedding_inclIn.contMDiff.continuous).isClosed
  have hOut : IsClosed (range W.inclOut) :=
    (isCompact_range W.isSmoothEmbedding_inclOut.contMDiff.continuous).isClosed
  have hx : W.inclOut y ∈ (𝓑 n).boundary W.W := hbd (mem_range_self y)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn (F := (𝓑 n).boundary W.W) (x := W.inclOut y))
      (range W.inclIn) (range W.inclOut) hIn hOut
      (by rw [W.range_union]; exact connectedComponentIn_subset _ _)
      (by rw [W.disjoint_range.inter_eq, inter_empty]) with hs | hs
  · exact (disjoint_left.1 W.disjoint_range (hs (mem_connectedComponentIn hx))
      (mem_range_self y)).elim
  · exact hs

end NormalSide
