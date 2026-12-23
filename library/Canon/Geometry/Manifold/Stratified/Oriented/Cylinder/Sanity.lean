/-
Tests for the cylinder of a closed stratified manifold.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cylinder

/-!
# The cylinder

The interior of the cylinder is the open interval times the manifold, a stratum of it is a
stratum times the interval, and near the incoming end the positive direction points inwards.
-/

noncomputable section

namespace OrientedStratified.CylinderSanity

open Set Filter Topology TopologicalSpace

universe u

variable {n : ℕ} (M : Closed.{u} n)

theorem mem_interior (y : M.carrier) (s : unitInterval) :
    ((y, s) : (Bord.cylinder M).carrier) ∈ (Bord.cylinder M).strat.interior ↔
      0 < (s : ℝ) ∧ (s : ℝ) < 1 :=
  Cylinder.mem_interior_iff M.toMfd (y, s)

theorem mem_stratum (j : ℕ) (y : M.carrier) (s : unitInterval) :
    ((y, s) : (Bord.cylinder M).carrier) ∈ (Bord.cylinder M).strat.stratum (j + 1) ↔
      y ∈ M.strat.stratum j :=
  (Cylinder.mem_stratum_iff M.toMfd (j + 1) (y, s)).trans (by simp)

theorem stratum_zero_empty : (Bord.cylinder M).strat.stratum 0 = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨i, hi, -⟩ := (Cylinder.mem_stratum_iff M.toMfd 0 x).1 hx
    omega

theorem ends (y : M.carrier) :
    (Bord.cylinder M).inCollar.toFun (y, halfLineZero) = (y, 0) ∧
      (Bord.cylinder M).outCollar.toFun (y, halfLineZero) = (y, 1) :=
  ⟨Cylinder.collarMap_zero M.toMfd false y, Cylinder.collarMap_zero M.toMfd true y⟩

theorem incoming_collar_moves_up (y : M.carrier) (t : (Ici 0 : Set ℝ)) :
    (((Bord.cylinder M).inCollar.toFun (y, t)).2 : ℝ) < 1 / 2 :=
  Cylinder.collarMap_false_lt_half M.toMfd (y, t)

theorem outgoing_collar_stays_up (y : M.carrier) (t : (Ici 0 : Set ℝ)) :
    1 / 2 < (((Bord.cylinder M).outCollar.toFun (y, t)).2 : ℝ) :=
  Cylinder.half_lt_collarMap_true M.toMfd (y, t)

end OrientedStratified.CylinderSanity

end
