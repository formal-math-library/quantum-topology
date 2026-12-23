/-
Loops round the ends of the punctured plane, carried to the base point.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.SolidTorusUnion
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisEndLoops

/-!
# Classes of loops round the ends

A map of the circle which runs once round an end of the punctured plane, followed by a power map,
gives at the base point the conjugates of the powers of the element of the end.

## Main results

* `Manifold3.exists_mapOfEq_transport_eq`: transport along a path commutes with maps.
* `Manifold3.exists_transport_endCircle_zpow_eq_conj`: the classes of the circles at the ends.
-/

open Set Function Topology FundamentalGroup unitInterval
open Path.Homotopic.Quotient (mk)
open Canon.AxisPunctures (complement base endWord endPoint endPt endCircle tie
  exists_tie_endCircle_eq_conj)

noncomputable section

namespace Manifold3

/-- The image under a map of a class carried to the base point is a carried class of the image
loop. -/
theorem exists_mapOfEq_transport_eq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) {μ : C(Circle, Y)} {ν : C(Circle, Z)} (h : f.comp μ = ν) {y : Y} {z : Z}
    (hy : f y = z) (c : Path (μ 1) y) :
    ∃ c' : Path (ν 1) z, ∀ β : FundamentalGroup Circle 1,
      mapOfEq f hy (fundamentalGroupMulEquivOfPath c (map μ 1 β)) =
        fundamentalGroupMulEquivOfPath c' (map ν 1 β) := by
  subst h hy
  refine ⟨c.map f.continuous, fun β => ?_⟩
  have hmap : ∀ a : FundamentalGroup Y y, mapOfEq f (rfl : f y = f y) a = map f y a := fun a => by
    induction a using Quotient.inductionOn with
    | _ l => exact mapOfEq_mk f rfl l
  exact (hmap _).trans ((map_fundamentalGroupMulEquivOfPath f c _).trans
    (congrArg _ (map_comp_apply f μ 1 β).symm))

variable {n : ℕ}

/-- A class of a map of the circle once round an end, carried to the base point, is a conjugate of
the power of the element of the end by its winding number. -/
theorem exists_transport_endCircle_eq_conj (l : Option (Fin n)) {r : ℝ} (hr : 0 < r)
    (hrn : r * (n + 4) ≤ 1) (μ : C(Circle, complement n))
    (hμ : ∀ t : ℝ, (μ (Circle.exp (2 * Real.pi * t))).1 = endPoint l r t)
    (c : Path (μ 1) (base n)) (β : FundamentalGroup Circle 1) :
    ∃ g, fundamentalGroupMulEquivOfPath c (map μ 1 β) =
      g * endWord l ^ (Circle.fundamentalGroupEquiv 1 β).toAdd * g⁻¹ := by
  set gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hgen : Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 :=
    Circle.fundamentalGroupEquiv_circleClass_id
  have hβ : β = gen ^ (Circle.fundamentalGroupEquiv 1 β).toAdd := by
    refine (Circle.fundamentalGroupEquiv 1).injective ?_
    rw [map_zpow, hgen, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  suffices h : ∃ g, fundamentalGroupMulEquivOfPath c (map μ 1 gen) = g * endWord l * g⁻¹ by
    obtain ⟨g, hg⟩ := h
    refine ⟨g, ?_⟩
    rw [← conj_zpow, ← hg]
    conv_lhs => rw [hβ]
    exact (congrArg _ (map_zpow _ _ _)).trans (map_zpow _ _ _)
  have hend : μ 1 = endPt l hr hrn := Subtype.ext (by
    have h := hμ 0
    rw [mul_zero, Circle.exp_zero] at h
    exact h)
  obtain ⟨g, hg⟩ := exists_tie_endCircle_eq_conj l hr hrn (mk (c.cast hend.symm rfl).symm)
  refine ⟨g, Eq.trans ?_ hg⟩
  have h1 : map μ 1 gen = fromPath (mk (circleLoop μ)) := rfl
  rw [fundamentalGroupMulEquivOfPath_apply, h1, tie]
  show (mk c.symm).trans ((mk (circleLoop μ)).trans (mk c)) =
    ((mk (c.cast hend.symm rfl).symm).trans (mk (endCircle l hr hrn))).trans
      (mk (c.cast hend.symm rfl).symm).symm
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg mk (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe]
  split_ifs <;> first | rfl | exact Subtype.ext (hμ _)

/-- A class of a power map followed by a circle once round an end, carried to the base point, is a
conjugate of the power of the element of the end. -/
theorem exists_transport_endCircle_zpow_eq_conj (l : Option (Fin n)) {r : ℝ} (hr : 0 < r)
    (hrn : r * (n + 4) ≤ 1) (μ : C(Circle, complement n))
    (hμ : ∀ t : ℝ, (μ (Circle.exp (2 * Real.pi * t))).1 = endPoint l r t) (q : ℤ)
    (c : Path (μ.comp (Circle.zpowMap q) 1) (base n)) (β : FundamentalGroup Circle 1) :
    ∃ g, fundamentalGroupMulEquivOfPath c (map (μ.comp (Circle.zpowMap q)) 1 β) =
      g * endWord l ^ (q * (Circle.fundamentalGroupEquiv 1 β).toAdd) * g⁻¹ := by
  set z : Circle := Circle.zpowMap q 1 with hz
  let s : Path z 1 := PathConnectedSpace.somePath z 1
  set α : FundamentalGroup Circle z := map (Circle.zpowMap q) 1 β with hα
  have hk : (Circle.fundamentalGroupEquiv 1 (fundamentalGroupMulEquivOfPath s α)).toAdd =
      q * (Circle.fundamentalGroupEquiv 1 β).toAdd := by
    rw [Circle.fundamentalGroupEquiv_mulEquivOfPath]
    refine (congrArg Multiplicative.toAdd (Circle.fundamentalGroupEquiv_map_zpow q 1 β)).trans ?_
    rw [toAdd_zpow, smul_eq_mul]
  obtain ⟨g, hg⟩ := exists_transport_endCircle_eq_conj l hr hrn μ hμ
    ((s.symm.map μ.continuous).trans c) (fundamentalGroupMulEquivOfPath s α)
  refine ⟨g, Eq.trans ?_ (hk ▸ hg)⟩
  rw [fundamentalGroupMulEquivOfPath_trans, ← map_fundamentalGroupMulEquivOfPath,
    fundamentalGroupMulEquivOfPath_symm_apply]
  exact congrArg _ (map_comp_apply μ (Circle.zpowMap q) 1 β)

end Manifold3
