/-
The winding number of loop classes of the circle of circumference one.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Winding numbers by lifts to the line

* `UnitAddCircle.winding`: the winding number of a loop class at `0`, as a homomorphism.
* `UnitAddCircle.winding_of_lift`: it is read off from the end of any lift.
* `UnitAddCircle.exists_lift`: every path has a lift from every point over its start.
* `UnitAddCircle.windingAlong`: the winding number pulled back along a map to the circle.
-/

noncomputable section

open scoped unitInterval

namespace UnitAddCircle

/-- A base point of the covering of the circle by the line. -/
def lineBase : ((↑) : ℝ → UnitAddCircle) ⁻¹' {0} :=
  ⟨0, by simp⟩

/-- The winding number of loop classes of the circle at `0`. -/
def winding : FundamentalGroup UnitAddCircle 0 →* Multiplicative ℤ :=
  MonoidHom.mk' (fun c => Multiplicative.ofAdd ⌊((Multiplicative.toAdd
    (((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite lineBase
      c).unop) : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)⌋) fun a b => by
    simp only [map_mul, MulOpposite.unop_mul, toAdd_mul, AddSubgroup.coe_add, ← ofAdd_add]
    generalize (Multiplicative.toAdd (((AddCircle.isAddQuotientCoveringMap_coe
      (1 : ℝ)).fundamentalGroupToMulOpposite lineBase a).unop) : AddSubgroup.zmultiples (1 : ℝ)) = u
    generalize (Multiplicative.toAdd (((AddCircle.isAddQuotientCoveringMap_coe
      (1 : ℝ)).fundamentalGroupToMulOpposite lineBase b).unop) : AddSubgroup.zmultiples (1 : ℝ)) = v
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 u.2
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 v.2
    rw [← hm, ← hn]
    simp [add_comm]

/-- A loop with a lift from `0` to `m` has winding number `m`. -/
theorem winding_of_lift {m : ℤ} {b : ℝ} (hm : b = m) (L : Path (0 : UnitAddCircle) 0)
    (P : Path (0 : ℝ) b) (h : ∀ s, ((P s : ℝ) : UnitAddCircle) = L s) :
    winding (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
      Multiplicative.ofAdd m := by
  have hp := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  have hb : (b : UnitAddCircle) = 0 := by rw [← P.target, h 1, L.target]
  have h1 : (hp.isCoveringMap.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) lineBase : ℝ) = b :=
    congrArg Subtype.val (hp.isCoveringMap.monodromy_eq_of_map_eq (ey := ⟨b, hb⟩)
      (Path.Homotopic.Quotient.mk P)
      (by exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h))))
  have h2 := hp.unop_fundamentalGroupToMulOpposite_smul (e := lineBase)
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))
  refine congrArg Multiplicative.ofAdd (Int.floor_eq_iff.2 ?_)
  have h3 : ((Multiplicative.toAdd ((hp.fundamentalGroupToMulOpposite lineBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))).unop) :
        AddSubgroup.zmultiples (1 : ℝ)) : ℝ) = b := by
    rw [← h1, ← h2, ← toAdd_vadd, AddSubgroup.vadd_def, vadd_eq_add]
    exact (add_zero _).symm
  rw [h3, hm]
  exact ⟨le_rfl, lt_add_one _⟩

/-- Every path of the circle has a lift from every point over its start. -/
theorem exists_lift {x y : UnitAddCircle} (L : Path x y) {a : ℝ} (ha : (a : UnitAddCircle) = x) :
    ∃ (b : ℝ) (P : Path a b), ∀ s, ((P s : ℝ) : UnitAddCircle) = L s := by
  have hc := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  have h0 : L.toContinuousMap 0 = (a : UnitAddCircle) := L.source.trans ha.symm
  exact ⟨_, ⟨hc.liftPath L.toContinuousMap a h0, hc.liftPath_zero _ a h0, rfl⟩,
    fun s => congrFun (hc.liftPath_lifts L.toContinuousMap a h0) s⟩

variable {X : Type*} [TopologicalSpace X] (f : C(X, UnitAddCircle)) {x₀ : X}

/-- The winding number of the image of a loop class under a map to the circle. -/
def windingAlong (h : f x₀ = 0) : FundamentalGroup X x₀ →* Multiplicative ℤ :=
  winding.comp (FundamentalGroup.mapOfEq f h)

/-- A loop along which a lift of the map rises by `m` has winding number `m`. -/
theorem windingAlong_of_lift (h : f x₀ = 0) (L : Path x₀ x₀) {m : ℤ} {b : ℝ} (hm : b = m)
    (P : Path (0 : ℝ) b) (hP : ∀ s, ((P s : ℝ) : UnitAddCircle) = f (L s)) :
    windingAlong f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
      Multiplicative.ofAdd m := by
  show winding (FundamentalGroup.mapOfEq f h _) = _
  rw [FundamentalGroup.mapOfEq_apply]
  exact winding_of_lift hm ((L.map f.continuous).cast h.symm h.symm) P hP

end UnitAddCircle

end
