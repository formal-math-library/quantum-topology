import Canon.Lemmas.DerivedGeometry.QuasiSmooth.CellGenerators
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre

/-!
# The linear complex of a cell extension

With coefficients in a module over `H₀` of the extension, the linear complex of a cell extension
is that of the base extended by the cells, a cell going to the linear part of its differential.

* `DerivedGeometry.CellExtension.linearPart_incl_apply`: linear parts of old elements;
* `DerivedGeometry.CellExtension.linearDWith_mapDomain`: the differential on old chains;
* `DerivedGeometry.CellExtension.linearDWith_cell_apply`: the differential of a cell.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  (G : FreeGenerators B)

/-- An old element only involves old generators, with the pushed coefficients. -/
theorem linearPart_incl_apply (r : B.obj.carrier) (j : G.Index) :
    (E.generators G).linearPart (E.incl.hom.toAlgHom r) (E.baseIndex G j) =
      mapZeroHomology E.incl (G.linearPart r j) := by
  classical
  rw [linearPart_map (E.generators G) G E.incl]
  induction G.linearPart r using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, Finsupp.zero_apply, Finsupp.zero_apply, map_zero]
  | add p q hp hq => rw [LinearMap.map_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, map_add]
  | single i c =>
    rw [linearComplexMap_single, ← E.gen_baseIndex G i, FreeGenerators.linearPart_gen,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : i = j
    · rw [if_pos h, if_pos ((E.baseIndex_inj G).2 h), mul_one]
    · rw [if_neg h, if_neg (mt (E.baseIndex_inj G).1 h), mul_zero, map_zero]

/-- An old element involves no cell. -/
theorem linearPart_incl_cell (r : B.obj.carrier) (j : E.Index) :
    (E.generators G).linearPart (E.incl.hom.toAlgHom r) (E.cellIndex G j) = 0 := by
  rw [linearPart_map (E.generators G) G E.incl]
  induction G.linearPart r using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, Finsupp.zero_apply]
  | add p q hp hq => rw [LinearMap.map_add, Finsupp.add_apply, hp, hq, add_zero]
  | single i c =>
    rw [linearComplexMap_single, ← E.gen_baseIndex G i, FreeGenerators.linearPart_gen,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne (E.baseIndex_ne_cellIndex G i j).symm, smul_zero]

variable (N : Type u) [AddCommGroup N] [Module E.total.zeroHomology N] [Module B.zeroHomology N]
  (hN : ∀ (c : B.zeroHomology) (y : N), c • y = mapZeroHomology E.incl c • y)
include hN

/-- The differential on old chains. -/
theorem linearDWith_mapDomain (x : G.Index →₀ N) :
    (E.generators G).linearDWith N (Finsupp.mapDomain (E.baseIndex G) x) =
      Finsupp.mapDomain (E.baseIndex G) (G.linearDWith N x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [Finsupp.mapDomain_add, map_add, hp, hq, map_add, Finsupp.mapDomain_add]
  | single i y =>
    rw [Finsupp.mapDomain_single]
    refine Finsupp.ext fun l => ?_
    rw [FreeGenerators.linearDWith_single, E.gen_baseIndex, ← E.incl.hom.map_d]
    rcases E.generators_cases G l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h),
        G.linearDWith_single, E.linearPart_incl_apply, hN]
    · rw [E.linearPart_incl_cell, zero_smul, Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i', h⟩
        exact E.baseIndex_ne_cellIndex G i' j h)]

/-- The differential of a cell bounding an old element, at an old generator. -/
theorem linearDWith_cell_apply (j : E.Index) (y : N) {z : B.obj.carrier}
    (hz : E.total.obj.d (E.gen j) = E.incl.hom.toAlgHom z) (i : G.Index) :
    (E.generators G).linearDWith N (Finsupp.single (E.cellIndex G j) y) (E.baseIndex G i) =
      G.linearPart z i • y := by
  rw [FreeGenerators.linearDWith_single, E.gen_cellIndex, hz, E.linearPart_incl_apply, hN]

omit [Module B.zeroHomology N] hN in
/-- The differential of a cell bounding an old element has no cell component. -/
theorem linearDWith_cell_cell (j : E.Index) (y : N) {z : B.obj.carrier}
    (hz : E.total.obj.d (E.gen j) = E.incl.hom.toAlgHom z) (l : E.Index) :
    (E.generators G).linearDWith N (Finsupp.single (E.cellIndex G j) y) (E.cellIndex G l) = 0 := by
  rw [FreeGenerators.linearDWith_single, E.gen_cellIndex, hz, E.linearPart_incl_cell, zero_smul]

end DerivedGeometry.CellExtension
