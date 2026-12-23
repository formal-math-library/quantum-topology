import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.CellComplex

/-!
# The linear complex of a cell extension

The linear complex of a cell extension of a semifree algebra is that of the base, with
coefficients pushed to `H₀` of the extension, enlarged by the cells; the differential of a cell
attached along a cycle of the base is the linear part of the cycle.  So exactness of the base
above the degrees of the cells passes to the extension.

* `DerivedGeometry.CellExtension.exists_linearDWith_eq_of_lt`: exactness above the cells.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  (G : FreeGenerators B)

theorem d_gen_baseIndex (i : G.Index) :
    E.total.obj.d ((E.generators G).gen (E.baseIndex G i)) =
      E.incl.hom.toAlgHom (B.obj.d (G.gen i)) := by
  rw [E.gen_baseIndex G]
  exact (E.incl.hom.map_d _).symm

theorem baseIndex_injective : Function.Injective (E.baseIndex G) :=
  fun _ _ h => (E.baseIndex_inj G).1 h

variable (N : Type u) [AddCommGroup N] [Module E.total.zeroHomology N]

omit [Module E.total.zeroHomology N] in
/-- A combination vanishing on the cells is one of generators of the base. -/
theorem exists_eq_mapDomain {z : (E.generators G).Index →₀ N}
    (hz : ∀ l, z (E.cellIndex G l) = 0) :
    ∃ w : G.Index →₀ N, w.mapDomain (E.baseIndex G) = z := by
  refine ⟨z.comapDomain _ (baseIndex_injective E G).injOn,
    Finsupp.mapDomain_comapDomain _ (baseIndex_injective E G) _ fun i hi => ?_⟩
  rcases E.generators_cases G i with ⟨j, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨j, rfl⟩
  · exact absurd (hz l) (Finsupp.mem_support_iff.1 hi)

/-- Exactness of the linear complex of the base, with any coefficients, in a degree above those
of the cells passes to the extension. -/
theorem exists_linearDWith_eq_of_lt {d : ℕ} (hd : ∀ l, E.degree l < d)
    (hG : ∀ (N : Type u) [AddCommGroup N] [Module B.zeroHomology N] (z : G.Index →₀ N),
      (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith N z = 0 →
        ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z)
    (z : (E.generators G).Index →₀ N) (hz : ∀ i, (E.generators G).degree i ≠ d → z i = 0)
    (hzd : (E.generators G).linearDWith N z = 0) :
    ∃ w : (E.generators G).Index →₀ N, (∀ i, (E.generators G).degree i ≠ d + 1 → w i = 0) ∧
      (E.generators G).linearDWith N w = z := by
  let _ := Module.compHom N (mapZeroHomology E.incl).toRingHom
  obtain ⟨z', rfl⟩ := E.exists_eq_mapDomain G N fun l =>
    hz _ (by rw [degree_cellIndex]; exact (hd l).ne)
  have hbase : ∀ i, z' i = z'.mapDomain (E.baseIndex G) (E.baseIndex G i) := fun i =>
    (Finsupp.mapDomain_apply (baseIndex_injective E G) z' i).symm
  obtain ⟨w, hw, hwz⟩ := hG N z' (fun i hi => (hbase i).trans (hz _ hi))
    (Finsupp.mapDomain_injective (baseIndex_injective E G) (by
      rw [← E.linearDWith_mapDomain G N (fun _ _ => rfl), hzd, Finsupp.mapDomain_zero]))
  refine ⟨w.mapDomain (E.baseIndex G), fun i hi => ?_, ?_⟩
  · rcases E.generators_cases G i with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · rw [Finsupp.mapDomain_apply (baseIndex_injective E G)]
      exact hw j hi
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => E.baseIndex_ne_cellIndex G j l hj
  · rw [E.linearDWith_mapDomain G N (fun _ _ => rfl), hwz]

end DerivedGeometry.CellExtension
