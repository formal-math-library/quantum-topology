import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.CellComplex
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Kaehler

/-!
# Degree one of the linear complex of a derived fibre

Let cells of degree one bound cycles `z j` of a semifree algebra `B`, as for the derived fibre of
functions with classes `φ j = [z j]`. If the linear complex of `B` is exact in degree one with
coefficients in `N`, a class of degree one of the linear complex of the extension is the same as
coefficients `ξ` with `∑ ξ j ⊗ dφ j = 0` in `N ⊗ Ω[H₀ B]`.

* `DerivedGeometry.CellExtension.sum_tmul_eq_zero_of_cycle`: the equation on cycles;
* `DerivedGeometry.CellExtension.exists_cycle_of_sum_tmul_eq_zero`: every solution is attained;
* `DerivedGeometry.CellExtension.exists_primitive_of_cell_eq_zero`: it determines the class.
-/

universe u

open CategoryTheory CommDGAlgCat
open scoped TensorProduct

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  (G : FreeGenerators B) {z : E.Index → B.zeroCycles}
  (hdeg : ∀ j, E.degree j = 1)
  (hz : ∀ j, E.total.obj.d (E.gen j) = E.incl.hom.toAlgHom (z j).1)
  (N : Type u) [AddCommGroup N] [Module E.total.zeroHomology N] [Module B.zeroHomology N]
  (hN : ∀ (c : B.zeroHomology) (y : N), c • y = mapZeroHomology E.incl c • y)

omit [Module E.total.zeroHomology N] [Module B.zeroHomology N] in
/-- The old components and the cell components of a chain. -/
theorem eq_mapDomain_add (w : (E.generators G).Index →₀ N) :
    w = Finsupp.mapDomain (E.baseIndex G)
          (Finsupp.comapDomain (E.baseIndex G) w fun _ _ _ _ h => (E.baseIndex_inj G).1 h) +
        Finsupp.mapDomain (E.cellIndex G)
          (Finsupp.comapDomain (E.cellIndex G) w fun _ _ _ _ h => (E.cellIndex_inj G).1 h) := by
  ext l
  rw [Finsupp.add_apply]
  rcases E.generators_cases G l with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h),
      Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G j i h.symm), add_zero]
    rfl
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h),
      Finsupp.mapDomain_apply (fun _ _ h => (E.cellIndex_inj G).1 h), zero_add]
    rfl

/-- The total boundary of cell coefficients, as an old chain of degree zero. -/
noncomputable def cellBoundary (ξ : E.Index →₀ N) : G.Index →₀ N :=
  ξ.sum fun j y => (G.linearPart (z j).1).mapRange (· • y) (zero_smul _ y)

omit [Module E.total.zeroHomology N] in
theorem cellBoundary_apply (ξ : E.Index →₀ N) (i : G.Index) :
    E.cellBoundary G (z := z) N ξ i = ξ.sum fun j y => G.linearPart (z j).1 i • y := by
  rw [cellBoundary, Finsupp.sum_apply]
  rfl

omit [Module E.total.zeroHomology N] in
theorem cellBoundary_degree (ξ : E.Index →₀ N) (i : G.Index) (hi : G.degree i ≠ 0) :
    E.cellBoundary G (z := z) N ξ i = 0 := by
  rw [cellBoundary_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  show G.linearPart (z j).1 i • ξ j = 0
  rw [G.linearPart_apply_eq_zero (z j).2.1 (by exact_mod_cast hi), zero_smul]

include hz hN in
/-- The differential of a sum of cells. -/
theorem linearDWith_mapDomain_cell (ξ : E.Index →₀ N) :
    (E.generators G).linearDWith N (Finsupp.mapDomain (E.cellIndex G) ξ) =
      Finsupp.mapDomain (E.baseIndex G) (E.cellBoundary G (z := z) N ξ) := by
  ext l
  rw [show Finsupp.mapDomain (E.cellIndex G) ξ = ξ.sum fun j => Finsupp.single (E.cellIndex G j)
    from rfl, map_finsuppSum, Finsupp.sum_apply]
  rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h),
      cellBoundary_apply]
    exact Finset.sum_congr rfl fun j _ => E.linearDWith_cell_apply G N hN j (ξ j) (hz j) i
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h)]
    exact Finset.sum_eq_zero fun j' _ => E.linearDWith_cell_cell G N j' (ξ j') (hz j') j

omit [Module E.total.zeroHomology N] in
/-- In `N ⊗ Ω` the boundary of cell coefficients is `∑ ξ j ⊗ dφ j`. -/
theorem sum_cellBoundary_tmul (ξ : E.Index →₀ N) :
    (E.cellBoundary G (z := z) N ξ).sum (fun i y => y ⊗ₜ[B.zeroHomology]
        KaehlerDifferential.D k B.zeroHomology (G.classZero (G.gen i))) =
      ξ.sum fun j y => y ⊗ₜ[B.zeroHomology]
        KaehlerDifferential.D k B.zeroHomology (B.toZeroHomology (z j)) := by
  rw [cellBoundary, Finsupp.sum_sum_index (h := fun i y => y ⊗ₜ[B.zeroHomology]
      KaehlerDifferential.D k B.zeroHomology (G.classZero (G.gen i)))
    (fun _ => TensorProduct.zero_tmul _ _) fun _ _ _ => TensorProduct.add_tmul _ _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (((G.linearPart (z j).1).mapRange (· • ξ j) (zero_smul _ _)).sum fun i y =>
    y ⊗ₜ[B.zeroHomology] _) = ξ j ⊗ₜ[B.zeroHomology] _
  rw [Finsupp.sum_mapRange_index (h := fun i y => y ⊗ₜ[B.zeroHomology]
      KaehlerDifferential.D k B.zeroHomology (G.classZero (G.gen i)))
      fun i => TensorProduct.zero_tmul _ _,
    show B.toZeroHomology (z j) = G.classZero (z j).1 from (congrArg B.toZeroHomology
      (Subtype.ext (DirectSum.decompose_of_mem_same _ (z j).2.1))).symm,
    ← G.kaehlerMap_linearPart, FreeGenerators.kaehlerMap, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul _ _ _)

include hz hN in
/-- The coefficients of a cycle of degree one solve the equation. -/
theorem sum_tmul_eq_zero_of_cycle (w : (E.generators G).Index →₀ N)
    (hdw : (E.generators G).linearDWith N w = 0) :
    (Finsupp.comapDomain (E.cellIndex G) w fun _ _ _ _ h => (E.cellIndex_inj G).1 h).sum
      (fun j y => y ⊗ₜ[B.zeroHomology]
        KaehlerDifferential.D k B.zeroHomology (B.toZeroHomology (z j))) = 0 := by
  rw [← E.sum_cellBoundary_tmul G N]
  rw [E.eq_mapDomain_add G N w, map_add, E.linearDWith_mapDomain G N hN,
    E.linearDWith_mapDomain_cell G hz N hN, ← Finsupp.mapDomain_add] at hdw
  have h := Finsupp.mapDomain_injective (fun _ _ e => (E.baseIndex_inj G).1 e)
    (hdw.trans Finsupp.mapDomain_zero.symm)
  rw [eq_neg_of_add_eq_zero_right h, ← map_neg, G.sum_tmul_linearDWith N]

include hz hN hdeg in
/-- Every solution comes from a cycle of degree one. -/
theorem exists_cycle_of_sum_tmul_eq_zero (ξ : E.Index →₀ N)
    (hξ : ξ.sum (fun j y => y ⊗ₜ[B.zeroHomology]
      KaehlerDifferential.D k B.zeroHomology (B.toZeroHomology (z j))) = 0) :
    ∃ w : (E.generators G).Index →₀ N, (∀ l, (E.generators G).degree l ≠ 1 → w l = 0) ∧
      (E.generators G).linearDWith N w = 0 ∧ ∀ j, w (E.cellIndex G j) = ξ j := by
  obtain ⟨a, ha, hda⟩ := G.exists_linearDWith_eq_of_kaehler N (E.cellBoundary G (z := z) N ξ)
    (E.cellBoundary_degree G N ξ) ((E.sum_cellBoundary_tmul G N ξ).trans hξ)
  refine ⟨Finsupp.mapDomain (E.cellIndex G) ξ - Finsupp.mapDomain (E.baseIndex G) a,
    fun l hl => ?_, ?_, fun j => ?_⟩
  · rw [Finsupp.sub_apply]
    rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h),
        ha i (by rwa [E.degree_baseIndex] at hl), Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨j, h⟩; exact E.baseIndex_ne_cellIndex G i j h.symm), sub_zero]
    · exact absurd ((E.degree_cellIndex G j).trans (hdeg j)) hl
  · rw [map_sub, E.linearDWith_mapDomain G N hN, E.linearDWith_mapDomain_cell G hz N hN, hda,
      sub_self]
  · rw [Finsupp.sub_apply, Finsupp.mapDomain_apply (fun _ _ h => (E.cellIndex_inj G).1 h),
      Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h), sub_zero]

include hN in
/-- If the old linear complex is exact in degree one, a cycle without cell components bounds. -/
theorem exists_primitive_of_cell_eq_zero
    (hB : ∀ x : G.Index →₀ N, (∀ i, G.degree i ≠ 1 → x i = 0) → G.linearDWith N x = 0 →
      ∃ η : G.Index →₀ N, (∀ i, G.degree i ≠ 2 → η i = 0) ∧ G.linearDWith N η = x)
    (w : (E.generators G).Index →₀ N) (hw : ∀ l, (E.generators G).degree l ≠ 1 → w l = 0)
    (hdw : (E.generators G).linearDWith N w = 0) (hcell : ∀ j, w (E.cellIndex G j) = 0) :
    ∃ η : (E.generators G).Index →₀ N, (∀ l, (E.generators G).degree l ≠ 2 → η l = 0) ∧
      (E.generators G).linearDWith N η = w := by
  have hw' : w = Finsupp.mapDomain (E.baseIndex G)
      (Finsupp.comapDomain (E.baseIndex G) w fun _ _ _ _ h => (E.baseIndex_inj G).1 h) := by
    ext l
    rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h)]
      rfl
    · rw [hcell, Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h)]
  rw [hw', E.linearDWith_mapDomain G N hN] at hdw
  obtain ⟨η, hη, hdη⟩ := hB _ (fun i hi => hw (E.baseIndex G i) hi)
    (Finsupp.mapDomain_injective (fun _ _ e => (E.baseIndex_inj G).1 e)
      (hdw.trans Finsupp.mapDomain_zero.symm))
  refine ⟨Finsupp.mapDomain (E.baseIndex G) η, fun l hl => ?_, ?_⟩
  · rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h)]
      exact hη i hl
    · exact Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h)
  · rw [E.linearDWith_mapDomain G N hN, hdη, ← hw']

end DerivedGeometry.CellExtension
