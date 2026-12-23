import Canon.Lemmas.Algebra.Homology.HomologyMultiples
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeCochain

/-!
# The homology of a dg module over an algebra in degree zero

It is the homology of the cochain complex of the graded pieces.

## Main results

* `DerivedGeometry.DGModule.existsUnique_homology_equiv`;
* `DerivedGeometry.DGModule.homologyVanishes_neg_iff_exactAt`.
-/

noncomputable section

universe u

open CategoryTheory HomologicalComplex

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj)

theorem cochainVal_iCycles_mem {n : ℤ} (z : (degreeCochain M).cycles n) :
    cochainVal M ((degreeCochain M).iCycles n z) ∈ M.cycles (-n) :=
  ⟨cochainVal_mem M _, (cochainVal_d M n _ rfl _).symm.trans (congrArg (cochainVal M)
    (ConcreteCategory.congr_hom ((degreeCochain M).iCycles_d n (n + 1)) z))⟩

/-- The cycles of the cochain complex are those of the module. -/
def cochainCycles (n : ℤ) : (degreeCochain M).cycles n ≃+ M.cycles (-n) :=
  AddEquiv.ofBijective
    ({ toFun := fun z => ⟨_, cochainVal_iCycles_mem M z⟩
       map_zero' := Subtype.ext (congrArg (cochainVal M) (map_zero _))
       map_add' := fun x y => Subtype.ext (congrArg (cochainVal M) (map_add _ x y)) } :
      (degreeCochain M).cycles n →+ M.cycles (-n))
    ⟨fun x y h => iCycles_injective n (cochainVal_injective M n
        (congrArg (fun t : M.cycles (-n) => (t : M.carrier)) h :)),
      fun x => by
        obtain ⟨z, hz⟩ := exists_iCycles_apply (K := degreeCochain M) n
          (cochainMk M n x x.2.1) (cochainVal_injective M _
            ((cochainVal_d M n _ (by simp) _).trans x.2.2))
        exact ⟨z, Subtype.ext (congrArg (cochainVal M) hz)⟩⟩

/-- A class in the homology of the complex is zero exactly when its cycle is a boundary. -/
theorem homologyπ_eq_zero_iff_mem_boundaries {n : ℤ} (z : (degreeCochain M).cycles n) :
    (degreeCochain M).homologyπ n z = 0 ↔
      (cochainCycles M n z : M.carrier) ∈ M.boundaries (-n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  have e : (ComplexShape.up ℤ).prev (m + 1) = m := by simp
  have hm : -(m + 1) + 1 = -m := by ring
  rw [homologyπ_apply_eq_zero_iff, e, boundaries, hm]
  refine ⟨fun ⟨w, hw⟩ => ⟨cochainVal M w, cochainVal_mem M w, ?_⟩, fun ⟨y, hy, h⟩ =>
    ⟨cochainMk M m y hy, cochainVal_injective M _ ((cochainVal_d M m _ rfl _).trans h)⟩⟩
  exact (cochainVal_d M m _ rfl w).symm.trans (congrArg (cochainVal M) hw)

/-- **The homology of a dg module** over an algebra in degree zero is the homology of the cochain
complex of its pieces, a cycle going to its class. -/
theorem existsUnique_homology_equiv (n : ℤ) :
    ∃! e : M.homology (-n) ≃+ (degreeCochain M).homology n,
      ∀ z, e (cochainCycles M n z : M.cycles (-n)) = (degreeCochain M).homologyπ n z := by
  let φ : M.cycles (-n) →+ (degreeCochain M).homology n :=
    ((degreeCochain M).homologyπ n).hom.toAddMonoidHom.comp (cochainCycles M n).symm
  have hφ : ∀ z, φ (cochainCycles M n z) = (degreeCochain M).homologyπ n z := fun z =>
    congrArg ((degreeCochain M).homologyπ n) ((cochainCycles M n).symm_apply_apply z)
  have hs : Function.Surjective φ := fun h => by
    obtain ⟨z, rfl⟩ := exists_homologyπ_apply n h
    exact ⟨_, hφ z⟩
  have hk : (M.boundaries (-n)).addSubgroupOf (M.cycles (-n)) = φ.ker := by
    ext x
    obtain ⟨z, rfl⟩ := (cochainCycles M n).surjective x
    rw [AddMonoidHom.mem_ker, hφ, homologyπ_eq_zero_iff_mem_boundaries]
    rfl
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs), hφ, fun e he => ?_⟩
  refine AddEquiv.ext fun x => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨z, rfl⟩ := (cochainCycles M n).surjective x
  exact (he z).trans (hφ z).symm

/-- The homology vanishes in a degree exactly when the complex of the pieces is exact there. -/
theorem homologyVanishes_neg_iff_exactAt (n : ℤ) :
    M.HomologyVanishes (-n) ↔ (degreeCochain M).ExactAt n := by
  obtain ⟨e, -, -⟩ := existsUnique_homology_equiv M n
  rw [exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton,
    ← e.toEquiv.subsingleton_congr, QuotientAddGroup.subsingleton_iff,
    AddSubgroup.addSubgroupOf_eq_top]
  rfl

end DerivedGeometry.DGModule
