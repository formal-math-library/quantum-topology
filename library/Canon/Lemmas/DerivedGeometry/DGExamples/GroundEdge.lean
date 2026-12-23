import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.InertMaps
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundOperations
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms

/-!
# The product of elements of the ground ring, at the levels of the forms

The extension of a map of tuples to a level of the forms is computed on the elements `m ⊗ 1`. For
the product of elements of the ground ring it sends `(1 ⊗ 1, …, 1 ⊗ 1)` to `1 ⊗ 1`, an element of
infinite order over the rational numbers.

## Main results

* `DerivedGeometry.levelExtension_baseChangeElements`
* `DerivedGeometry.DGExamples.eq_one_of_zsmul_groundProduct`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

/-- The extension of `F` to a level of the forms sends `x ⊗ 1` to `F x ⊗ 1`. -/
theorem levelExtension_baseChangeElements {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {X Y : SemifreeOperators R.1} (F : X ⟶ Y)
    (n : SimplexCategoryᵒᵖ) (j : Fin Y.index.card) (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((levelExtension F n).maps j).toFun
        (baseChangeElements X.obj ((constIncl R.1).app n).hom x) =
      (Y.obj j).toBaseChange ((constIncl R.1).app n).hom ((F.1.maps j).toFun x) :=
  (SemifreeTuple.constants_comp_maps (levelExtension F n) j x).symm.trans
    ((congrArg (fun G : X.toTuple.toModuleTuple ⟶ Y.toTuple.level n => (G.maps j).toFun x)
      (constants_levelExtension F n)).trans (comp_constants_maps F n j x))

namespace DGExamples

/-- The ground ring among the semifree algebras. -/
abbrev rationals : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩

/-- The value of the product of `p` elements at level zero, at `1 ⊗ 1` in each place, has infinite
order. -/
theorem eq_one_of_zsmul_groundProduct {p : ℕ} (α : FinPtd.of.{0} p ⟶ FinPtd.of 1) (c : ℤ)
    (h : c • ((levelExtension (R := rationals) (groundProduct (k := ℚ) α) (op ⦋0⦌)).maps
        (0 : Fin 1)).toFun (baseChangeElements _ _ fun _ => groundElement 1) =
      ((levelExtension (R := rationals) (groundProduct (k := ℚ) α) (op ⦋0⦌)).maps
        (0 : Fin 1)).toFun (baseChangeElements _ _ fun _ => groundElement 1)) : c = 1 := by
  let φ := ((constIncl (groundAlgebra ℚ)).app (op ⦋0⦌)).hom.toAlgHom
  have hp : ∏ _a ∈ Koszul.fibre α (0 : Fin 1), groundCoord (groundElement (1 : ℚ)) = 1 :=
    Finset.prod_eq_one fun _ _ => groundCoord_groundElement 1
  have e := (levelExtension_baseChangeElements (R := rationals) (groundProduct (k := ℚ) α) (op ⦋0⦌)
    (0 : Fin 1) fun _ => groundElement 1).trans
      (congrArg _ (congrArg (fun a : ℚ => (groundElement a).val) hp))
  have h1 : c • φ (Finsupp.single PUnit.unit (1 : ℚ) PUnit.unit) =
      φ (Finsupp.single PUnit.unit (1 : ℚ) PUnit.unit) :=
    DFunLike.congr_fun (F := PUnit.{1} →₀ ((tensorForms (groundAlgebra ℚ)).obj _).obj.carrier)
      ((congrArg (c • ·) e.symm).trans (h.trans e)) PUnit.unit
  rw [Finsupp.single_eq_same, ← map_zsmul] at h1
  have h2 : c • (1 : ℚ) = 1 := DGModule.constIncl_zero_bijective.1 h1
  exact_mod_cast (zsmul_one (R := ℚ) c).symm.trans h2

end DGExamples

end DerivedGeometry
