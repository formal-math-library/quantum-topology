import Canon.DerivedGeometry.DeRhamLine.Statements
import Canon.Lemmas.SatakeTheory.DeRhamLine.Proofs.LinearLine

/-!
# D-modules on the affine line and the Weyl algebra: proof

D-modules on the line are the localisation of the tuples of modules with connection and of the
complexes over the Weyl algebra.  Complexes of Weyl modules have functorial resolutions by modules
with connection, which respect the tensor products with complexes of vector spaces.

## Main results

* `SatakeTheory.dmod_line_equiv_weylModules_proved`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory

/-- De Rham prestacks and the Weyl algebra: pullback along the map to the de Rham prestack is
symmetric monoidal, D-modules on the point are the modules over the field, and D-modules on the
line are the derived infinity-category of modules over the Weyl algebra, linearly over the field
and compatibly with the forgetful functor and the structure sheaf.

Route: the page defines `Y_dR` and `D-mod(Y)` and refers to the literature for their theory; it has
no proof of these claims, and the argument is ours.
* Pullback to the de Rham prestack: `Prestack.exists_isToDeRham` and
  `Prestack.isSymMonFunctor_pullback`.
* The point: `Prestack.isEquivalence_pullback_evaluation_ground`.
* Crystals of connections, their extension to complexes over the Weyl algebra and to the derived
  infinity-category: `DerivedGeometry.deRham_line_equiv_weylModules_proved`, from
  `DeRhamLine.exists_lineLocalizations` and `DeRhamLine.exists_lineClauses`.
* The Weyl algebra goes to a compact generator with the same classes of maps out of it:
  `DeRhamLine.exists_universal_unit_crystal`, `DeRhamLine.compact_detecting_of_universal` and
  `DeRhamLine.bijective_map_free`, so `DeRhamLine.isEquivalence_of_singleSections` gives the
  equivalence.
* The derived infinity-category is the localisation of complexes, stable and presentable:
  `InfinityCat.derivedInfinityCategory_localization_and_tStructure_proved`.
* The forgetful functor: `SatakeTheory.DeRhamLine.isForgetfulFunctor_comp_lineForget`.
* Linearity over the field: `SatakeTheory.ActionTuple.resolution` resolves complexes of Weyl modules
  by modules with connection and keeps the tensor products with complexes of vector spaces,
  `SatakeTheory.ActionTuple.isSymMonFunctor_resolution`; this gives
  `SatakeTheory.DeRhamLine.isGroundLinear_of_connections`.
* The structure sheaf: `DeRhamLine.exists_isUnitObject_structureSheaf`, and for fibrant replacements
  `SatakeTheory.DeRhamLine.isUnitObject_of_quasiIso`. -/
theorem dmod_line_equiv_weylModules_proved (k : Type u) [Field k] [CharZero k] :
    let ground := algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
    let pt : Prestack k := Spec ((toAnimated k).app _ ground)
    let polynomials := algebraVertex (polynomialDGAlgebra k 1)
    let line : Prestack k := Spec ((toAnimated k).app _ polynomials)
    let W := WeylAlgebra k (Fin 1)
    (∀ Y : Prestack k, (∃ q, IsToDeRham (Y := Y) q) ∧ ∀ q, IsToDeRham (Y := Y) q →
      IsSymMonFunctor (qcohProj (deRham Y)) (qcohProj Y) (pullback q)) ∧
    (∀ q, IsToDeRham (Y := pt) q →
      IsEquivalence (pullback q ≫ evaluation pt (Spec.dgIdentityPoint ground))) ∧
    ∀ q, IsToDeRham (Y := line) q →
      ∃ E : derivedInfinityCategory (ModuleCat.{u} W) ⟶ DMod line,
        IsEquivalence E ∧ IsGroundLinear E ∧
        IsForgetfulFunctor
          (E ≫ underlyingPullback q ≫
            underlyingEvaluation line (Spec.dgIdentityPoint polynomials)) ∧
        ∀ (M : (IsFibrantComplex (ModuleCat.{u} W)).FullSubcategory)
          (f : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
            (AffineDModule.structureSheaf k (Fin 1)) ⟶ M.obj),
          QuasiIso f → ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
            ⟨_, qcohProj (deRham line), h⟩
            ((derivedOfFibrant _ ≫ E).app _ (ComposableArrows.mk₀ M)) := by
  obtain ⟨hY, hpt, -⟩ := deRham_line_equiv_weylModules_proved k
  exact ⟨hY, hpt, fun q hq => DeRhamLine.exists_linearEquivalence hq⟩

end SatakeTheory
