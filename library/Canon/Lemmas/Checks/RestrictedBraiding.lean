/-
The R-matrix makes the representations of type 1 of a quantum group of finite type a ribbon
category.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RibbonExistence

/-!
# The R-matrix of the restricted quantum group is quasitriangular and ribbon

Let `C` be a Cartan datum of finite type and `s` a unit of a field `k`, roots of unity included.

* `Checks.RestrictedBraiding.exists_isRibbon`: the finite-dimensional representations of type 1 of
  the restricted quantum group at `q = s ^ D` are closed under tensor products and duals, and they
  are a ribbon category in which the braiding is `QuantumGroup.RestrictedUq.braiding`, the R-matrix
  followed by the exchange of the factors, and the twist is `QuantumGroup.RestrictedUq.twist`, along
  every reduced word of the longest element.
-/

universe v u

namespace Checks.RestrictedBraiding

open QuantumGroup Tilting CategoryTheory MonoidalCategory FurtherTheory.TiltingRibbon
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

-- The scalars of a representation are those of the Hopf algebra structure.
attribute [local instance 2000] Bialgebra.toAlgebra

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ) [hF : Fact C.IsFiniteType]
  [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))]
  [hH : Fact (H =
    RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) Fact.out)]

/-- The finite-dimensional representations of type 1 of the restricted quantum group. -/
def typeOne :
    ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) :=
  fun M => RestrictedUq.IsTypeOne (IsRibbonStructure.action M)

instance : (typeOne C s).IsMonoidal where
  prop_unit := by
    obtain rfl := hH.out
    exact isTypeOne_trivialRep hF.out k _
  prop_tensor X Y hX hY := by
    obtain rfl := hH.out
    exact isTypeOne_tensorRep hF.out hX hY

/-- The dual of a representation of type 1 is of type 1. -/
theorem typeOne_rightDual (M) (hM : typeOne C s M) : typeOne C s Mᘁ := by
  obtain rfl := hH.out
  exact isTypeOne_dualRep hF.out hM

/-- **The R-matrix is quasitriangular and ribbon.**  The finite-dimensional representations of
type 1 of the restricted quantum group at `q = s ^ D` are a ribbon category: the braiding is the
R-matrix followed by the exchange of the factors, and the twist is that of the R-matrix and
`K_{2ρ}`, along every reduced word of the longest element. -/
theorem exists_isRibbon :
    ∃ (b : BraidedCategory (typeOne C s).FullSubcategory)
      (θ : 𝟭 (typeOne C s).FullSubcategory ≅ 𝟭 (typeOne C s).FullSubcategory),
      @TensorCat.IsRibbon _ _ _ b
        ((typeOne C s).rightRigidFullSubcategory (typeOne_rightDual C s)) θ ∧
      ∀ w, C.IsLongestWord w →
        (∀ X Y : (typeOne C s).FullSubcategory, (β_ X Y).hom.hom.1 =
          RestrictedUq.braiding C s (IsRibbonStructure.action X.obj)
            (IsRibbonStructure.action Y.obj) w) ∧
        ∀ X : (typeOne C s).FullSubcategory, (θ.hom.app X).hom.1 =
          RestrictedUq.twist C s (IsRibbonStructure.action X.obj) w := by
  obtain ⟨w₀, hw₀⟩ := hF.out.exists_isLongestWord
  let _ := Hopf.FDRep.pivotalCategory
    (FurtherTheory.isPivotalElem_K_twoRho_of_eq (C := C) Fact.out hH.out)
  let _ := (typeOne C s).rightRigidFullSubcategory (typeOne_rightDual C s)
  let _ := (typeOne C s).pivotalFullSubcategory (typeOne_rightDual C s)
  have hL : ∀ x y, C.index ∣ C.index * C.scaledWeightForm x y := fun _ _ => dvd_mul_right _ _
  let b := braidedCategoryOfIsLongestWord hL (typeOne C s) (fun _ h => h) hw₀
  let θ := TensorCat.pivotalTwist (typeOne C s).FullSubcategory pivotalIso pivotalIso_naturality
  have hb : ∀ w, C.IsLongestWord w → ∀ X Y : (typeOne C s).FullSubcategory, (β_ X Y).hom.hom.1 =
      RestrictedUq.braiding C s (IsRibbonStructure.action X.obj) (IsRibbonStructure.action Y.obj)
        w := fun w hw X Y =>
    (rootBraiding_eq_of_isLongestWord hF.out hL X.property Y.property hw₀ hw).trans
      (IsRibbonStructure.crossingMap_index hF.out hw)
  have hθ : ∀ w, C.IsLongestWord w → ∀ X : (typeOne C s).FullSubcategory, (θ.hom.app X).hom.1 =
      RestrictedUq.twist C s (IsRibbonStructure.action X.obj) w := fun w hw X => by
    have h := hb w hw X X
    rw [TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace]
    obtain rfl := hH.out
    let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) hF.out
    exact Hopf.FDRep.rightPartialTrace_val (FurtherTheory.isPivotalElem_K_twoRho_of_eq (C := C)
      Fact.out hH.out) X.obj (β_ X X).hom.hom
      (RestrictedUq.rMatrix C s (IsRibbonStructure.action X.obj) (IsRibbonStructure.action X.obj) w)
      h
  refine ⟨b, θ, ⟨TensorCat.isTwist_pivotalTwist _, fun X => ?_⟩, fun w hw => ⟨hb w hw, hθ w hw⟩⟩
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  rw [hθ w₀ hw₀ Xᘁ]
  refine (Hopf.FDRep.rightAdjointMate_val _).trans ?_
  rw [hθ w₀ hw₀ X]
  obtain rfl := hH.out
  exact (twist_dualRep C hF.out s X.property hw₀).symm

end Checks.RestrictedBraiding
