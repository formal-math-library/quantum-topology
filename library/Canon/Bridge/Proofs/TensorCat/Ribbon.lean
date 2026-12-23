import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.TensorCat.Conformed
import Canon.Other.Proofs.QuantumInvariant.Broda

/-!
# The numerical invariants of a ribbon fusion category in the two parts of the library

For a ribbon structure `θ` on a fusion category, with the ribbon category
`TensorCat.toOtherRibbonCategory θ`, the classes of simple objects, the dimensions, the twist
scalars, the S-matrix, the Gauss sums, the dimension of the category and the value of the Hopf
link of the two parts of the library agree.  An endomorphism is read as a scalar wherever the other part of the library
asks that the endomorphisms of the object be scalars.

## Main results

* `TensorCat.qdim_eq_ribbonScalarDim`, `TensorCat.otherTwistScalar_eq`,
  `TensorCat.otherHopfLinkScalar_eq`: the invariants of objects.
* `TensorCat.otherGaussSum_eq`, `TensorCat.otherGaussSumInv_eq`,
  `TensorCat.otherSphericalDim_eq`, `TensorCat.otherKirbyHopfValue_eq`: the sums over classes.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The trace of an endomorphism for the pivotal structure of the ribbon category of `θ` is the
trace with respect to `θ`. -/
theorem catTrace_toOtherRibbonCategory {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {X : C} (f : X ⟶ X) :
    letI := toOtherRibbonCategory θ h
    Canon.catTrace f = ribbonTrace θ f :=
  rfl

end Trace

section Classes

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]

/-- The classes of simple objects of the two parts of the library correspond. -/
def otherSimpleClassEquiv : Canon.SimpleClass C ≃ SimpleClass C :=
  Equiv.refl _

/-- Corresponding classes have the same chosen representative. -/
theorem out_otherSimpleClassEquiv (s : Canon.SimpleClass C) :
    (otherSimpleClassEquiv s).out = s.rep :=
  rfl

end Classes

section Ribbon

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)

/-- The twist scalar of an object with scalar endomorphisms is the same in the two parts of the library. -/
theorem otherTwistScalar_eq (X : C) [Canon.HasScalarEnd_o k X] :
    letI := toOtherRibbonCategory θ h
    Canon.twistScalar k X = twistScalar k θ X :=
  otherEndScalar_eq k _

variable [Canon.HasScalarEnd_o k (𝟙_ C)]

/-- The dimension of an object is the same scalar in the two parts of the library. -/
theorem qdim_eq_ribbonScalarDim (X : C) :
    letI := toOtherRibbonCategory θ h
    Canon.qdim k X = ribbonScalarDim k θ X := by
  let _ := toOtherRibbonCategory θ h
  rw [Canon.qdim, catDim_toOtherRibbonCategory θ h X, otherEndScalar_eq k]
  rfl

/-- The trace of the double braiding of two objects is the same scalar in the two parts of the library. -/
theorem otherHopfLinkScalar_eq (X Y : C) :
    letI := toOtherRibbonCategory θ h
    Canon.hopfLinkScalar k X Y = endScalar k (sPairing θ X Y) := by
  let _ := toOtherRibbonCategory θ h
  rw [Canon.hopfLinkScalar, catTrace_toOtherRibbonCategory h, otherEndScalar_eq k]
  rfl

variable (hP : IsPremodular k θ) [Finite (Canon.SimpleClass C)]

include hP

/-- The Gauss sum `τ⁺` is the same in the two parts of the library. -/
theorem otherGaussSum_eq [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] :
    letI := toOtherRibbonCategory θ h
    Canon.gaussSum k C = gaussSum k θ 1 := by
  let _ := toOtherRibbonCategory θ h
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  rw [hP.gaussSum_eq, gaussSumAux, ← finsum_comp_equiv otherSimpleClassEquiv,
    finsum_eq_sum_of_fintype, Canon.gaussSum]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => ?_
  rw [otherTwistScalar_eq k h, qdim_eq_ribbonScalarDim k h, Units.val_one, zpow_one,
    out_otherSimpleClassEquiv]

/-- The Gauss sum `τ⁻` is the same in the two parts of the library. -/
theorem otherGaussSumInv_eq [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] :
    letI := toOtherRibbonCategory θ h
    Canon.gaussSumInv k C = gaussSum k θ (-1) := by
  let _ := toOtherRibbonCategory θ h
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  rw [hP.gaussSum_eq, gaussSumAux, ← finsum_comp_equiv otherSimpleClassEquiv,
    finsum_eq_sum_of_fintype, Canon.gaussSumInv]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => ?_
  rw [otherTwistScalar_eq k h, qdim_eq_ribbonScalarDim k h, Units.val_neg, Units.val_one,
    zpow_neg_one, out_otherSimpleClassEquiv]

/-- The dimension of the category is the same in the two parts of the library. -/
theorem otherSphericalDim_eq :
    letI := toOtherRibbonCategory θ h
    Canon.sphericalDim k C = premodularDim k θ := by
  let _ := toOtherRibbonCategory θ h
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  rw [hP.premodularDim_eq, premodularDimAux, ← finsum_comp_equiv otherSimpleClassEquiv,
    finsum_eq_sum_of_fintype, Canon.sphericalDim]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => ?_
  rw [qdim_eq_ribbonScalarDim k h, out_otherSimpleClassEquiv]

end Ribbon

section Hopf

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.IsFusionCategory k C]
  [Finite (Canon.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- The value of the Hopf link labelled by the weighted sum of the simple objects is the same in
the two parts of the library. -/
theorem otherKirbyHopfValue_eq (h : IsRibbon θ) (hP : IsPremodular k θ) :
    letI := toOtherRibbonCategory θ h
    Canon.kirbyHopfValue k C = hopfValue k θ := by
  let _ := toOtherRibbonCategory θ h
  have : Fintype (SimpleClass C) := Fintype.ofEquiv _ otherSimpleClassEquiv
  rw [hopfValue, if_pos hP, hopfValueAux, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    ← otherSimpleClassEquiv.sum_comp, Canon.kirbyHopfValue]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← otherSimpleClassEquiv.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [qdim_eq_ribbonScalarDim k h, qdim_eq_ribbonScalarDim k h, out_otherSimpleClassEquiv,
    out_otherSimpleClassEquiv]
  exact congrArg _ (otherHopfLinkScalar_eq k h s.rep t.rep)

end Hopf

end TensorCat
