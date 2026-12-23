/-
The relation between the closed values of cuts along a sphere, and spanning of every surface.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CutRelationOfModels
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Cut.Dual
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Cut.SelfCut
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Cut.SumCut
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Reduction

/-!
# Cuts along spheres and spanning

Families of coupons on a row that cut a circle of Kirby colour round it give the relation
between the closed values of the cuts along a sphere crossed by the row.  So every surface has
finitely many fillings that span beside every surface.

## Main results

* `SkeinStructure.GraphBasis.isCutRelation_closedValue`
* `SkeinStructure.GraphBasis.exists_isCutRelation`
* `SkeinStructure.GraphBasis.exists_spansBeside`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB RibbonGraphB DGGPR DGGPR.Spanning DGGPR.SphereSum
open Canon.SpinTQFT DGGPR.Universal
open Canon Canon.RibbonValue Canon.SlicedTangle
open RibbonSkein.OtherBridge (labelArrow)
open Lyubashenko.Contraction (lineObj)

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

section Modular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}
  (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
  (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C))

include hmod hS hD in
/-- **The relation of cuts along a sphere.** -/
theorem isCutRelation_closedValue {row : List (C × Bool)} (hrow : row ≠ []) {n : ℕ}
    {x : Fin n → (𝟙_ C ⟶ rowObj row)} {y : Fin n → (rowObj row ⟶ 𝟙_ C)}
    {x' : Fin n → (𝟙_ C ⟶ lineObj row)} {y' : Fin n → (lineObj row ⟶ 𝟙_ C)}
    (hx' : ∀ j, labelArrow (⟨[], row, x' j⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x j))
    (hy' : ∀ j, labelArrow (⟨row, [], y' j⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y j))
    (hcutting : ∑ a : Canon.SimpleClass C, qdim k a.rep •
        (SlicedTangle.encircling (Coupon := CouponColour C) true row a.rep).eval _root_.id
          (fun _ _ f => f) = sphericalDim k C • ∑ j, y' j ≫ x' j)
    (hdual : ∀ v, v = ∑ j, endScalar k (x' j ≫ v) • y' j) :
    IsCutRelation (closedValue k (TensorCat.otherTwist C) D)
      (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
      (fun q => cupFigure row hrow q.2) (fun j => (y j, x j)) fun _ => D :=
  isCutRelation_of_models (fun _ _ _ _ h => closedValue_congr h)
    (fun _ _ _ _ _ h => closedValue_mul (anomaly_ne_zero hmod hS hD) h)
    (fun X X' _ _ hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e₀ hTX hT hfig =>
      closedValue_eq_sum_of_selfFigureCuts hmod hS hD hrow hx' hy' hcutting X X' hwt hXc M N f hf
        g hg TX T φ₁ φ₂ e₀ hTX hT hfig)
    fun X X' _ _ hXc ι e φ φ' hcut hι hsepr =>
      closedValue_eq_sum_of_separatingCuts hmod hS hD hrow hx' hy' hdual X X' hXc ι e φ φ' hcut
        hι hsepr

end Modular

section Relation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hmod : TensorCat.IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k θ)

include hmod hS hD in
/-- **Every row has families of coupons for the relation of cuts along a sphere.** -/
theorem exists_isCutRelation (row : List (C × Bool)) (hrow : row ≠ []) :
    ∃ (n : ℕ) (x : Fin n → (𝟙_ C ⟶ rowObj row)) (y : Fin n → (rowObj row ⟶ 𝟙_ C)),
      IsCutRelation (closedValue k θ D)
        (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
        (fun q => cupFigure row hrow q.2) (fun j => (y j, x j)) fun _ => D := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have : Finite (Canon.SimpleClass C) := Canon.IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hmod' : TensorCat.IsModular k (TensorCat.otherTwist C) := htw.symm ▸ hmod
  have hD' : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C) := htw.symm ▸ hD
  rw [← htw]
  obtain ⟨n, x, y, x', y', hx', hy', hdual, hcutting⟩ := exists_cutFamily (k := k) row
  exact ⟨n, x, y, isCutRelation_closedValue hmod' hS hD' hrow hx' hy' hcutting hdual⟩

end Relation

section Spanning

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Every surface is spanned.**  Every surface has finitely many fillings that span beside
every surface. -/
theorem exists_spansBeside (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (S : GraphCob C) :
    ∃ (n : ℕ) (g : Fin n → (𝟙_ (GraphCob C) ⟶ S)), SpansBeside (classValue k θ D) g :=
  exists_spansBeside_of_cutRelation hmod hS hD (hasUniqueInvariant hmod)
    (exists_isCutRelation hmod hS hD) S

end Spanning

end SkeinStructure.GraphBasis

end
