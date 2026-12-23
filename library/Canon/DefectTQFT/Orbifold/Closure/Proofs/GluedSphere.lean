/-
The values of the 3-sphere at a simple orbifold datum.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.ExcursionAbsorb
import Canon.DefectTQFT.Orbifold.Closure.Proofs.GaussTrace

/-!
# The values of the 3-sphere at an orbifold datum

The book of the Hopf link presents the 3-sphere with signature `0`.  So the value of a glued system
without free faces in the 3-sphere, at a simple datum of a modular category, is the number that a
theory of the category of bimodules with crossings gives to the 3-sphere.

## Main results

* `FurtherProofs.Orbifold.number_isGluedValue_sphere`: the values of the 3-sphere.
-/

open Set CategoryTheory MonoidalCategory TensorCat DGGPR
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT
open ReshetikhinTuraev (anomalyFactor surgeryFactor)
open FieldTheoryResults.Orbifold
open scoped Manifold

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- **The values of the 3-sphere**: a glued system without free faces has the number that a theory
of the category of bimodules with crossings gives to the 3-sphere. -/
theorem number_isGluedValue_sphere (hC : IsModular k θ) {r : k} (hr : r ^ 2 = premodularDim k θ)
    (hD : D.IsSimple) (Z : RTTheory k θ r)
    {T : TetraSystem (BordismB.sphere 2).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.sphere 2).carrier)} (hT : ∀ a, T.mate a ≠ none)
    {f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty}
    (hf : IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty)
      (V := BordismB.sphere 2) D Z 0 T f) :
    Z.unit.hom ≫ f ≫ Z.unit.inv = (D.sqrtDim r)⁻¹ • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  classical
  have := hC.1.1
  obtain ⟨-, hA, hne, hdim, -, ⟨Z'⟩⟩ := exists_structure (D := D) hC hr hD
  have : Finite (TensorCat.SimpleClass C) := hC.2.1
  have : Finite (TensorCat.SimpleClass D.CrossingObject) := hA.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  let _ := Fintype.ofFinite (TensorCat.SimpleClass D.CrossingObject)
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := isFusion_crossingObject D hD
  -- the book of the Hopf link
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface D.CrossingObject)
      DecoratedSurface.empty := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) 0
  have hX : ConnectedSpace X.toBordismB.carrier := connectedSpace_plain_sphere
  have hB : (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier = ∅ := by
    rw [X.toBordismB.boundary_eq, eq_empty_of_isEmpty {p : _ | _}, image_empty, image_empty,
      union_empty]
  obtain ⟨T', hT', -, hZ⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z'.isGraphTQFT X hX
  let _ := uniqueOfSubsingleton (1 : FundamentalGroup.Concat PUnit.{1} PUnit.unit)
  let ν : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1} := MulEquiv.ofUnique
  obtain ⟨P⟩ := nonempty_presentation_sphere ν isClosureSurgery_hopfWord
  have hσ : ReshetikhinTuraev.braidClosureValue.signature hopfWord = 0 :=
    ReshetikhinTuraev.signature_linkingMatrix_hopf
  obtain ⟨ec, hec, hval⟩ := exists_isGraphInvariant_closedSum hA hdim P T'
    (Eq.trans hT' (CobordismGraph.figure_withoutRibbons rfl rfl _))
  obtain ⟨Cs, h, hh, hbook⟩ := exists_isGluedValue_book (D := D) hC hr Z hB P
  obtain ⟨u, hu, hsum⟩ := exists_bookOp_eq hC hD hB le_rfl P (excursion_absorb D le_rfl hopfWord)
    hh ec hec
  obtain ⟨ec', hec', T₁, f₁, hT₁, hf₁, hnum⟩ := hbook u hu
  obtain rfl : ec' = ec := Equiv.ext fun j => (mk_base hec' j).symm.trans (mk_base hec j)
  rw [isGluedValue_closed_unique hC hr Z hT hT₁ hf hf₁, hnum]
  refine Eq.trans (congrArg (· • _) ?_) ((hZ _ hval).symm.trans (map_plain_sphere hA hdim Z'))
  have h0 (m : ℕ) : -0 - (m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
  refine (mul_left_comm _ _ _).trans ((congrArg (_ * ·) hsum).trans ?_)
  rw [hσ, show X.weight = 0 from rfl, anomalyFactor, zpow_zero, one_mul, ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [surgeryFactor, surgeryFactor, zpow_zero, zpow_zero, one_mul, one_mul, h0, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast, sqrtDim, div_pow, inv_div, div_eq_inv_mul]

end FurtherProofs.Orbifold

end
