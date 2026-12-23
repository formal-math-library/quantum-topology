import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPointsFibration
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.ConeDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.SmoothDiagram

/-!
# Descent along cones of smooth affines on the tuples of an atlas

Let `j` be the diagram of initial tuples of a smooth atlas, in the smooth dg points.  A cone on
`j` whose base consists of coproducts of its apex with the values of `j` has as base the tuples
of the atlas pulled back to the apex.  So if sections descend to the dg points that lift to the
atlas in the slice under every smooth dg point, they descend along the base of the cone.

## Main results

* `DerivedGeometry.Prestack.descends_base_of_smoothCone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (family toBase)
open Limits (pushout)
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {Y : Prestack k} {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌} (hv : ∀ i, IsSmoothPoint Y (v i))
  (hlocal : ∀ z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
    IsSmoothPoint Y ((dgPoints.point Y).app _ z) →
    Descends (moduleFamilyProj k)
      (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})) ≫
        baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex _ (imageVertices
        (toBase (toBase (sliceUnion.proj v) (dgPoints.point Y))
          (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})))))).ι)

include hT hv hlocal

/-- **Descent along a cone of coproducts of smooth points with the tuples of an atlas.** -/
theorem descends_base_of_smoothCone
    {φ : nerve (LabelledIndex semiSimplices.{u + 1} ι) ⟶
      relativeContravariantNerve (semiAtlasTuples v)}
    (hφ : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hφv : ∀ i, ∃ x, IsStronglyInitial x ∧ φ.app (op ⦋0⦌) (nerveEquiv.symm i) =
      (relativeContravariantNerve.inclusion (semiAtlasTuples v) i).app _ x)
    (j : nerve (LabelledIndex semiSimplices.{u + 1} ι) ⟶ (smoothPoints Y : SSet.{u + 1}))
    (hj : j ≫ (smoothPoints Y).ι = φ ≫ relativeContravariantNerve.desc (semiAtlasImage v))
    (l : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (c : cylinderCone (nerve (LabelledIndex semiSimplices.{u + 1} ι)) ⟶
      (smoothPoints Y : SSet.{u + 1}))
    (γ₀ : ι₀ ≫ pushout.inr _ _ ≫ c = SSet.const l)
    (γ₁ : ι₁ ≫ pushout.inr _ _ ≫ c = cylinderCone.base _ ≫ c)
    (δ : nerve (LabelledIndex semiSimplices.{u + 1} ι) ⊗ Δ[1] ⟶
      (smoothPoints Y : SSet.{u + 1})) (δ₀ : ι₀ ≫ δ = j)
    (δ₁ : ι₁ ≫ δ = cylinderCone.base _ ≫ c)
    (hcop : ∀ (x : (nerve (LabelledIndex semiSimplices.{u + 1} ι)) _⦋0⦌)
      (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (p₁ : hoObj ((smoothPoints Y).ι.app _
        ((SSet.const l : nerve (LabelledIndex semiSimplices.{u + 1} ι) ⟶
          (smoothPoints Y : SSet.{u + 1})).app _ x)) ⟶ hoObj z)
      (p₂ : hoObj ((smoothPoints Y).ι.app _ (j.app _ x)) ⟶ hoObj z),
      ∃! t : hoObj ((smoothPoints Y).ι.app _ ((cylinderCone.base _ ≫ c).app _ x)) ⟶ hoObj z,
        edgeClass ((MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ x).map (smoothPoints Y).ι) ≫
            t = p₁ ∧
          edgeClass ((MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι) ≫ t = p₂) :
    Descends (moduleFamilyProj k)
      (c ≫ (smoothPoints Y).ι ≫ baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (cylinderCone.base (nerve (LabelledIndex semiSimplices.{u + 1} ι))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_dgPoints Y
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let C := nerve (LabelledIndex semiSimplices.{u + 1} ι)
  let z := (c ≫ (smoothPoints Y).ι).app _ (cylinderCone.apex C)
  have hz : IsSmoothPoint Y ((dgPoints.point Y).app _ z) :=
    isSmoothPoint_of_mem_smoothPoints (c.app _ (cylinderCone.apex C))
  rw [← Category.assoc c]
  refine descends_base_of_coproductCone (D := semiShift) (η := semiShiftSucc) (η₀ := semiShiftZero)
    (τ := semiShiftComparison) (f := toBase (sliceUnion.proj v) (dgPoints.point Y))
    (c := familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y)) (fun _ _ => rfl) hq _
    (leftFibrations_toBase (leftFibrations_atlasPoints v) _) rfl
    semiShiftSucc_comparison semiShiftZero_comparison
    (fun i => (exists_atlasTuple_dgPoints hT hv semiSimplices.{u + 1} i).1) hφ hφv
    (c ≫ (smoothPoints Y).ι) z rfl (hlocal z hz)
    (fun i => ?_) (δ ≫ (smoothPoints Y).ι) ?_ ?_ fun a w p₁ p₂ => ?_
  · obtain ⟨t, ht, -⟩ := exists_atlasTuple_slice hT hv semiSimplices.{u + 1} hz i
    exact ⟨t, ht⟩
  · rw [← Category.assoc, δ₀, hj]
  · rw [← Category.assoc, δ₁, Category.assoc]
  · refine existsUnique_of_edge_eq ((MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ a).map
      (smoothPoints Y).ι) ((MapEdge.component δ δ₀ δ₁ a).map (smoothPoints Y).ι) _ _ ?_ ?_
      (hcop a) w p₁ p₂
    · rw [MapEdge.component_edge]
      exact congrArg ((smoothPoints Y).ι.app _) (MapEdge.component_edge _ _ _ a)
    · rw [MapEdge.component_edge]
      exact congrArg ((smoothPoints Y).ι.app _) (MapEdge.component_edge _ _ _ a)

end DerivedGeometry.Prestack

end
