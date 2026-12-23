import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ShapeLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.LeadingFacets
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.LeadingLevels

/-!
# Sections on the boundary beside a leading block

A section on the boundary of the stage of a block with maps into it is, on the pairs of bases, a
section over the product with the union of the facets of the block; on each facet it is the
section of that facet.

## Main definitions

* `HigherCat.Bridge.leadingBoundaryBlocks`

## Main results

* `HigherCat.Bridge.leadingFamilyBlocks_restrictBase_facetMap`
* `HigherCat.Bridge.leadingSplit_shapeRestrict`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex NerveSection IsStablyCompositeLevel)
open Canon.MultiSimplex (joinLeadingOp)
open Canon.NerveSection (pairMap)
open Canon.SymmetricMonoidalQuasicategory (leadingShape)

namespace HigherCat.Bridge

/-- A pairing with a third factor is natural in the second. -/
theorem lift_pairing_whiskerLeft {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {K D D' P X X' : C} {u : K ⊗ X ⟶ D} {u' : K ⊗ X' ⟶ D'} (f : X' ⟶ X) (g : D' ⟶ D)
    (h : K ◁ f ≫ u = u' ≫ g) :
    (K ⊗ P) ◁ f ≫ lift (lift (fst _ _ ≫ fst K P) (snd _ _) ≫ u) (fst _ _ ≫ snd K P) =
      lift (lift (fst _ _ ≫ fst K P) (snd _ _) ≫ u') (fst _ _ ≫ snd K P) ≫ g ▷ P := by
  rw [CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, ← h]
  ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext <;> simp
  · simp

/-- Splitting beside a block commutes with restriction of the shape. -/
theorem leadingSplit_shapeRestrict (S : Canon.SymmetricMonoidalQuasicategory.{u}) {r k : ℕ}
    {j : Canon.SegalGamma} {K X X' : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
    {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ} (φ : X' ⟶ X)
    {U : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)}
    {U' : NerveSection (pairMap q (φ ≫ p) ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)}
    (hU : S.InvertsLeading U) (hU' : S.InvertsLeading U') (e : U' = U.pullback (K ◁ φ)) :
    S.leadingSplit U' hU' = (S.leadingSplit U hU).push
      ((Canon.SymmetricMonoidalQuasicategory.gridDiagramMap (S.shapeAlgebras p)
        (S.shapeAlgebras (φ ≫ p)) (S.shapeRestrict p φ) k).app j) :=
  S.leadingJoin_injective ((S.leadingJoin_leadingSplit _ hU').trans
    (e.trans (congrArg (fun R => NerveSection.pullback R (K ◁ φ))
      (S.leadingJoin_leadingSplit _ hU)).symm))

variable {r m : ℕ} {a : MultiSimplex r} {ι : Type} {c : ι → MultiSimplex r} {f : ∀ i, c i ⟶ a}

/-- The shape of the union of the facets of a block. -/
noncomputable abbrev leadingUnionShape (a : MultiSimplex r) (c : ι → MultiSimplex r)
    (f : ∀ i, c i ⟶ a) : (leadingUnion a c f : SSet.{0}) ⟶ nerve (MultiSimplex r)ᵒᵖ :=
  (leadingUnion a c f).ι ≫ leadingShape a

variable (v : MultiSimplex (m + 1)) {P : SSet.{0}}

variable (a c f) in
/-- The pairs of bases of the boundary with parameters. -/
noncomputable def leadingBoundaryParamMap (P : SSet.{0}) :
    ((levelBase m).obj v ⊗ P) ⊗ (leadingUnion a c f : SSet.{0}) ⟶
      ((joinStage m a c f).boundary v : SSet.{0}) ⊗ P :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ leadingBoundaryMap a c f v) (fst _ _ ≫ snd _ _)

theorem bijective_leadingBoundaryParamMap (P : SSet.{0}) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((leadingBoundaryParamMap a c f v P).app k) :=
  bijective_lift_pairing (bijective_leadingBoundaryMap a c f v k)

/-- The pairs of bases of a facet lie in those of the boundary. -/
theorem leadingUnionFacet_leadingBoundaryParamMap (P : SSet.{0}) (i : ι) :
    ((levelBase m).obj v ⊗ P) ◁ leadingUnionFacet a c f i ≫ leadingBoundaryParamMap a c f v P =
      leadingParamMap (c i) v P ≫ (joinStage m a c f).facetMap i v ▷ P := by
  refine lift_pairing_whiskerLeft _ _ ((cancel_mono ((joinStage m a c f).boundary v).ι).1 ?_)
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact (leadingBaseMap_facet v i z).symm

variable {v} (S : Canon.SymmetricMonoidalQuasicategory.{u}) {j : Canon.SegalGamma}

/-- A section on the boundary of the stage of a block, on the pairs of bases. -/
noncomputable abbrev leadingBoundaryBlocks
    (T : NerveSection (fst ((joinStage m a c f).boundary v : SSet.{0}) P ≫
      (joinStage m a c f).boundaryProjection v) ((S.gridDiagram (r + m)).obj j)) :
    NerveSection (pairMap (fst ((levelBase m).obj v) P ≫ baseProjection v)
      (leadingUnionShape a c f) ≫ nerveMap (joinLeadingOp m r))
        ((S.gridDiagram (r + m)).obj j) :=
  T.pullback (leadingBoundaryParamMap a c f v P)

variable {T : NerveSection (fst ((joinStage m a c f).boundary v : SSet.{0}) P ≫
  (joinStage m a c f).boundaryProjection v) ((S.gridDiagram (r + m)).obj j)}

/-- On a facet the pairs of bases of the boundary give those of the facet. -/
theorem leadingFamilyBlocks_restrictBase_facetMap (i : ι) :
    leadingFamilyBlocks (a := c i) (v := v) S (T.restrictBase ((joinStage m a c f).facetMap i v)) =
      (leadingBoundaryBlocks S T).pullback
        (((levelBase m).obj v ⊗ P) ◁ leadingUnionFacet a c f i) :=
  eq_of_heq (pullback_pullback_heq T (leadingUnionFacet_leadingBoundaryParamMap v P i))

/-- The pairs of bases of the boundary with parameters are natural in the other block. -/
theorem leadingBoundaryParamMap_natural (P : SSet.{0}) {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    ((levelBase m).map g ▷ P) ▷ _ ≫ leadingBoundaryParamMap a c f v P =
      leadingBoundaryParamMap a c f v' P ≫ (joinStage m a c f).boundaryMap g ▷ P :=
  lift_pairing_natural _ _ (leadingBoundaryMap_natural a c f v g)

/-- The pairs of bases of a boundary section moved along a map of parameters. -/
theorem leadingBoundaryBlocks_along {P' : SSet.{0}} (ψ : P' ⟶ P) :
    leadingBoundaryBlocks S (T.along ψ) =
      (leadingBoundaryBlocks S T).pullback (((levelBase m).obj v ◁ ψ) ▷ _) :=
  NerveSection.ext (funext fun _ => funext fun _ => rfl)

/-- The pairs of bases of a boundary section restricted along a map of the other block. -/
theorem leadingBoundaryBlocks_restrictBase {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    leadingBoundaryBlocks (v := v') S (T.restrictBase ((joinStage m a c f).boundaryMap g)) =
      (leadingBoundaryBlocks S T).pullback (((levelBase m).map g ▷ P) ▷ _) :=
  eq_of_heq (pullback_pullback_heq T (leadingBoundaryParamMap_natural P g))

/-- The restriction of a level of the stage to the boundary, on the pairs of bases. -/
theorem leadingBoundaryBlocks_restriction
    (T : NerveSection (fst ((levelBase (r + m)).obj ((leadingIndex a m).obj v)) P ≫
      baseProjection ((leadingIndex a m).obj v)) ((S.gridDiagram (r + m)).obj j)) :
    leadingBoundaryBlocks (a := a) (c := c) (f := f) (v := v) S
        (T.restrictBase ((joinStage m a c f).boundary v).ι) =
      (leadingFamilyBlocks S T).pullback
        (((levelBase m).obj v ⊗ P) ◁ (leadingUnion a c f).ι) :=
  eq_of_heq (pullback_pullback_heq T
    ((lift_pairing_whiskerLeft (P := P) (u := leadingBaseMap a v) (u' := leadingBoundaryMap a c f v)
      (leadingUnion a c f).ι ((joinStage m a c f).boundary v).ι rfl)))

end HigherCat.Bridge
