/-
The isomorphism between a fusion of two vacuum sectors and a vacuum sector.
-/
import Canon.FieldTheoryResults.ConformalNets.ConeMap
import Canon.FieldTheoryResults.ConformalNets.Functors
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation

/-!
# The fusion of two vacuum sectors

The horizontal fusion of the vacuum sectors of two defects is the vacuum sector of the fused
defect, by the `1 ⊠ 1` isomorphism. It is a natural isomorphism of functors on the composable pairs
of defects. Vacuum sectors are standard spaces, with a positive cone each, and exactly one unitary
isomorphism is positive.

## Main definitions

* `FieldTheoryResults.ConformalNets.VacuumFusion`: the `1 ⊠ 1` isomorphism.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The morphism `f` from the fusion of the vacuum sectors of `D` and `E` to the vacuum sector of
the fused defect is a unitary over the identity of this defect, and it is positive: `ξ ⊠ η` goes
into the cone if `η` is in the cone of the second vacuum sector and `ξ` is completely positive to
the first one. Here `ξ` is defined on the standard space over which the sectors are fused, which the
quarter turn `R` of the vacuum circle of the middle net carries to a space with a cone.

Such an `f` is the isomorphism of Conformal nets III, Theorem 6.2: the fusion of the standard spaces
`L²(D)` and `L²(E)` is a standard space of the fused defect, and the isomorphism is the canonical
unitary from it to `L²(D ⊛ E)`, as `isPositiveUnitary_iff` shows. The source does not speak of
positivity, which is how the isomorphism is recognised. At an identity defect it is the unit
isomorphism of Connes fusion. The composite of maps by which the source constructs its isomorphism
is not formalised (see `VacuumFusion`). -/
def IsPositiveUnitary (O : Operations) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)
    (f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩) : Prop :=
  (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) ∧
    (∃ W : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum (O.comp D E)).sector.space, ∀ v, f.toCLM v = W v) ∧
    ∀ (R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space)
      (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
      (η : (O.vacuum E).sector.space),
      IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R →
        IsConeMap (O.standard (Defect.identity B)) (O.standard D)
          (((O.vacuumIso D).symm : (O.vacuum D).sector.space →L[ℂ] (O.standard D).space) ∘L ξ.1 ∘L
            (R.symm : (O.standard (Defect.identity B)).space →L[ℂ] (O.middle B).space)) →
        (O.vacuumIso E).symm η ∈ (O.standard E).cone →
          (O.vacuumIso (O.comp D E)).symm (f.toCLM ((O.horizontalFusion (O.vacuum D)
            (O.vacuum E)).iso ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η))) ∈
            (O.standard (O.comp D E)).cone

/-- The `1 ⊠ 1` isomorphism for the choices `O`: the natural isomorphism between two functors on the
composable pairs of defects, from `(D, E) ↦ H₀(D) ⊠_B H₀(E)`, the vertical identity on the first
defect followed by the right whisker with the second, to `(D, E) ↦ H₀(D ⊛_B E)`, horizontal
composition followed by the vertical identity, whose components are the only positive unitaries.

The components are the isomorphisms of Conformal nets III, Theorem 6.2. Both sides of such an
isomorphism are standard forms of one algebra, that of `D ⊛_B E` on the upper half circle: the
fusion of `L²(D)` and `L²(E)`, and `L²(D ⊛_B E)`. The isomorphism is a map of `L²`-spaces, which
respects the cones, so it is the canonical unitary between them.
`VacuumFusion.isStandardIsomorphism_iff` shows that the component is this unitary, and
`VacuumFusion.carriesSquareRoots_iff` that it carries a product `ξ ⊠ η` of positive vectors to the
square root of the functional of `ξ ⊠ η`. Conformal nets III gets the inverse from an inclusion of
algebras, as an isometry that keeps cones; by `VacuumFusion.isPositiveIsometry_iff` every such
isometry is the inverse of the component.

That isometry is a composite of several maps in the source. The composite is not formalised here, so
that it is the inverse of the component is not proved. The 3-category exists in either case:
`VacuumIsomorphism.exists_dicategory` gives it, with the same structure functors, for any natural
unitary isomorphisms of these sectors, which become its vertical identity expansions. Its other
cells are then made with horizontal fusions whose identifications are changed by central unitaries.

See more: bdh-conformal-nets-iv p.18
Convention: the isomorphism of Conformal nets III, Theorem 6.2, that is, the canonical unitary between two standard forms of the fused algebra (`VacuumFusion.isStandardIsomorphism_iff`), for the vacuum sectors and fusions chosen in `O`; it is recognised by its positivity, other isomorphisms of these two sectors differing from it by a central element; the source's composite of maps is not formalised, and the 3-category exists with any natural unitary isomorphisms in place of these (`VacuumIsomorphism.exists_dicategory`). -/
structure VacuumFusion (O : Operations) where
  /-- The component at a composable pair of defects. -/
  hom {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩
  /-- The components form a natural isomorphism of the two functors. -/
  natural : ∃ (V : DefectObj ⥤ SectorObj) (K : DefectPairs ⥤ DefectObj)
      (W : RightWhiskerPairs ⥤ SectorObj) (P : DefectPairs ⥤ RightWhiskerPairs)
      (c : P ⋙ W ≅ K ⋙ V),
    (IsVacuumFunctor O V ∧ IsDefectFusionFunctor O.fusion K ∧ IsRightWhiskerFunctor O W) ∧
      (P ⋙ StrictPullback.π₁ _ _ = StrictPullback.π₁ _ _ ⋙ V ∧
        P ⋙ StrictPullback.π₂ _ _ = StrictPullback.π₂ _ _) ∧
      ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
        HEq (c.hom.app ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩) (hom D E)
  /-- A component is the only positive unitary. -/
  isPositiveUnitary_iff {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) (f) :
    IsPositiveUnitary O D E f ↔ f = hom D E

/-- The components of the `1 ⊠ 1` isomorphism are positive unitaries. -/
theorem VacuumFusion.isPositiveUnitary {O : Operations} (Ω : VacuumFusion O) {A B C : FiniteNet}
    (D : Defect A B) (E : Defect B C) : IsPositiveUnitary O D E (Ω.hom D E) :=
  (Ω.isPositiveUnitary_iff D E _).2 rfl

end FieldTheoryResults.ConformalNets
