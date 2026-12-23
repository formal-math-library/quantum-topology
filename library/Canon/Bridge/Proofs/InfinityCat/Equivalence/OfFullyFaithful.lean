import Canon.Bridge.Proofs.InfinityCat.Equivalence.HomEquivalence
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.SlimFatFibre
import Canon.Bridge.Proofs.InfinityCat.VertexFibre
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre

/-!
# Fully faithful functors and the fibres of slices

The fibres of the slices over vertices of a quasicategory are equivalent to the mapping spaces,
naturally in the quasicategory, so a functor is fully faithful iff it is a weak equivalence on these fibres.

## Main results

* `InfinityCat.isFullyFaithful_iff_isHomEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidalClosed

namespace InfinityCat

variable {C D : SSet.{u}}

theorem slimCocone_comp (F : C ⟶ D) (y : C _⦋0⦌) :
    altSliceOver.slimCocone y ≫ F =
      overVertex.mapTo F y ▷ Δ[1] ≫ altSliceOver.slimCocone (F.app _ y) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨w, e⟩ ↦ ?_
  exact (NatTrans.naturality_apply F _ _).trans
    (congrArg _ (NatTrans.naturality_apply F _ w.1))

/-- The fibre of the slice over `y` over the vertex `a` is equivalent to the mapping space from
`a` to `y` by the collapsing cylinder. -/
theorem exists_isWeakEquivalence_vertexFibre [Quasicategory C] {x : (Δ[0] : SSet.{u}) ⟶ C}
    {a : C _⦋0⦌} (hx : x = SSet.const a) (y : C _⦋0⦌) :
    ∃ φ : (vertexFibre (overVertex.forget y) x : SSet.{u}) ⟶ homSpace C a y,
      Canon.IsWeakEquivalence φ ∧
        (β_ _ _).hom ≫ homSpaceCylinder φ =
          (vertexFibre (overVertex.forget y) x).ι ▷ Δ[1] ≫ altSliceOver.slimCocone y := by
  subst hx
  have hR := isPullback_vertexFibre (overVertex.forget y) (SSet.const a)
  have hM := altSliceOver.isPullback_ofHomSpace (a := a) (y := y)
  have := kanComplex_homSpace_of_quasicategory a y
  let φ := hM.lift ((vertexFibre _ _).ι ≫ altSliceOver.ofSlim y) (toPt_o _)
    (by rw [Category.assoc, altSliceOver.ofSlim_forget, hR.w])
  have hφ : φ ≫ altSliceOver.ofHomSpace a y = (vertexFibre _ _).ι ≫ altSliceOver.ofSlim y :=
    hM.lift_fst _ _ _
  obtain ⟨g, ⟨h⟩, ⟨k⟩⟩ := altSliceOver.isHomotopyEquivalence_fibre_ofSlim hR hM φ hφ
  refine ⟨φ, Canon.IsWeakEquivalence.of_homotopy_inverse φ g h k, ?_⟩
  rw [← altSliceOver.comp_ofHomSpace_cocone, hφ, comp_whiskerRight_assoc,
    altSliceOver.ofSlim_cocone]

/-- A functor of quasicategories is fully faithful iff it is a weak equivalence on the fibres of
slices over vertices. -/
theorem isFullyFaithful_iff_isHomEquivalence [Quasicategory C] [Quasicategory D] {F : C ⟶ D} :
    IsFullyFaithful F ↔ SSet.IsHomEquivalence F := by
  refine isFullyFaithful_iff.trans ?_
  suffices key : ∀ (x : (Δ[0] : SSet.{u}) ⟶ C) (a : C _⦋0⦌), x = SSet.const a → ∀ y,
      (InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F a y) ↔
        Canon.IsWeakEquivalence (fibreMap F x y)) by
    refine ⟨fun h x y ↦ (key x (yonedaEquiv x) ((yonedaEquiv.symm_apply_apply x).symm.trans
      (altSliceOver.yonedaEquiv_symm_eq_const _)) y).1 (h _ y), fun h a y ↦ ?_⟩
    exact (key (SSet.const a) a rfl y).2 (h _ y)
  intro x a hx y
  obtain ⟨φ, hφ, eφ⟩ := exists_isWeakEquivalence_vertexFibre hx y
  obtain ⟨ψ, hψ, eψ⟩ := exists_isWeakEquivalence_vertexFibre (x := x ≫ F) (a := F.app _ a)
    (by rw [hx, const_comp]) (F.app _ y)
  have := kanComplex_homSpace_of_quasicategory a y
  have := kanComplex_homSpace_of_quasicategory (F.app _ a) (F.app _ y)
  let M : homSpace C a y ⟶ homSpace D (F.app _ a) (F.app _ y) := mapSpaceMap F a y
  have hMp : M ≫ homSpacePaths D _ _ = homSpacePaths C a y ≫ (ihom Δ[1]).map F :=
    pullback.lift_fst _ _ _
  have e : fibreMap F x y ≫ ψ = φ ≫ M := by
    refine homSpaceCylinder_injective ((cancel_epi (β_ _ Δ[1]).hom).1 ?_)
    rw [homSpaceCylinder_comp, ← BraidedCategory.braiding_naturality_left_assoc, eψ,
      ← comp_whiskerRight_assoc, fibreMap_ι, comp_whiskerRight_assoc, ← slimCocone_comp,
      ← Category.assoc ((vertexFibre _ _).ι ▷ Δ[1]), ← eφ, Category.assoc, homSpaceCylinder,
      homSpaceCylinder, Category.assoc φ, hMp, ← Category.assoc φ, uncurry_natural_right]
  rw [← Canon.IsWeakEquivalence.comp_iff_left hψ, e, Canon.IsWeakEquivalence.comp_iff_right hφ]
  exact ⟨fun ⟨g, ⟨h⟩, ⟨k⟩⟩ ↦ Canon.IsWeakEquivalence.of_homotopy_inverse M g h k,
    fun h ↦ Export.isHomotopyEquivalence_of_isWeakEquivalence (f := M) h⟩

end InfinityCat
