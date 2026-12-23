import Canon.Lemmas.DerivedGeometry.MappingPrestack.BaseChangeVertices
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft

/-!
# Locality of mapping objects along diagrams moved by coproducts

For a point `s` of a quasicategory `S` in which every object has a coproduct with `s`, these
coproducts form an endomorphism of `S`, the end of a section of the triples over the identity.
Base change of any diagram at `s` is composition with this endomorphism, so a mapping object into
`W` is local along a map of diagrams as soon as `W` is local along its composites with these
endomorphisms.

## Main results

* `InfinityCat.LeftLocalization.pointTriples.exists_section_self`: the section.
* `InfinityCat.LeftLocalization.restricts_mappingFibration_of_sections`: the locality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

open mappingFibration

variable {S : SSet.{u}} [SSet.Quasicategory S]

namespace pointTriples

/-- Coproducts with `s` form a section of the triples over the identity with initial values. -/
theorem exists_section_self (s : S _⦋0⦌)
    (h : ∀ a : S _⦋0⦌, ∃ u : (underObjects (sliceEnd s) a) _⦋0⦌, IsStronglyInitial u) :
    ∃ τ : S ⟶ pointTriples s (Over.mk (𝟙 S)), τ ≫ base s (Over.mk (𝟙 S)) = 𝟙 S ∧
      ∀ a, IsInitialOver (base s (Over.mk (𝟙 S))) (τ.app _ a) := by
  choose m hm hinit using exists_isInitialOver_base s (Over.mk (𝟙 S)) h
  obtain ⟨τ, hτ, hτm⟩ := IsInitialOver.exists_section m hm hinit
  exact ⟨τ, hτ, fun a ↦ (hτm a).symm ▸ hinit a⟩

/-- Base change of a diagram at `s` is composition with the end of such a section. -/
theorem restricts_of_section_self {W K K' : Over S} (s : S _⦋0⦌) (g : K ⟶ K') [Mono g.left]
    (hW : SSet.leftFibrations W.hom) (τ : S ⟶ pointTriples s (Over.mk (𝟙 S)))
    (hτ : τ ≫ base s (Over.mk (𝟙 S)) = 𝟙 S)
    (hinit : ∀ a, IsInitialOver (base s (Over.mk (𝟙 S))) (τ.app _ a))
    (h : Restricts (Over.homMk g.left rfl :
      Over.mk (g.left ≫ K'.hom ≫ τ ≫ hom s (Over.mk (𝟙 S))) ⟶
        Over.mk (K'.hom ≫ τ ≫ hom s (Over.mk (𝟙 S)))) W) :
    Restricts ((arrowsOutMap ((outgoingArrows S).map g)).app
      (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) W := by
  let e : K' ⟶ Over.mk (𝟙 S) := Over.homMk K'.hom (Category.comp_id _)
  have sq := isPullback_base s e
  let τ' : K'.left ⟶ pointTriples s K' := sq.lift (K'.hom ≫ τ) (𝟙 _) (by
    rw [Category.assoc, hτ, Category.comp_id, Category.id_comp]
    rfl)
  have hend : τ' ≫ hom s K' = K'.hom ≫ τ ≫ hom s (Over.mk (𝟙 S)) := by
    refine Eq.trans (congrArg (τ' ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ hom s (Over.mk (𝟙 S))) (sq.lift_fst _ _ _)).trans (Category.assoc _ _ _)))
    change _ = map s e ≫ pullback.snd _ _ ≫ _
    rw [pullback.lift_snd_assoc, Category.assoc, Over.w ((outgoingArrows S).map e)]
  refine restricts_of_section s g hW τ' (sq.lift_snd _ _ _) (fun a ↦ ?_) ?_
  · refine isInitialOver_of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, sq.lift_fst, NatTrans.comp_app_apply]
    exact hinit _
  · exact restricts_congr (W := W) _ (congrArg (g.left ≫ ·) hend.symm) hend.symm h

end pointTriples

/-- **Locality of mapping objects along moved diagrams.** When coproducts with the images of the
points of `N` exist, the maps into the mapping object of `N` and `W` restrict along `g` by a
trivial fibration as soon as, for all the endomorphisms they form, those into `W` do so along the
composite of `g` with the endomorphism. -/
theorem restricts_mappingFibration_of_sections {N W K K' : Over S}
    (hN : SSet.leftFibrations N.hom) (g : K ⟶ K') [Mono g.left] (hW : SSet.leftFibrations W.hom)
    (hsum : ∀ s a : S _⦋0⦌, ∃ u : (underObjects (sliceEnd s) a) _⦋0⦌, IsStronglyInitial u)
    (h : ∀ (s : S _⦋0⦌) (τ : S ⟶ pointTriples s (Over.mk (𝟙 S))),
      τ ≫ pointTriples.base s (Over.mk (𝟙 S)) = 𝟙 S →
      (∀ a, IsInitialOver (pointTriples.base s (Over.mk (𝟙 S))) (τ.app _ a)) →
      Restricts (Over.homMk g.left rfl :
        Over.mk (g.left ≫ K'.hom ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 S))) ⟶
          Over.mk (K'.hom ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 S)))) W) :
    Restricts g (mappingFibration N W) := by
  refine restricts_mappingFibration_of_points hN g hW fun z ↦ ?_
  obtain ⟨τ, hτ, hinit⟩ := pointTriples.exists_section_self _ (hsum (N.hom.app _ z))
  exact pointTriples.restricts_of_section_self _ g hW τ hτ hinit (h _ τ hτ hinit)

end InfinityCat.LeftLocalization
