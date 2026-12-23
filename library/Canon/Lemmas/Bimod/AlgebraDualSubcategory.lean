import Canon.Lemmas.CategoryTheory.FullSubcategoryCoequalizers
import Canon.Lemmas.GaloisPresentation.BimodGrading
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# Bimodules with underlying object in a fusion subcategory

Let `𝔅` be a connected special Frobenius algebra of a fusion category `𝔇` and `Q` a fusion
subcategory of `𝔇` that contains `𝔅`.  Then `𝔅` is an algebra of `Q`, again connected and special
Frobenius, and the `𝔅`-`𝔅`-bimodules of `𝔇` whose underlying object lies in `Q` are the
`𝔅`-`𝔅`-bimodules of `Q`: the inclusion of `Q` preserves coequalizers, because the epimorphisms
of a fusion category split, so the two tensor products over `𝔅` agree.

* `TensorCat.isAlgebraDual_fullSubcategory_of_mon`: the statement for an algebra given in `Q`.
* `TensorCat.isAlgebraDual_fullSubcategory`: the statement for an algebra given in `𝔇`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {𝔇 : Type (max u v)} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇] [MonoidalCategory 𝔇]
  [IsFusion k 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The bimodules over a connected special Frobenius algebra `B₁` of a fusion subcategory `Q`
of a fusion category, read in the ambient category: those whose underlying object lies in `Q`
are the bimodules over `B₁` in `Q`. -/
theorem isAlgebraDual_fullSubcategory_of_mon (Q : ObjectProperty 𝔇) [IsThickMonoidal Q]
    (B₁ : Mon Q.FullSubcategory) (hfrob : IsSpecialFrobenius B₁.X)
    (hconn : Module.finrank k (𝟙_ Q.FullSubcategory ⟶ B₁.X) = 1)
    (P : ObjectProperty (BimodCatB (Mon.ofFullSubcategory Q B₁))) [hPm : P.IsMonoidal]
    (hP : ∀ N : BimodCatB (Mon.ofFullSubcategory Q B₁), P N ↔ Q N.X) :
    IsAlgebraDual k P.FullSubcategory Q.FullSubcategory := by
  have hfusQ : IsFusion k Q.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k Q
  have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := Q.FullSubcategory)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := Q.FullSubcategory)
  have hco := IsMultitensor.hasCoequalizers k Q.FullSubcategory
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := Q.FullSubcategory)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := Q.FullSubcategory)
  -- the inclusion of `Q` preserves coequalizers: the epimorphisms of a fusion category split
  have hpres : PreservesColimitsOfShape WalkingParallelPair Q.ι :=
    ObjectProperty.preservesColimitsOfShape_walkingParallelPair_ι Q (fun {X Y} f _ hX => by
      obtain ⟨s, hs⟩ := SemisimpleAbelian.exists_section_of_epi
        (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f
      exact Q.prop_of_retract ⟨s, f, hs⟩ hX)
  have hfus₁ : IsFusion k (BimodCatB B₁) :=
    BimodCatB.isFusion k B₁ hfrob (BimodCatB.bijective_algebraMap_end_unit k B₁ hconn)
  refine ⟨hadd, hlin, hco, hL, hR, B₁, hfrob, hconn, hfus₁, ?_⟩
  -- the bimodules of `Q`, read in `𝔇`, are the bimodules with underlying object in `Q`
  exact (SubcategoryLift.isTensorEquivalent P (BimodCatB.ofFullSubcategoryFunctor Q B₁)
    (fun M => (hP _).2 M.X.property)
    (fun N hN => ⟨Bimod.toFullSubcategory Q N ((hP N).1 hN), ⟨Iso.refl _⟩⟩)).symm

/-- The bimodules over a connected special Frobenius algebra `𝔅` whose underlying object lies
in a fusion subcategory `Q` that contains `𝔅` are the bimodules over `𝔅` in `Q`. -/
theorem isAlgebraDual_fullSubcategory (𝔅 : Mon 𝔇) (hfrob : IsSpecialFrobenius 𝔅.X)
    (hconn : Module.finrank k (𝟙_ 𝔇 ⟶ 𝔅.X) = 1) (Q : ObjectProperty 𝔇) [IsThickMonoidal Q]
    (hQ : Q 𝔅.X) (P : ObjectProperty (BimodCatB 𝔅)) [P.IsMonoidal]
    (hP : ∀ N : BimodCatB 𝔅, P N ↔ Q N.X) :
    IsAlgebraDual k P.FullSubcategory Q.FullSubcategory :=
  isAlgebraDual_fullSubcategory_of_mon k Q (Mon.toFullSubcategory Q 𝔅 hQ)
    (isSpecialFrobenius_toFullSubcategory Q hQ hfrob)
    (hconn ▸ (InducedCategory.homLinearEquiv (R := k)).finrank_eq) P (hPm := ‹P.IsMonoidal›) hP

end TensorCat
