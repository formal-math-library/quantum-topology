import Canon.Bridge.Proofs.InfinityCat.Filtered.LexOfFiltered
import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesTotals
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.MemIndCategory
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SliceFiltered
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaEvaluation
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Filtered.IndElements

/-!
# Ind-objects are the presheaves with cofiltered elements

Let `C` be a small infinity-category.  A Yoneda embedding of `C` has representable values, is dense
and has the elements of a presheaf as its slices, by the Yoneda lemma; so a presheaf with
cofiltered elements is a filtered colimit of representable ones.  Conversely the elements of an
Ind-object are cofiltered, colimits of spaces being computed on points.  When `C` has finite
colimits these are the left exact presheaves.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.3 and Corollary 5.3.5.4.

## Main results

* `SSet.presheaves.isCardinalFiltered_elements_op_of_mem`: elements of Ind-objects.
* `InfinityFoundations.isCardinalFiltered_comma_of_mem_indCategory`: the slices of a Yoneda
  embedding over Ind-objects are filtered.
* `InfinityFoundations.mem_indCategory_iff`: Ind-objects by their elements.
* `InfinityFoundations.indCategory_eq_fullSubcomplex_isLeftExact`: Ind-objects and exactness.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Cardinal Limits
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclBase proj)
open InfinityCat
open InfinityCat.KanExtensions (IsExtendedAt comma HasColimitsAlong)

namespace SSet

/-- The opposite of the elements of an Ind-object is filtered. -/
theorem presheaves.isCardinalFiltered_elements_op_of_mem {C : SSet.{w + 1}} [SSet.Quasicategory C]
    {hκ : (Cardinal.aleph0.{w}).IsRegular} {X : (presheaves.{w} C) _⦋0⦌}
    (hX : X ∈ (indCategory C Cardinal.aleph0 hκ).obj (op ⦋0⦌)) :
    IsCardinalFiltered.{w} Cardinal.aleph0 (presheaves.elements X).op :=
  presheaves.isCardinalFiltered_elements_op_of_mem_indCategory
    (fun _ hK ↦ InfinityCat.hasColimitsOfShape_kanComplexNerve hK)
    (fun _ hK hf h a hh ↦
      InfinityCat.isWeakEquivalence_pullback_fst_comma_of_isColimitCocone hK hf h a hh) hX

end SSet

namespace InfinityFoundations

variable {C : SSet.{w + 1}} [SSet.Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- The slice of a Yoneda embedding over a presheaf with cofiltered elements is filtered. -/
theorem isCardinalFiltered_comma_of_elements {j : C ⟶ SSet.presheaves.{w} C}
    (hj : IsYonedaEmbedding j) {X : (SSet.presheaves.{w} C) _⦋0⦌}
    (hX : SSet.IsCardinalFiltered.{w} ℵ₀ (SSet.presheaves.elements X).op) :
    SSet.IsCardinalFiltered.{w} ℵ₀ (comma j X) := by
  obtain ⟨-, χ, hχ⟩ := id hj
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation hj hχ
  exact isCardinalFiltered_comma_of_isEquivalenceOver j hφ hX

/-- The slice of a Yoneda embedding over an Ind-object is filtered. -/
theorem isCardinalFiltered_comma_of_mem_indCategory {j : C ⟶ SSet.presheaves.{w} C}
    (hj : IsYonedaEmbedding j) {hκ : (ℵ₀ : Cardinal.{w}).IsRegular}
    {X : (SSet.presheaves.{w} C) _⦋0⦌} (hX : X ∈ (SSet.indCategory C ℵ₀ hκ).obj (op ⦋0⦌)) :
    SSet.IsCardinalFiltered.{w} ℵ₀ (comma j X) :=
  isCardinalFiltered_comma_of_elements hj (SSet.presheaves.isCardinalFiltered_elements_op_of_mem hX)

/-- **Ind-objects by their elements**: a presheaf on a small infinity-category is an Ind-object
exactly when the opposite of its elements is filtered. -/
theorem mem_indCategory_iff {hκ : (ℵ₀ : Cardinal.{w}).IsRegular}
    {X : (SSet.presheaves.{w} C) _⦋0⦌} :
    X ∈ (SSet.indCategory C ℵ₀ hκ).obj (op ⦋0⦌) ↔
      SSet.IsCardinalFiltered.{w} ℵ₀ (SSet.presheaves.elements X).op := by
  refine ⟨SSet.presheaves.isCardinalFiltered_elements_op_of_mem, fun hX ↦ ?_⟩
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding C
  exact mem_indCategory_of_isExtendedAt j (isRepresentable_app_of_isYonedaEmbedding hj)
    (isExtendedAt_proj_of_isYonedaEmbedding hj X) (isCardinalFiltered_comma_of_elements hj hX)

/-- If `C` has finite colimits, the Ind-objects are the left exact presheaves. -/
theorem mem_indCategory_iff_isLeftExact (hC : SSet.HasFiniteColimits C)
    {hκ : (ℵ₀ : Cardinal.{w}).IsRegular} {X : (SSet.presheaves.{w} C) _⦋0⦌} :
    X ∈ (SSet.indCategory C ℵ₀ hκ).obj (op ⦋0⦌) ↔ SSet.IsLeftExact (SSet.homOfVertex X) :=
  mem_indCategory_iff.trans ⟨SSet.presheaves.isLeftExact_of_isCardinalFiltered_elements_op,
    fun h ↦ SSet.presheaves.isCardinalFiltered_elements_op hC h⟩

/-- If `C` has finite colimits, the Ind-category is the full subcategory of left exact
presheaves. -/
theorem indCategory_eq_fullSubcomplex_isLeftExact (hC : SSet.HasFiniteColimits C)
    {hκ : (ℵ₀ : Cardinal.{w}).IsRegular} :
    SSet.indCategory C ℵ₀ hκ = InfinityCat.fullSubcomplex (SSet.presheaves.{w} C)
      {X | SSet.IsLeftExact (SSet.homOfVertex (D := SSet.infinityCategoryOfSpaces.{w}) X)} := by
  ext n x
  refine ⟨fun h v ↦ (mem_indCategory_iff_isLeftExact hC (hκ := hκ)).1 ((SSet.indCategory C ℵ₀ hκ).map v.op h), fun h v ↦ ?_⟩
  have h' := (mem_indCategory_iff_isLeftExact hC (hκ := hκ)).2 (h v) (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h'

end InfinityFoundations
