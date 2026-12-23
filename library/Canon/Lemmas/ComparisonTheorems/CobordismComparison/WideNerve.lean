import Canon.Lemmas.ComparisonTheorems.CobordismCategory.FreeIdentities
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The nerve of a wide subcategory of a topological category

A wide subcategory has the subspace topology.  Its strings are then a subspace of the strings of the
category, those all of whose morphisms belong to it.

## Main definitions

* `ComparisonTheorems.TopologicalCategory.forgetWide t W`: the inclusion of the nerves.

## Main results

* `ComparisonTheorems.TopologicalCategory.Strings.isEmbedding_forget`
* `ComparisonTheorems.TopologicalCategory.mem_range_forgetWide`
* `ComparisonTheorems.TopologicalCategory.HasFreeIdentities.wide`: the identities stay free.
-/

open CategoryTheory Set Topology

noncomputable section

namespace ComparisonTheorems.TopologicalCategory

variable {C : Type} [SmallCategory C] (t : TopologicalSpace (Arrow C)) (W : MorphismProperty C)
  [W.IsMultiplicative] {k : ℕ}

/-- A morphism of a wide subcategory is determined by the morphism of the category. -/
theorem injective_mapArrow_wide : Function.Injective (wideSubcategoryInclusion W).mapArrow.obj := by
  rintro ⟨⟨x⟩, ⟨y⟩, ⟨f, hf⟩⟩ ⟨⟨x'⟩, ⟨y'⟩, ⟨f', hf'⟩⟩ h
  change Arrow.mk f = Arrow.mk f' at h
  cases h
  rfl

/-- A string of a wide subcategory, as a string of the category. -/
def Strings.forget (x : Strings (t.induced (wideSubcategoryInclusion W).mapArrow.obj) k) :
    Strings t k :=
  (show ComposableArrows (WideSubcategory W) k from x) ⋙ wideSubcategoryInclusion W

/-- The strings of a wide subcategory are a subspace. -/
theorem Strings.isEmbedding_forget (k : ℕ) : IsEmbedding (Strings.forget t W (k := k)) := by
  refine ⟨⟨?_⟩, fun x y h ↦ Arrow.functor_ext fun i j f ↦ injective_mapArrow_wide W
    (congrArg (fun z : ComposableArrows C k ↦ Arrow.mk (z.map f)) h)⟩
  simp only [instTopologicalSpaceStrings, induced_iInf, induced_compose]
  rfl

/-- The nerve of a wide subcategory with the subspace topology lies in the nerve of the category. -/
def forgetWide : nerve (t.induced (wideSubcategoryInclusion W).mapArrow.obj) ⟶ nerve t where
  app n := TopCat.ofHom ⟨Strings.forget t W, (Strings.isEmbedding_forget t W n.unop.len).continuous⟩

/-- A string belongs to the wide subcategory if all its morphisms do. -/
theorem mem_range_forgetWide {n : SimplexCategoryᵒᵖ} (x : ComposableArrows C n.unop.len) :
    (show (nerve t).obj n from x) ∈ range ((forgetWide t W).app n) ↔
      ∀ ⦃i j⦄ (f : i ⟶ j), W (x.map f) := by
  constructor
  · rintro ⟨y, rfl⟩ i j f
    exact ((show ComposableArrows (WideSubcategory W) n.unop.len from y).map f).property
  · intro h
    let y : ComposableArrows (WideSubcategory W) n.unop.len :=
      { obj i := ⟨x.obj i⟩
        map f := ⟨x.map f, h f⟩
        map_id i := WideSubcategory.hom_ext _ (x.map_id i)
        map_comp f g := WideSubcategory.hom_ext _ (x.map_comp f g) }
    exact ⟨y, rfl⟩

variable {t} in
/-- If the identities of a category are free, so are those of a wide subcategory. -/
theorem HasFreeIdentities.wide (h : HasFreeIdentities t) :
    HasFreeIdentities (t.induced (wideSubcategoryInclusion W).mapArrow.obj) := by
  have key : ∀ f : Arrow (WideSubcategory W),
      IsIdentity f ↔ IsIdentity ((wideSubcategoryInclusion W).mapArrow.obj f) := fun f ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨x.obj, hx ▸ rfl⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x⟩, injective_mapArrow_wide W hx⟩⟩
  refine ⟨?_, fun f g hfg ↦ (key _).2 (h.of_comp f.hom g.hom ((key _).1 hfg))⟩
  rw [show {f : Arrow (WideSubcategory W) | IsIdentity f} =
    (wideSubcategoryInclusion W).mapArrow.obj ⁻¹' {f | IsIdentity f} from Set.ext key]
  exact @IsClopen.preimage _ _ (_) t _ h.isClopen _ continuous_induced_dom

end ComparisonTheorems.TopologicalCategory
