import Canon.Bridge.Proofs.InfinityCat.DiscreteMappingSpaces
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Recognising an equivalence with the nerve of a category

A map from a quasicategory to the nerve of a category is an equivalence as soon as the spaces of
maps of the source are discrete, two edges with one image are homotopic, every morphism between
images is the image of an edge, and every object is isomorphic to an image.  This is how taking
`π₀` identifies an infinity-category with an ordinary category.

## Main results

* `InfinityCat.isEquivalence_nerveMap_functor`: the nerve of an equivalence of
  categories is an equivalence.
* `InfinityCat.isEquivalence_toNerve`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Naturally isomorphic functors have naturally equivalent nerves. -/
theorem areNaturallyEquivalent_nerveMap_of_iso {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (e : F ≅ G) : AreNaturallyEquivalent (nerveMap F) (nerveMap G) := by
  refine ⟨nerveHomotopy e.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _, fun k => ?_⟩
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (e.hom.app j))
    (component_nerveHomotopy e.hom j).symm (isInvertibleEdge_edgeMk_of_isIso _)

/-- The nerve of an equivalence of categories is an equivalence of quasicategories. -/
theorem isEquivalence_nerveMap_functor {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) [F.IsEquivalence] : IsEquivalence (nerveMap F) :=
  ⟨inferInstance, inferInstance, nerveMap F.inv,
    areNaturallyEquivalent_nerveMap_of_iso F.asEquivalence.unitIso,
    areNaturallyEquivalent_nerveMap_of_iso F.asEquivalence.counitIso⟩

variable {C : SSet.{u}} [Quasicategory C] {D : Type u} [Category.{u} D] {π : C ⟶ nerve D}

/-- A map from a quasicategory to the nerve of a category is an equivalence if boundaries of
dimension at least three fill in the source, edges with one image have one class, every morphism
between images is an image and every object is isomorphic to an image. -/
theorem isEquivalence_toNerve
    (hfill : ∀ (n : ℕ) (β : (∂Δ[n + 3] : SSet.{u}) ⟶ C),
      ∃ τ : Δ[n + 3] ⟶ C, ∂Δ[n + 3].ι ≫ τ = β)
    (hfaith : ∀ {x y : C _⦋0⦌} (e e' : Edge x y),
      nerve.homEquiv (e.map π) = nerve.homEquiv (e'.map π) →
        Truncated.HomotopyCategory.homMk e.toTruncated =
          Truncated.HomotopyCategory.homMk e'.toTruncated)
    (hfull : ∀ (x y : C _⦋0⦌) (g : nerveEquiv (π.app _ x) ⟶ nerveEquiv (π.app _ y)),
      ∃ e : Edge x y, nerve.homEquiv (e.map π) = g)
    (hsurj : ∀ d : D, ∃ x : C _⦋0⦌, Nonempty (nerveEquiv (π.app _ x) ≅ d)) :
    IsEquivalence π := by
  obtain ⟨η, hηe, hη⟩ := exists_isEquivalence_toNerve_homotopyCategory hfill
  let Φ : ((truncation 2).obj C).HomotopyCategory ⥤ D :=
    Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map π)
  have hΦ : ∀ {x y : C _⦋0⦌} (e : Edge x y),
      Φ.map (Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv (e.map π) :=
    fun e => Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  have hfac : η ≫ nerveMap Φ = π := by
    refine nerve_hom_ext_of_edges fun z => ?_
    let e : Edge (C.δ 1 z) (C.δ 0 z) := Edge.mk z rfl rfl
    have h₁ : η.app (op ⦋1⦌) z =
        ComposableArrows.mk₁ (Truncated.HomotopyCategory.homMk e.toTruncated) := by
      have h : ComposableArrows.mk₁ (nerve.homEquiv (e.map η)) = η.app (op ⦋1⦌) e.edge :=
        (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
      exact h.symm.trans (ComposableArrows.arrowEquiv.injective (hη e))
    have h₂ : π.app (op ⦋1⦌) z = ComposableArrows.mk₁ (nerve.homEquiv (e.map π)) :=
      ((nerve.mk₁_homEquiv_apply (e.map π)).trans (ComposableArrows.mk₁_hom _)).symm
    rw [h₂, ← hΦ e]
    show (nerveMap Φ).app _ (η.app (op ⦋1⦌) z) = _
    rw [h₁]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hf : Φ.Faithful := by
    refine ⟨fun {a b} g g' h => ?_⟩
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g'
    exact hfaith e e' ((hΦ e).symm.trans (h.trans (hΦ e')))
  have hfu : Φ.Full := by
    refine ⟨fun {a b} g => ?_⟩
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨e, he⟩ := hfull x y g
    exact ⟨Truncated.HomotopyCategory.homMk e.toTruncated, (hΦ e).trans he⟩
  have hes : Φ.EssSurj := ⟨fun d => by
    obtain ⟨x, ⟨i⟩⟩ := hsurj d
    exact ⟨Truncated.HomotopyCategory.mk x, ⟨i⟩⟩⟩
  have : Φ.IsEquivalence := { }
  rw [← hfac]
  exact hηe.comp (isEquivalence_nerveMap_functor Φ)

end InfinityCat
