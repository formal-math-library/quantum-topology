import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.NerveUniversalArrow
import Canon.Lemmas.InfinityCat.RepresentableTwoPoints
import Canon.Lemmas.InfinityCat.UniversalArrowFullPart

/-!
# Functors of sets that an object corepresents, as functors to spaces

A functor `R` from a category to sets gives a functor from its nerve to the ∞-category of spaces
with discrete values.  An element `t` of `R(e)` that corepresents `R` is a point of its value at
`e` which is a universal arrow.

## Main results

* `ComplementaryLemmas.isUniversalArrow_comp`: composites of universal arrows are universal.
* `ComplementaryLemmas.exists_isUniversalArrow_discrete`: the universal arrow of a corepresented functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.MapSpace

noncomputable section

namespace ComplementaryLemmas

/-- A composite of universal arrows is a universal arrow for the composite functor. -/
theorem isUniversalArrow_comp {B C D : SSet.{u}} [Quasicategory B] [Quasicategory C]
    [Quasicategory D] {G : D ⟶ C} {H : B ⟶ D} {c : C _⦋0⦌} {d : D _⦋0⦌} {b : B _⦋0⦌}
    {e₁ : Edge c (G.app _ d)} {e₂ : Edge d (H.app _ b)} {e : Edge c ((H ≫ G).app _ b)}
    (h₁ : IsUniversalArrow G e₁) (h₂ : IsUniversalArrow H e₂)
    (s : Edge.CompStruct e₁ (e₂.map G) e) : IsUniversalArrow (H ≫ G) e := by
  intro y
  obtain ⟨φ₁, ⟨σ₁, a₂, a₀, a₁⟩, k₁⟩ := h₁ (H.app _ y)
  obtain ⟨φ₂, ⟨σ₂, b₂, b₀, b₁⟩, k₂⟩ := h₂ y
  refine ⟨φ₂ ≫ φ₁, (isComparisonMap_iff _).2 ?_,
    RepresentableTwoPoints.isHomotopyEquivalence_comp k₂ k₁⟩
  have t₁ : edgeCls e₁ (mapSpace B b y) ≫ edgeCls (e₂.map G) _ = edgeCls e _ := by
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨snd _ _ ≫ yonedaEquiv.symm s.simplex, ?_, ?_, ?_⟩ <;>
      rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    exacts [congrArg (fun w => snd _ _ ≫ yonedaEquiv.symm w) s.d₂,
      congrArg (fun w => snd _ _ ≫ yonedaEquiv.symm w) s.d₀,
      congrArg (fun w => snd _ _ ≫ yonedaEquiv.symm w) s.d₁]
  have t₂ : edgeCls (e₂.map G) (mapSpace B b y) ≫ imageCls (H ≫ G) (𝟙 _) = imageCls G φ₂ := by
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ₂ ≫ G, ?_, ?_, ?_⟩
    · rw [reassoc_of% b₂, yonedaEquiv_symm_comp]
      rfl
    · rw [reassoc_of% b₀, family_id]
    · rw [reassoc_of% b₁]
      rfl
  have t₃ : edgeCls e₁ (mapSpace B b y) ≫ imageCls G φ₂ = MapSpace.cls (φ₂ ≫ φ₁) := by
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨φ₂ ▷ _ ≫ σ₁, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, a₂, whiskerRight_snd_assoc]
    · rw [whisker_exchange_assoc, a₀]
      exact (Category.assoc _ _ _).symm
    · rw [whisker_exchange_assoc, a₁, family_comp]
      rfl
  exact (congrArg (· ≫ _) t₁.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) t₂).trans t₃))

variable {J : Type (u + 1)} [Category.{u} J]

/-- **The universal arrow of a corepresented functor.**  If every element of every `R(j)` is the
image of `t ∈ R(e)` under exactly one morphism `e ⟶ j`, then the functor to spaces given by `R` has
a universal arrow from the point at `e`. -/
theorem exists_isUniversalArrow_discrete (R : J ⥤ Type u) (e : J) (t : R.obj e)
    (h : ∀ j, Function.Bijective fun f : e ⟶ j => R.map f t) :
    ∃ η : Edge kanComplexNerve.point.{u}
        ((nerveMap R ≫ discreteMap).app (op ⦋0⦌) (nerveEquiv.symm e)),
      IsUniversalArrow (nerveMap R ≫ discreteMap) η := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  suffices H : ∃ η : Edge kanComplexNerve.point.{u}
      ((nerveMap R ≫ discreteMap ≫ 𝟙 _).app (op ⦋0⦌) (nerveEquiv.symm e)),
      IsUniversalArrow (nerveMap R ≫ discreteMap ≫ 𝟙 _) η by
    rwa [Category.comp_id] at H
  obtain ⟨g, hg⟩ := RepresentableTwoPoints.exists_isInvertibleEdge_point.{u}
  have h₀ := IsUniversalArrow.of_isInvertibleEdge
    (RepresentableExamples.isUniversalArrow_iso (Iso.refl infinityCategoryOfSpaces.{u})
      kanComplexNerve.point) g hg (Edge.CompStruct.idComp g)
  have h₁ := IsUniversalArrow.comp_fullyFaithful (s := nerveEquiv.symm PUnit.{u + 1})
    RepresentableTwoPoints.isFullyFaithful_discreteMap.{u} h₀
  have h₂ := isUniversalArrow_nerveArrow R (x := PUnit.{u + 1}) (z := e) (↾fun _ => t) fun j =>
    ⟨fun f f' hf => (h j).1 (ConcreteCategory.congr_hom hf PUnit.unit), fun w => by
      obtain ⟨f, hf⟩ := (h j).2 (w PUnit.unit)
      exact ⟨f, by ext ⟨⟩; exact hf⟩⟩
  let g' : Edge kanComplexNerve.point.{u}
      ((discreteMap.{u} ≫ 𝟙 _).app (op ⦋0⦌) (nerveEquiv.symm PUnit.{u + 1})) := g
  obtain ⟨η, ⟨s⟩⟩ := exists_compStruct g' ((nerveArrow R (x := PUnit.{u + 1}) (z := e)
    (↾fun _ => t)).map (discreteMap.{u} ≫ 𝟙 _))
  exact ⟨η, isUniversalArrow_comp h₁ h₂ s⟩

end ComplementaryLemmas
