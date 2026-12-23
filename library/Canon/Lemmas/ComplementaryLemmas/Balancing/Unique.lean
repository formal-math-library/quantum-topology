import Canon.InfinityCat.Equivalence
import Canon.Lemmas.ComplementaryLemmas.Balancing.Equations
import Canon.Lemmas.SSet.CodiscreteMaps

/-!
# Universal balanced functors are unique

Two universal balanced functors `C × D → T` and `C × D → T'` differ by an equivalence `T → T'` that
respects the balancings.

## Main definitions and results

* `ComplementaryLemmas.ObjectFamily.compHomotopy`: the composite of two natural transformations.
* `ComplementaryLemmas.Balancing.IsMap.trans`, `ComplementaryLemmas.Balancing.IsMap.comp`: maps of balanced
  functors compose, and functors preserve them.
* `ComplementaryLemmas.Balancing.IsUniversal.exists_isEquivalence`: uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas

variable {K V C D T T' X Y Z : SSet.{u}}

namespace ObjectFamily

variable [Quasicategory Y] {F G H : X ⟶ Y}

/-- The composite of two natural transformations. -/
noncomputable def compHomotopy (θ : SSet.Homotopy F G) (η : SSet.Homotopy G H) :
    SSet.Homotopy F H :=
  homotopy (homMk (f := ⟨F⟩) (g := ⟨G⟩) θ.h θ.h₀ θ.h₁ ≫ homMk (g := ⟨H⟩) η.h η.h₀ η.h₁) rfl rfl

/-- The composite of natural transformations with invertible components has invertible
components. -/
theorem componentwiseInvertible_compHomotopy {θ : SSet.Homotopy F G} {η : SSet.Homotopy G H}
    (hθ : θ.ComponentwiseInvertible) (hη : η.ComponentwiseInvertible) :
    (compHomotopy θ η).ComponentwiseInvertible := by
  have := isIso_homMk (f := ⟨F⟩) (g := ⟨G⟩) θ.h₀ θ.h₁
    ((CoherentMonoidal.componentwiseInvertible_iff _).1 hθ)
  have := isIso_homMk (f := ⟨G⟩) (g := ⟨H⟩) η.h₀ η.h₁
    ((CoherentMonoidal.componentwiseInvertible_iff _).1 hη)
  exact componentwiseInvertible_homotopy _ _ _

/-- The composite of natural transformations, at families of objects. -/
theorem app₂_compHomotopy {F G H : C ⊗ D ⟶ Y} (θ : SSet.Homotopy F G) (η : SSet.Homotopy G H)
    (c : ObjectFamily K C) (d : ObjectFamily K D) :
    app₂ (compHomotopy θ η) c d = app₂ θ c d ≫ app₂ η c d := by
  refine (restrict_comp (lift c.toMap d.toMap) (homMk (f := ⟨F⟩) (g := ⟨G⟩) θ.h θ.h₀ θ.h₁)
    (homMk (g := ⟨H⟩) η.h η.h₀ η.h₁) rfl rfl rfl).trans ?_
  rw [restrict_homMk, restrict_homMk]
  rfl

end ObjectFamily

open ObjectFamily

/-- A functor preserves invertible components. -/
theorem componentwiseInvertible_homotopyComp {F G : X ⟶ Y} {θ : SSet.Homotopy F G}
    (hθ : θ.ComponentwiseInvertible) (H : Y ⟶ Z) :
    SSet.Homotopy.ComponentwiseInvertible (SSet.homotopyComp θ H) :=
  fun x => (hθ x).map fun I => (I.map H).ofEq rfl

namespace Balancing

variable {μ : MonoidalData V} {σ : μ.SymmetricData} {a : μ.LeftAction C} {b : μ.LeftAction D}
  {G G' G'' : C ⊗ D ⟶ T} {β : Balancing σ a b G} {β' : Balancing σ a b G'}
  {β'' : Balancing σ a b G''}

/-- A functor preserves maps of balanced functors. -/
theorem IsMap.comp {θ : SSet.Homotopy G G'} (h : β.IsMap β' θ) (F : T ⟶ T') :
    (β.comp F).IsMap (β'.comp F) (SSet.homotopyComp θ F) := by
  intro K v c d
  obtain ⟨r, h₁, h₂⟩ := h v c d
  exact ⟨r ≫ F, isCompositeTransformation_comp F h₁, isCompositeTransformation_comp F h₂⟩

/-- Maps of balanced functors compose. -/
theorem IsMap.trans [Quasicategory T] {θ : SSet.Homotopy G G'} {η : SSet.Homotopy G' G''}
    (h : β.IsMap β' θ) (h' : β'.IsMap β'' η) : β.IsMap β'' (compHomotopy θ η) := by
  rw [isMap_iff] at *
  intro K v c d
  rw [app₂_compHomotopy, app₂_compHomotopy, ← Category.assoc, h, Category.assoc, h', Category.assoc]

namespace IsUniversal

variable {P : SSet.{u} → Prop} {L : MorphismProperty SSet.{u}} [L.IsMultiplicative]
  {pair : C ⊗ D ⟶ T} {pair' : C ⊗ D ⟶ T'} {β : Balancing σ a b pair} {β' : Balancing σ a b pair'}

/-- Functors `T → T' → T` over a universal balanced functor compose to the identity. -/
theorem exists_homotopy_id [Quasicategory T] (h : β.IsUniversal P L) (hT : P T) {F : T ⟶ T'}
    {F' : T' ⟶ T} (hF : L F) (hF' : L F') {θ : SSet.Homotopy (pair ≫ F) pair'}
    {θ' : SSet.Homotopy (pair' ≫ F') pair} (hθ : θ.ComponentwiseInvertible)
    (hθ' : θ'.ComponentwiseInvertible) (hm : (β.comp F).IsMap β' θ)
    (hm' : (β'.comp F').IsMap β θ') :
    ∃ H : SSet.Homotopy (F ≫ F') (𝟙 T), H.ComponentwiseInvertible :=
  h.unique hT (L.comp_mem F F' hF hF') (L.id_mem T) _
    (componentwiseInvertible_compHomotopy (componentwiseInvertible_homotopyComp hθ F') hθ')
    (IsMap.trans (hm.comp F') hm')

/-- **Universal balanced functors are unique**, up to an equivalence that respects the
balancings. -/
theorem exists_isEquivalence (hP : ∀ {E}, P E → E.Quasicategory) (h : β.IsUniversal P L)
    (h' : β'.IsUniversal P L) (hT : P T) (hT' : P T')
    (hl : ∀ d, L (lift (𝟙 C) (SSet.const d) ≫ pair))
    (hr : ∀ c, L (lift (SSet.const c) (𝟙 D) ≫ pair))
    (hl' : ∀ d, L (lift (𝟙 C) (SSet.const d) ≫ pair'))
    (hr' : ∀ c, L (lift (SSet.const c) (𝟙 D) ≫ pair')) :
    ∃ (F : T ⟶ T') (θ : SSet.Homotopy (pair ≫ F) pair'), L F ∧ IsEquivalence F ∧
      θ.ComponentwiseInvertible ∧ (β.comp F).IsMap β' θ := by
  have := hP hT
  have := hP hT'
  obtain ⟨F, θ, hF, hθ, hm⟩ := h.factor hT' hl' hr' β'
  obtain ⟨F', θ', hF', hθ', hm'⟩ := h'.factor hT hl hr β
  obtain ⟨H, hH⟩ := h.exists_homotopy_id hT hF hF' hθ hθ' hm hm'
  obtain ⟨H', hH'⟩ := h'.exists_homotopy_id hT' hF' hF hθ' hθ hm' hm
  obtain ⟨J, hJ, -⟩ := CoherentMonoidal.exists_inverse H hH
  exact ⟨F, θ, hF, ⟨‹_›, ‹_›, F',
    ⟨J.h, J.h₀, J.h₁, (CoherentMonoidal.componentwiseInvertible_iff _).1 hJ⟩,
    ⟨H'.h, H'.h₀, H'.h₁, (CoherentMonoidal.componentwiseInvertible_iff _).1 hH'⟩⟩, hθ, hm⟩

end IsUniversal

end Balancing

end ComplementaryLemmas
