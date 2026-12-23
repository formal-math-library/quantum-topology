import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Strongly coCartesian morphisms and lifts of the universes of morphisms

Lifting the universes of the morphisms of the source and the target of a functor keeps the
morphisms over a given one and the strongly coCartesian morphisms.

## Main results

* `CategoryTheory.Functor.isHomLift_liftHoms_iff`.
* `CategoryTheory.Functor.isStronglyCocartesian_liftHoms`,
  `CategoryTheory.Functor.isStronglyCocartesian_of_liftHoms`.
-/

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {D : Type u} [Category.{v} D] {I : Type u'} [Category.{v'} I] (p : D ⥤ I)

/-- A functor between the categories with lifted morphisms. -/
abbrev liftHoms : ULiftHom.{w} D ⥤ ULiftHom.{w'} I :=
  ULiftHom.down ⋙ p ⋙ ULiftHom.up

/-- The morphisms over a given one are those of the functor. -/
theorem isHomLift_liftHoms_iff {i j : ULiftHom.{w'} I} {a b : ULiftHom.{w} D} (f : i ⟶ j)
    (φ : a ⟶ b) : p.liftHoms.IsHomLift f φ ↔
      p.IsHomLift (ULiftHom.down.map f) (ULiftHom.down.map φ) := by
  constructor
  · intro h
    cases h
    exact IsHomLift.map (p := p) _
  · intro h
    have key : ∀ {a₀ b₀ : D} {i₀ j₀ : I} (f₀ : i₀ ⟶ j₀) (φ₀ : a₀ ⟶ b₀), p.IsHomLift f₀ φ₀ →
        (ULiftHom.down ⋙ p ⋙ ULiftHom.up : ULiftHom.{w} D ⥤ ULiftHom.{w'} I).IsHomLift
          (show (ULiftHom.objUp i₀ : ULiftHom.{w'} I) ⟶ ULiftHom.objUp j₀ from ULift.up f₀)
          (show (ULiftHom.objUp a₀ : ULiftHom.{w} D) ⟶ ULiftHom.objUp b₀ from ULift.up φ₀) := by
      intro a₀ b₀ i₀ j₀ f₀ φ₀ h₀
      cases h₀
      exact IsHomLift.map _
    exact key (ULiftHom.down.map f) (ULiftHom.down.map φ) h

/-- Lifting the universes of the morphisms keeps strongly coCartesian morphisms. -/
theorem isStronglyCocartesian_liftHoms {i j : ULiftHom.{w'} I} {a b : ULiftHom.{w} D} (f : i ⟶ j)
    (φ : a ⟶ b) (h : p.IsStronglyCocartesian (ULiftHom.down.map f) (ULiftHom.down.map φ)) :
    p.liftHoms.IsStronglyCocartesian f φ := by
  refine { toIsHomLift := (isHomLift_liftHoms_iff p f φ).2 h.toIsHomLift,
           universal_property' := fun {c} g ψ hψ => ?_ }
  have hψ' : p.IsHomLift (ULiftHom.down.map f ≫ ULiftHom.down.map g) (ULiftHom.down.map ψ) :=
    (isHomLift_liftHoms_iff p (f ≫ g) ψ).1 hψ
  obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ := IsStronglyCocartesian.universal_property p
    (ULiftHom.down.map f) (ULiftHom.down.map φ) (ULiftHom.down.map g) _ rfl
    (ULiftHom.down.map ψ)
  refine ⟨ULift.up χ, ⟨(isHomLift_liftHoms_iff p g (ULift.up χ : b ⟶ c)).2 hχ,
    ULift.ext _ _ hfac⟩, fun χ' h' => ULift.ext _ _ ?_⟩
  exact huniq χ'.down ⟨(isHomLift_liftHoms_iff p g χ').1 h'.1, congrArg ULift.down h'.2⟩

/-- Strongly coCartesian morphisms for the lifted functor are strongly coCartesian. -/
theorem isStronglyCocartesian_of_liftHoms {i j : ULiftHom.{w'} I} {a b : ULiftHom.{w} D}
    (f : i ⟶ j) (φ : a ⟶ b) (h : p.liftHoms.IsStronglyCocartesian f φ) :
    p.IsStronglyCocartesian (ULiftHom.down.map f) (ULiftHom.down.map φ) := by
  refine { toIsHomLift := (isHomLift_liftHoms_iff p f φ).1 h.toIsHomLift,
           universal_property' := fun {c} g ψ hψ => ?_ }
  let P : ULiftHom.{w} D ⥤ ULiftHom.{w'} I := p.liftHoms
  let g' : j ⟶ P.obj (ULiftHom.objUp c) := ULift.up g
  let ψ' : a ⟶ ULiftHom.objUp c := ULift.up ψ
  have hψ' : P.IsHomLift (f ≫ g') ψ' :=
    (isHomLift_liftHoms_iff p (f ≫ g') ψ').2 hψ
  obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ := IsStronglyCocartesian.universal_property P
    f φ g' _ rfl ψ'
  refine ⟨χ.down, ⟨(isHomLift_liftHoms_iff p g' χ).1 hχ, congrArg ULift.down hfac⟩,
    fun χ' h' => congrArg ULift.down (huniq (ULift.up χ' : b ⟶ ULiftHom.objUp c) ⟨?_, ?_⟩)⟩
  · exact (isHomLift_liftHoms_iff p g' (ULift.up χ' : b ⟶ ULiftHom.objUp c)).2 h'.1
  · exact ULift.ext _ _ h'.2

/-- Lifts along a functor give lifts with lifted morphisms. -/
theorem exists_isStronglyCocartesian_liftHoms
    (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i), ∃ (d' : D) (φ : d ⟶ d'),
      p.IsStronglyCocartesian f φ)
    (d : ULiftHom.{w} D) {i : ULiftHom.{w'} I}
    (f : (ULiftHom.down ⋙ p ⋙ ULiftHom.up : ULiftHom.{w} D ⥤ ULiftHom.{w'} I).obj d ⟶ i) :
    ∃ (d' : ULiftHom.{w} D) (φ : d ⟶ d'), p.liftHoms.IsStronglyCocartesian f φ := by
  obtain ⟨d', φ, hφ⟩ := hp (ULiftHom.down.obj d) (ULiftHom.down.map f)
  exact ⟨ULiftHom.objUp d', (show d ⟶ (ULiftHom.objUp d' : ULiftHom.{w} D) from ULift.up φ),
    isStronglyCocartesian_liftHoms p f _ hφ⟩

end CategoryTheory.Functor
