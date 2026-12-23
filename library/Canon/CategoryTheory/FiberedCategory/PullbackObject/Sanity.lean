import Canon.CategoryTheory.FiberedCategory.PullbackObject
import Canon.CategoryTheory.FiberedCategory.CartesianMorphism
import Canon.Lemmas.FiberedCategory.CospanOverNat
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Card

/-!
# Tests for pullbacks of objects in a category over a base

An object `ξ` is a pullback of `η` to `U` when `ξ` lies over `U` and some arrow `ξ ⟶ η` is
cartesian.  Such pullbacks exist along every arrow in a fibered category, compose, include the
isomorphic objects, and are unique up to isomorphism over a thin base.  For the identity functor
and for the category of objects over `X` every arrow gives a pullback; over the one-point
category only the isomorphic objects are pullbacks; and in the cospan `left ⟶ one ⟵ right` over
`0 ≤ 2 ≥ 1` the object `right` is not a pullback of `one`, although the arrow between them is
cartesian in the weak sense.
-/

namespace CategoryTheory.Functor

open Limits

variable {C F : Type*} [Category C] [Category F]

/-- A pullback of `η` to `U` lies over `U`. -/
theorem IsPullbackOfTo.obj_eq {p : F ⥤ C} {ξ η : F} {U : C} (h : p.IsPullbackOfTo ξ η U) :
    p.obj ξ = U := by
  obtain ⟨f, φ, hφ⟩ := h
  exact IsHomLift.domain_eq p f φ

/-- In the words of the source: `ξ` is a pullback of `η` to `U` exactly when `ξ` lies over `U`
and some arrow `φ : ξ ⟶ η` is cartesian, that is every `ψ : ζ ⟶ η` with `p(ψ) = p(φ) ∘ h` is
`φ ∘ θ` for exactly one `θ : ζ ⟶ ξ` with `p(θ) = h`. -/
theorem isPullbackOfTo_iff_isCartesianMorphism (p : F ⥤ C) (ξ η : F) (U : C) :
    p.IsPullbackOfTo ξ η U ↔ p.obj ξ = U ∧ ∃ φ : ξ ⟶ η, p.IsCartesianMorphism φ := by
  constructor
  · rintro ⟨f, φ, hφ⟩
    obtain rfl := IsHomLift.domain_eq p f φ
    obtain rfl := IsHomLift.eq_of_isHomLift p f φ
    refine ⟨rfl, φ, fun ζ ψ h hh => ?_⟩
    have : p.IsHomLift (h ≫ p.map φ) ψ := by rw [hh]; exact .map ψ
    obtain ⟨θ, ⟨h1, h2⟩, hu⟩ := hφ.universal_property' h ψ
    refine ⟨θ, ⟨(IsHomLift.eq_of_isHomLift p h θ).symm, h2⟩, fun θ' ⟨h1', h2'⟩ => hu θ' ⟨?_, h2'⟩⟩
    subst h1'
    exact .map θ'
  · rintro ⟨rfl, φ, hφ⟩
    refine ⟨p.map φ, φ, ⟨fun {ζ} g ψ hψ => ?_⟩⟩
    obtain ⟨θ, ⟨h1, h2⟩, hu⟩ := hφ ψ g (IsHomLift.eq_of_isHomLift p (g ≫ p.map φ) ψ)
    refine ⟨θ, ⟨?_, h2⟩, fun θ' ⟨h1', h2'⟩ => hu θ' ⟨(IsHomLift.eq_of_isHomLift p g θ').symm, h2'⟩⟩
    subst h1
    exact .map θ

/-- An object is a pullback of every isomorphic object to its own image. -/
theorem isPullbackOfTo_of_iso (p : F ⥤ C) {ξ η : F} (e : ξ ≅ η) :
    p.IsPullbackOfTo ξ η (p.obj ξ) :=
  ⟨p.map e.hom, e.hom, inferInstance⟩

/-- An object is a pullback of itself to its own image. -/
theorem isPullbackOfTo_self (p : F ⥤ C) (ξ : F) : p.IsPullbackOfTo ξ ξ (p.obj ξ) :=
  isPullbackOfTo_of_iso p (Iso.refl ξ)

/-- A pullback of a pullback is a pullback. -/
theorem IsPullbackOfTo.trans {p : F ⥤ C} {ξ η κ : F} {U V : C} (h₁ : p.IsPullbackOfTo ξ η U)
    (h₂ : p.IsPullbackOfTo η κ V) : p.IsPullbackOfTo ξ κ U := by
  obtain ⟨f, φ, hφ⟩ := h₁
  obtain ⟨g, ψ, hψ⟩ := h₂
  obtain rfl := IsHomLift.domain_eq p g ψ
  exact ⟨f ≫ g, φ ≫ ψ, inferInstance⟩

/-- In a fibered category every object `η` has a pullback to `U` for every arrow `U ⟶ p(η)`. -/
theorem exists_isPullbackOfTo_of_isFibered (p : F ⥤ C) [p.IsFibered] (η : F) {U : C}
    (f : U ⟶ p.obj η) : ∃ ξ, p.IsPullbackOfTo ξ η U := by
  obtain ⟨ξ, φ, hφ⟩ := IsPreFibered.exists_isCartesian p rfl f
  exact ⟨ξ, f, φ, inferInstance⟩

/-- Over a base with at most one arrow between two objects, two pullbacks of `η` to `U` are
isomorphic. -/
theorem IsPullbackOfTo.nonempty_iso [Quiver.IsThin C] {p : F ⥤ C} {ξ ξ' η : F} {U : C}
    (h : p.IsPullbackOfTo ξ η U) (h' : p.IsPullbackOfTo ξ' η U) : Nonempty (ξ ≅ ξ') := by
  obtain ⟨f, φ, hφ⟩ := h
  obtain ⟨f', φ', hφ'⟩ := h'
  obtain rfl : f = f' := Subsingleton.elim _ _
  exact ⟨IsStronglyCartesian.domainIsoOfBaseIso p (f := f) (f' := f) (g := Iso.refl U)
    (by simp) φ' φ⟩

/-- For the identity functor, `ξ` is a pullback of `η` to `U` exactly when `ξ = U` and there is
an arrow `ξ ⟶ η`: every arrow is cartesian. -/
theorem isPullbackOfTo_id_iff (ξ η U : C) :
    (𝟭 C).IsPullbackOfTo ξ η U ↔ ξ = U ∧ Nonempty (ξ ⟶ η) := by
  rw [isPullbackOfTo_iff_isCartesianMorphism]
  refine and_congr Iff.rfl ⟨fun ⟨φ, _⟩ => ⟨φ⟩, fun ⟨φ⟩ => ⟨φ, fun ζ ψ h hh => ?_⟩⟩
  exact ⟨h, ⟨rfl, hh⟩, fun θ hθ => hθ.1⟩

/-- In the ordered set `ℕ` over itself, `0` is a pullback of `1` to `0`. -/
theorem isPullbackOfTo_id_nat : (𝟭 ℕ).IsPullbackOfTo 0 1 0 :=
  (isPullbackOfTo_id_iff _ _ _).2 ⟨rfl, ⟨homOfLE zero_le_one⟩⟩

/-- In the ordered set `ℕ` over itself, `0` is not a pullback of `1` to `5`: it lies over `0`. -/
theorem not_isPullbackOfTo_id_nat : ¬ (𝟭 ℕ).IsPullbackOfTo 0 1 5 :=
  fun h => absurd h.obj_eq (by decide)

/-- In the ordered set `ℕ` over itself, `1` is not a pullback of `0`: there is no arrow
`1 ⟶ 0`. -/
theorem not_isPullbackOfTo_id_nat_one_zero (U : ℕ) : ¬ (𝟭 ℕ).IsPullbackOfTo 1 0 U := by
  rintro ⟨_, φ, _⟩
  exact absurd (leOfHom φ) (by decide)

/-- For the category of objects over `X` with its forgetful functor, `ξ` is a pullback of `η` to
`U` exactly when the source of `ξ` is `U` and there is an arrow `ξ ⟶ η` over `X`. -/
theorem isPullbackOfTo_over_iff {X : C} (ξ η : Over X) (U : C) :
    (Over.forget X).IsPullbackOfTo ξ η U ↔ ξ.left = U ∧ Nonempty (ξ ⟶ η) := by
  rw [isPullbackOfTo_iff_isCartesianMorphism]
  refine and_congr Iff.rfl ⟨fun ⟨φ, _⟩ => ⟨φ⟩, fun ⟨φ⟩ => ⟨φ, fun ζ ψ h hh => ?_⟩⟩
  change ζ.left ⟶ ξ.left at h
  have hh' : h ≫ φ.left = ψ.left := hh
  refine ⟨Over.homMk h ?_, ⟨rfl, ?_⟩, fun θ hθ => ?_⟩
  · simpa using congrArg (fun k => k ≫ η.hom) hh'
  · ext
    simpa using hh'
  · ext
    exact hθ.1

/-- The pullback of an object `g : Y ⟶ X` over `X` to `U` along `f : U ⟶ Y` is the composite
`f ≫ g`. -/
theorem isPullbackOfTo_over_mk {X Y U : C} (g : Y ⟶ X) (f : U ⟶ Y) :
    (Over.forget X).IsPullbackOfTo (Over.mk (f ≫ g)) (Over.mk g) U :=
  (isPullbackOfTo_over_iff _ _ _).2 ⟨rfl, ⟨Over.homMk f⟩⟩

/-- Over the one-point category, the pullbacks of `η` are the objects isomorphic to `η`. -/
theorem isPullbackOfTo_star_iff (ξ η : F) (U : Discrete PUnit) :
    (Functor.star F).IsPullbackOfTo ξ η U ↔ Nonempty (ξ ≅ η) := by
  constructor
  · rintro ⟨f, φ, hφ⟩
    have := IsStronglyCartesian.isIso_of_base_isIso (Functor.star F) f φ
    exact ⟨asIso φ⟩
  · rintro ⟨e⟩
    rw [Subsingleton.elim U ((Functor.star F).obj ξ)]
    exact isPullbackOfTo_of_iso _ e

/-- Over the one-point category, the two-point set is not a pullback of the one-point set,
although it maps to it. -/
theorem not_isPullbackOfTo_star_bool (U : Discrete PUnit) :
    ¬ (Functor.star Type).IsPullbackOfTo Bool PUnit U := by
  rw [isPullbackOfTo_star_iff]
  rintro ⟨e⟩
  exact absurd (Fintype.card_congr e.toEquiv) (by decide)

/-- In the cospan `left ⟶ one ⟵ right` over `0 ≤ 2 ≥ 1`, the object `right` is not a pullback
of `one`: the arrow `left ⟶ one` does not factor through `right`. -/
theorem not_isPullbackOfTo_cospanOverNat (U : ℕ) :
    ¬ cospanOverNat.IsPullbackOfTo WalkingCospan.right WalkingCospan.one U := by
  rintro ⟨f, φ, hφ⟩
  exact not_isStronglyCartesian_cospanOverNat f φ hφ

end CategoryTheory.Functor
