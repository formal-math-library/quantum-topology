/-
Tests for conservative maps.
-/
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Tests for conservative maps

On nerves of categories a map is conservative exactly when the functor reflects isomorphisms;
between quasicategories, exactly when it reflects the morphisms that are isomorphisms of the
homotopy categories.  Identities, composites and all maps out of Kan complexes are conservative.
The map from the nerve of `{0 < 1}` to a point, the map from it to the groupoid of two
isomorphic objects, and the map from the nerve of the monoid of natural numbers to a point are
not conservative: the first forgets an arrow between different objects, the second makes an
arrow invertible without making it an identity, the third forgets a loop.
-/

namespace InfinityCat

namespace ConservativeSanity

universe v u

open CategoryTheory SSet Simplicial EquivalenceSanity

variable {X Y Z : SSet.{u}}

/-- The identity is conservative. -/
theorem isConservative_id (X : SSet.{u}) : IsConservative (𝟙 X) := fun _ _ _ he =>
  isInvertibleEdge_of_edge_eq rfl he

/-- Composites of conservative maps are conservative. -/
theorem isConservative_comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsConservative F)
    (hG : IsConservative G) : IsConservative (F ≫ G) := fun _ _ e he =>
  hF e (hG (e.map F) (isInvertibleEdge_of_edge_eq rfl he))

/-- Every map out of a Kan complex is conservative. -/
theorem isConservative_of_kanComplex [KanComplex X] (F : X ⟶ Y) : IsConservative F :=
  fun _ _ e _ => isInvertibleEdge_of_kanComplex e

/-- Between quasicategories a map is conservative exactly when a morphism whose image is an
isomorphism of the homotopy category of the target is an isomorphism of the homotopy category
of the source. -/
theorem isConservative_iff_homMk [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y) :
    IsConservative F ↔ ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y),
      IsIso (Truncated.HomotopyCategory.homMk (e.map F).toTruncated) →
        IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  constructor
  · intro h x y e he
    obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := h e <| by
      obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _ he
      exact isInvertibleEdge_of_invStruct I
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (SSet.isInvertibleEdge_of_left_right e σ τ)
  · intro h x y e he
    obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := he
    obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _ <| h e <|
      (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (SSet.isInvertibleEdge_of_left_right _ σ τ)
    exact isInvertibleEdge_of_invStruct I

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The nerve of a functor sends the edge of a morphism to the edge of its image. -/
theorem edgeMk_map_edge (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    ((nerve.edgeMk f).map (nerveMap F)).edge = (nerve.edgeMk (F.map f)).edge :=
  nerveMap_app_mk₁ F f

/-- The nerve of a functor is conservative exactly when the functor reflects isomorphisms. -/
theorem isConservative_nerveMap_iff (F : C ⥤ D) :
    IsConservative (nerveMap F) ↔ F.ReflectsIsomorphisms := by
  constructor
  · intro h
    exact ⟨fun {x y} f hf => (isInvertibleEdge_nerve_iff f).1 <| h _ <|
      isInvertibleEdge_of_edge_eq (edgeMk_map_edge F f).symm
        ((isInvertibleEdge_nerve_iff _).2 hf)⟩
  · intro h x y e he
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have : IsIso (F.map f) :=
      (isInvertibleEdge_nerve_iff _).1 (isInvertibleEdge_of_edge_eq (edgeMk_map_edge F f) he)
    exact (isInvertibleEdge_nerve_iff f).2 (isIso_of_reflects_iso f F)

end Nerve

/-- Example: the nerve of an equivalence of categories is conservative. -/
theorem isConservative_nerveMap_equivalence {C D : Type u} [Category.{v} C] [Category.{v} D]
    (e : C ≌ D) : IsConservative (nerveMap e.functor) :=
  (isConservative_nerveMap_iff _).2 inferInstance

/-- Non-example: the map from the nerve of `{0 < 1}` to a point forgets an arrow between
different objects and is not conservative. -/
theorem not_isConservative_interval_point :
    ¬ IsConservative (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 1))) := fun h =>
  not_isInvertibleEdge_zero_one <| h _ <|
    isInvertibleEdge_of_edge_eq (edgeMk_map_edge _ _).symm
      ((isInvertibleEdge_nerve_iff _).2 (inferInstanceAs (IsIso (𝟙 (0 : Fin 1)))))

/-- The functor from `{0 < 1}` to the groupoid of two uniquely isomorphic objects that is
injective on objects. -/
def toWalkingIso : Fin 2 ⥤ Codiscrete (Fin 2) where
  obj i := ⟨i⟩
  map _ := ⟨⟩

/-- Non-example: the map to the groupoid of two isomorphic objects makes the arrow invertible,
and not an identity, and is not conservative. -/
theorem not_isConservative_toWalkingIso : ¬ IsConservative (nerveMap toWalkingIso) := fun h =>
  not_isInvertibleEdge_zero_one <| h _ <|
    isInvertibleEdge_of_edge_eq (edgeMk_map_edge _ _).symm
      ((isInvertibleEdge_nerve_iff _).2 (Codiscrete.iso (Codiscrete.mk 0) (Codiscrete.mk 1)).isIso_hom)

/-- The monoid of natural numbers as a category with one object. -/
abbrev NatLoop : Type := SingleObj (Multiplicative ℕ)

/-- The loop `1` of the monoid of natural numbers is not invertible. -/
theorem not_isIso_loop :
    ¬ IsIso (show (SingleObj.star (Multiplicative ℕ) : NatLoop) ⟶ SingleObj.star _ from
      Multiplicative.ofAdd 1) := by
  rintro ⟨g, -, hg⟩
  have h : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℕ) * (show Multiplicative ℕ from g)) =
      0 := congrArg Multiplicative.toAdd hg
  rw [toAdd_mul, toAdd_ofAdd] at h
  omega

/-- Non-example: the map from the monoid of natural numbers to a point forgets a loop and is
not conservative. -/
theorem not_isConservative_monoid_point :
    ¬ IsConservative (nerveMap ((Functor.const NatLoop).obj (0 : Fin 1))) := fun h =>
  not_isIso_loop <| (isInvertibleEdge_nerve_iff _).1 <| h _ <|
    isInvertibleEdge_of_edge_eq (edgeMk_map_edge _ _).symm
      ((isInvertibleEdge_nerve_iff _).2 (inferInstanceAs (IsIso (𝟙 (0 : Fin 1)))))

end ConservativeSanity

end InfinityCat
