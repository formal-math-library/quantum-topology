import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Coreflections in triangulated categories

Let `E ⊣ G` be an adjunction of triangulated categories with `E` triangulated and `G` fully
faithful. The unit of an object `K` fits into a triangle `X ⟶ K ⟶ G E K ⟶ X[1]`, and `X` is the
universal object over `K` among those that `E` kills. So the objects killed by `E` form a
coreflective subcategory.

## Main definitions

* `ComplementaryLemmas.LocalCohomology.IsCoreflection`: the universal object over `K` in a full
  subcategory.

## Main results

* `ComplementaryLemmas.LocalCohomology.isLeftAdjoint_ι`: a full subcategory in which every object has a
  universal object over it is coreflective.
* `ComplementaryLemmas.LocalCohomology.exists_triangle_of_adjunction`: the triangle of the unit.
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated

namespace ComplementaryLemmas.LocalCohomology

section Category

variable {C : Type u} [Category.{v} C] {P : ObjectProperty C}

/-- A map `p : X ⟶ K` from an object of a full subcategory is universal among all such maps. -/
structure IsCoreflection (P : ObjectProperty C) {X K : C} (p : X ⟶ K) : Prop where
  prop : P X
  bijective (T : C) (hT : P T) : Function.Bijective fun g : T ⟶ X => g ≫ p

/-- A full subcategory is coreflective if every object has a universal object over it. -/
theorem isLeftAdjoint_ι (h : ∀ K : C, ∃ (X : C) (p : X ⟶ K), IsCoreflection P p) :
    P.ι.IsLeftAdjoint := by
  choose X p hp using h
  let e (T : P.FullSubcategory) (K : C) : (T ⟶ ⟨X K, (hp K).prop⟩) ≃ (P.ι.obj T ⟶ K) :=
    (P.fullyFaithfulι.homEquiv).trans (Equiv.ofBijective _ ((hp K).bijective T.obj T.property))
  exact (Adjunction.adjunctionOfEquivRight (fun T K => (e T K).symm) fun T' T K f g => by
    apply (e T' K).injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨g, rfl⟩ := (e T K).surjective g
    rw [Equiv.symm_apply_apply]
    simp [e, Functor.FullyFaithful.homEquiv]).isLeftAdjoint

/-- Two universal objects over the same object are isomorphic over it. -/
theorem IsCoreflection.exists_iso {X X' K : C} {p : X ⟶ K} {p' : X' ⟶ K} (h : IsCoreflection P p)
    (h' : IsCoreflection P p') : ∃ e : X ≅ X', e.hom ≫ p' = p := by
  obtain ⟨a, ha⟩ := (h'.bijective X h.prop).surjective p
  obtain ⟨b, hb⟩ := (h.bijective X' h'.prop).surjective p'
  dsimp only at ha hb
  refine ⟨⟨a, b, (h.bijective X h.prop).injective ?_, (h'.bijective X' h'.prop).injective ?_⟩, ha⟩
  · simp [hb, ha]
  · simp [hb, ha]

/-- The counit of a right adjoint of the inclusion is the universal map. -/
theorem isCoreflection_counit {F : C ⥤ P.FullSubcategory} (adj : P.ι ⊣ F) (K : C) :
    IsCoreflection P (adj.counit.app K) where
  prop := (F.obj K).property
  bijective T hT := by
    have h := ((adj.homEquiv ⟨T, hT⟩ K).symm.bijective).comp
      ((P.fullyFaithfulι.homEquiv (X := ⟨T, hT⟩) (Y := F.obj K)).symm.bijective)
    have h' : (fun g : T ⟶ (F.obj K).obj => g ≫ adj.counit.app K) =
        (adj.homEquiv ⟨T, hT⟩ K).symm ∘
          (P.fullyFaithfulι.homEquiv (X := ⟨T, hT⟩) (Y := F.obj K)).symm := by
      funext g
      exact (adj.homEquiv_counit ⟨T, hT⟩ K _).symm
    exact h' ▸ h

end Category

section Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {E : C ⥤ D} {G : D ⥤ C} (adj : E ⊣ G) [E.CommShift ℤ] [E.IsTriangulated]

include adj

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [E.IsTriangulated] [HasShift C ℤ] [HasShift D ℤ] [E.CommShift ℤ] in
/-- Nothing killed by `E` maps to a value of `G`. -/
theorem eq_of_isZero {T : C} (hT : IsZero (E.obj T)) {Y : D} (f g : T ⟶ G.obj Y) : f = g :=
  (adj.homEquiv T Y).symm.injective (hT.eq_of_src _ _)

variable [G.Full] [G.Faithful]

/-- The unit `K ⟶ G E K` fits into a triangle whose first object is the universal object over `K`
among those killed by `E`. -/
theorem exists_triangle_of_adjunction (K : C) :
    ∃ (X : C) (p : X ⟶ K) (δ : G.obj (E.obj K) ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk p (adj.unit.app K) δ ∈ distTriang C ∧
        IsCoreflection (fun T => IsZero (E.obj T)) p := by
  obtain ⟨X, p, δ, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app K)
  refine ⟨X, p, δ, hT, ?_, fun T hT' => ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · have h := E.map_distinguished _ hT
    have : IsIso (E.map (adj.unit.app K)) := inferInstance
    exact (Triangle.isZero₁_iff_isIso₂ _ h).2 this
  · have h0 : (a - b) ≫ p = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact hab
    have h1 : (a - b)⟦(1 : ℤ)⟧' ≫ p⟦(1 : ℤ)⟧' = 0 := by
      rw [← Functor.map_comp, h0, Functor.map_zero]
    obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₁ _ hT _ h1
    have hT1 : IsZero (E.obj (T⟦(1 : ℤ)⟧)) :=
      ((shiftFunctor D (1 : ℤ)).map_isZero hT').of_iso ((E.commShiftIso (1 : ℤ)).app T)
    have hc0 : c = 0 := eq_of_isZero adj hT1 _ _
    rw [hc0, zero_comp] at hc
    rw [← sub_eq_zero]
    exact (shiftFunctor C (1 : ℤ)).map_injective (hc.trans (Functor.map_zero _ _ _).symm)
  · obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ hT b (eq_of_isZero adj hT' _ _)
    exact ⟨c, hc.symm⟩

/-- If `Q` is closed under the first objects of triangles and under `G E`, universal objects in `Q`
give universal objects among those in `Q` that `E` kills. -/
theorem IsCoreflection.exists_inf {Q : ObjectProperty C} {Y K : C} {q : Y ⟶ K}
    (hq : IsCoreflection Q q)
    (h₁ : ∀ T ∈ distTriang C, Q T.obj₂ → Q T.obj₃ → Q T.obj₁)
    (h₂ : ∀ X, Q X → Q (G.obj (E.obj X))) :
    ∃ (X : C) (p : X ⟶ Y), IsCoreflection (fun T => IsZero (E.obj T)) p ∧
      IsCoreflection (fun T => IsZero (E.obj T) ∧ Q T) (p ≫ q) := by
  obtain ⟨X, p, δ, hT, hp⟩ := exists_triangle_of_adjunction adj Y
  refine ⟨X, p, hp, ⟨hp.prop, h₁ _ hT hq.prop (h₂ _ hq.prop)⟩, fun T hT' => ?_⟩
  have := (hq.bijective T hT'.2).comp (hp.bijective T hT'.1)
  simpa [Function.comp_def] using this

end Triangulated

end ComplementaryLemmas.LocalCohomology
