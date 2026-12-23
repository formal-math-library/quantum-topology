import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Supported
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Predicates that descend to small subdiagrams

A predicate on the elements of a functor of diagrams of simplicial sets is *supported* when maps
keep it and, where it holds at the image of an element of a countable diagram, it holds already at
a countable stage in between.  Such predicates are closed under conjunctions, equations between
natural families, pullbacks along them and existential quantifiers over countably supported
functors.  So a statement built in this way from supported ones holds at a subdiagram onto which
countable diagrams retract as soon as it holds in the whole diagram.

## Main definitions

* `CobordismLurie.AnyUniverse.IsSupportedPred P`

## Main results

* `CobordismLurie.AnyUniverse.IsSupportedPred.exists_`: existential quantifiers.
* `CobordismLurie.AnyUniverse.IsSupportedPred.of_incl`: descent to retracting subdiagrams.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie.AnyUniverse

variable {D : Type} [SmallCategory D] {F G H : (D ⥤ SSet.{u}) ⥤ Type u}

/-- **A supported predicate**: maps keep it, and it holds at the image of an element of a
countable diagram only if it holds at the image in a countable stage. -/
structure IsSupportedPred (P : ∀ X, F.obj X → Prop) : Prop where
  /-- Maps keep the predicate. -/
  map : ∀ {X X' : (D ⥤ SSet.{u})} (f : X ⟶ X') {a : F.obj X}, P X a →
    P X' (F.map f a)
  /-- The predicate holds at the image in a countable stage. -/
  exists_stage : ∀ {W X : (D ⥤ SSet.{u})} (f : W ⟶ X), IsCountableDiagram W →
    ∀ a : F.obj W, P X (F.map f a) →
      ∃ W', ∃ (g : W ⟶ W') (f' : W' ⟶ X),
        IsCountableDiagram W' ∧ g ≫ f' = f ∧ P W' (F.map g a)

namespace IsSupportedPred

variable {P Q : ∀ X, F.obj X → Prop}

/-- Conjunctions of supported predicates are supported. -/
theorem and (hP : IsSupportedPred P) (hQ : IsSupportedPred Q) :
    IsSupportedPred fun X a ↦ P X a ∧ Q X a where
  map f _ h := ⟨hP.map f h.1, hQ.map f h.2⟩
  exists_stage f hW a h := by
    obtain ⟨W', g, f', hW', hg, hP'⟩ := hP.exists_stage f hW a h.1
    obtain ⟨W'', g', f'', hW'', hg', hQ'⟩ := hQ.exists_stage f' hW' (F.map g a) (by
      rw [← Functor.map_comp_apply, hg]
      exact h.2)
    refine ⟨W'', g ≫ g', f'', hW'', by rw [Category.assoc, hg', hg], ?_⟩
    rw [Functor.map_comp_apply]
    exact ⟨hP.map g' hP', hQ'⟩

/-- A supported predicate at a natural family is supported. -/
theorem comap {R : ∀ X, G.obj X → Prop} (hR : IsSupportedPred R) (u : ∀ X, F.obj X → G.obj X)
    (hu : ∀ {X X' : (D ⥤ SSet.{u})} (f : X ⟶ X') (a : F.obj X),
      u X' (F.map f a) = G.map f (u X a)) :
    IsSupportedPred fun X a ↦ R X (u X a) where
  map f a h := by
    rw [hu]
    exact hR.map f h
  exists_stage f hW a h := by
    rw [hu] at h
    obtain ⟨W', g, f', hW', hg, hR'⟩ := hR.exists_stage f hW _ h
    refine ⟨W', g, f', hW', hg, ?_⟩
    rw [hu]
    exact hR'

/-- Equations between natural families in a countably supported functor are supported. -/
theorem eq (hG : IsCountablySupported G) (u v : ∀ X, F.obj X → G.obj X)
    (hu : ∀ {X X' : (D ⥤ SSet.{u})} (f : X ⟶ X') (a : F.obj X),
      u X' (F.map f a) = G.map f (u X a))
    (hv : ∀ {X X' : (D ⥤ SSet.{u})} (f : X ⟶ X') (a : F.obj X),
      v X' (F.map f a) = G.map f (v X a)) :
    IsSupportedPred fun X a ↦ u X a = v X a where
  map f a h := by rw [hu, hv, h]
  exists_stage f hW a h := by
    rw [hu, hv] at h
    obtain ⟨W', g, f', hW', hg, h'⟩ := hG.exists_map_eq f hW _ _ h
    exact ⟨W', g, f', hW', hg, by rw [hu, hv, h']⟩

/-- **Existential quantifiers over countably supported functors** keep predicates supported. -/
theorem exists_ (hH : IsCountablySupported H) (R : ∀ X, F.obj X → H.obj X → Prop)
    (hR : IsSupportedPred (F := FunctorToTypes.prod F H) fun X p ↦ R X p.1 p.2) :
    IsSupportedPred fun X a ↦ ∃ b, R X a b where
  map {X X'} f a h := by
    obtain ⟨b, hb⟩ := h
    exact ⟨H.map f b, hR.map f (a := (a, b)) hb⟩
  exists_stage {W X} f hW a h := by
    obtain ⟨b, hb⟩ := h
    obtain ⟨W₁, f₁, b₁, hW₁, rfl⟩ := hH.exists_preimage X b
    obtain ⟨S, g₁, g₂, hS, rfl, rfl⟩ := exists_cover₂ hW hW₁ f f₁
    rw [Functor.map_comp_apply, Functor.map_comp_apply] at hb
    obtain ⟨W', g, f', hW', hg, h'⟩ := hR.exists_stage S.incl hS (F.map g₁ a, H.map g₂ b₁) hb
    refine ⟨W', g₁ ≫ g, f', hW', by rw [Category.assoc, hg], H.map g (H.map g₂ b₁), ?_⟩
    rw [Functor.map_comp_apply]
    exact h'

/-- **Supported predicates descend to retracting subdiagrams.** -/
theorem of_incl (hP : IsSupportedPred P) (hF : IsCountablySupported F)
    {X : (D ⥤ SSet.{u})} {Y : SubDiagram X} (hY : RetractsCountable Y)
    (y : F.obj Y.diagram) (h : P X (F.map Y.incl y)) : P Y.diagram y := by
  obtain ⟨W, g₀, b, hW, rfl⟩ := hF.exists_preimage _ y
  rw [← Functor.map_comp_apply] at h
  obtain ⟨W', g, f', hW', hg, h'⟩ := hP.exists_stage _ hW b h
  obtain ⟨r, rfl⟩ := hY.exists_retraction hW' g f' g₀ hg
  rw [Functor.map_comp_apply]
  exact hP.map r h'

end IsSupportedPred

end CobordismLurie.AnyUniverse
