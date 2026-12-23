import Canon.CategoryTheory.Limits.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

universe v u

namespace CategoryTheory

open Limits

variable (C : Type u) [Category.{v} C] [HasPullbacks C]

/-- An *internal category* (category object) in a category `C` with pullbacks: an object of
objects `obj` and an object of morphisms `mor` of `C`, source and target maps
`src tgt : mor ⟶ obj`, an identity map `ident : obj ⟶ mor` and a composition map
`comp : pullback tgt src ⟶ mor` defined on the object `mor ×_obj mor` of composable pairs
`(f, g)` with `tgt f = src g`, such that identities have source and target their object, the
composite of `(f, g)` has source `src f` and target `tgt g`, identities are units for
composition, and composition is associative, all as equalities of morphisms of `C`. Composition
is in diagrammatic order: `comp` sends `(f, g)` to `f ≫ g`.

Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Example 6.4.9.
See more: Calaque–Scheimbauer, A note on the (∞,n)-category of cobordisms, Definition 1.29.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition B.1.8.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Example 6.4.9.
Catalogue: ht-def-internal-category. -/
structure InternalCategory where
  /-- The object of objects. -/
  obj : C
  /-- The object of morphisms. -/
  mor : C
  /-- The source (domain) map. -/
  src : mor ⟶ obj
  /-- The target (codomain) map. -/
  tgt : mor ⟶ obj
  /-- The identity map, sending an object to its identity morphism. -/
  ident : obj ⟶ mor
  /-- Composition of composable pairs `(f, g)`, `tgt f = src g`, to `f ≫ g`. -/
  comp : pullback tgt src ⟶ mor
  /-- The identity of `x` has source `x`. -/
  ident_src : ident ≫ src = 𝟙 obj
  /-- The identity of `x` has target `x`. -/
  ident_tgt : ident ≫ tgt = 𝟙 obj
  /-- The composite `f ≫ g` has source `src f`. -/
  comp_src : comp ≫ src = pullback.fst tgt src ≫ src
  /-- The composite `f ≫ g` has target `tgt g`. -/
  comp_tgt : comp ≫ tgt = pullback.snd tgt src ≫ tgt
  /-- Left unit law: `𝟙 (src f) ≫ f = f`. -/
  id_comp : pullback.lift (src ≫ ident) (𝟙 mor)
      (by simp only [Category.assoc, ident_tgt, Category.comp_id, Category.id_comp]) ≫ comp = 𝟙 mor
  /-- Right unit law: `f ≫ 𝟙 (tgt f) = f`. -/
  comp_id : pullback.lift (𝟙 mor) (tgt ≫ ident)
      (by simp only [Category.assoc, ident_src, Category.comp_id, Category.id_comp]) ≫ comp = 𝟙 mor
  /-- Associativity: `(f ≫ g) ≫ h = f ≫ (g ≫ h)` on composable triples `((f, g), h)`. -/
  assoc : pullback.lift (pullback.fst (pullback.snd tgt src ≫ tgt) src ≫ comp)
      (pullback.snd (pullback.snd tgt src ≫ tgt) src)
      (by simp only [Category.assoc, comp_tgt]; exact pullback.condition) ≫ comp =
    pullback.lift (pullback.fst (pullback.snd tgt src ≫ tgt) src ≫ pullback.fst tgt src)
      (pullback.lift (pullback.fst (pullback.snd tgt src ≫ tgt) src ≫ pullback.snd tgt src)
        (pullback.snd (pullback.snd tgt src ≫ tgt) src)
        (by simp only [Category.assoc]; exact pullback.condition) ≫ comp)
      (by simp only [Category.assoc, comp_src, pullback.lift_fst_assoc]
          rw [pullback.condition]) ≫ comp

end CategoryTheory
