import Canon.CategoryTheory.PathCategory.Presentation
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

namespace CategoryTheory.PresentationPushout

universe w u v

open Limits

variable {V : Type w} [Quiver.{w} V] (R : HomRel (Paths V))

/-- The index set `R` of the coproducts: the related pairs, a pair of objects `a b` of `Paths V`
and a pair `(f, g)` of parallel paths `a ⟶ b` with `R f g`. -/
abbrev RelPairs : Type w :=
  Σ (a b : Paths V), {p : (a ⟶ b) × (a ⟶ b) // R p.1 p.2}

/-- The category `⊔_R ∂C2`: one copy of the walking parallel pair for each related pair. -/
abbrev BoundaryCopies : Type w :=
  Σ _ : RelPairs R, WalkingParallelPair

/-- The category `⊔_R C1`: one copy of the walking arrow `Fin 2` for each related pair. -/
abbrev ArrowCopies : Type w :=
  Σ _ : RelPairs R, Fin 2

/-- The leg `⊔_R ∂C2 ⥤ ⊔_R C1`: the coproduct of the collapse functors `∂C2 ⥤ C1`. -/
def collapseLeg : Cat.of (BoundaryCopies R) ⟶ Cat.of (ArrowCopies R) :=
  (Sigma.Functor.sigma (C := fun _ : RelPairs R => WalkingParallelPair)
    (D := fun _ : RelPairs R => Fin 2) fun _ => WalkingParallelPair.collapse).toCatHom

/-- The leg `⊔_R ∂C2 ⥤ Paths V`: on the copy at `(a, b, f, g)`, the parallel pair `(f, g)`. -/
def pairLeg : Cat.of (BoundaryCopies R) ⟶ Cat.of (Paths V) :=
  (Sigma.desc fun i : RelPairs R => parallelPair i.2.2.1.1 i.2.2.1.2).toCatHom

/-- The leg `⊔_R C1 ⥤ Quotient R`: on the copy at `(a, b, f, g)`, the arrow `[f] : a ⟶ b`. -/
def arrowLeg : Cat.of (ArrowCopies R) ⟶ Cat.of (Quotient R) :=
  (Sigma.desc fun i : RelPairs R =>
    (ComposableArrows.mk₁ ((Quotient.functor R).map i.2.2.1.1) : Fin 2 ⥤ Quotient R)).toCatHom

/-- The quotient functor `Paths V ⥤ Quotient R` as a morphism of `Cat`. -/
def quotientLeg : Cat.of (Paths V) ⟶ Cat.of (Quotient R) :=
  (Quotient.functor R).toCatHom

/-- The square commutes: both ways round send the two arrows of the copy of `∂C2` at
`(a, b, f, g)` to `[f] = [g]`. -/
theorem collapseLeg_comp_arrowLeg :
    collapseLeg R ≫ arrowLeg R = pairLeg R ≫ quotientLeg R := by
  refine Cat.Hom.ext (Functor.hext (fun x => ?_) ?_)
  · rcases x with ⟨i, j⟩
    cases j <;> rfl
  · rintro ⟨i, j⟩ ⟨_, j'⟩ ⟨φ⟩
    cases φ
    · exact HEq.rfl
    · exact heq_of_eq (Quotient.sound R i.2.2.2)
    · cases j <;> exact HEq.rfl

/-- Functors out of `⊔_R C1` are determined by their composites with the collapse leg: the
collapse `∂C2 ⥤ C1` is the identity on objects and every arrow of `C1` is the image of an arrow
of `∂C2`. -/
theorem collapseLeg_cancel {D : Type u} [Category.{v} D] (F G : ArrowCopies R ⥤ D)
    (h : (collapseLeg R).toFunctor ⋙ F = (collapseLeg R).toFunctor ⋙ G) : F = G := by
  refine Functor.hext (fun x => ?_) ?_
  · rcases x with ⟨i, k⟩
    fin_cases k
    · exact Functor.congr_obj h ⟨i, .zero⟩
    · exact Functor.congr_obj h ⟨i, .one⟩
  · rintro ⟨i, k⟩ ⟨_, k'⟩ ⟨φ⟩
    fin_cases k <;> fin_cases k'
    · obtain rfl : φ = WalkingParallelPair.collapse.map (𝟙 WalkingParallelPair.zero) :=
        Subsingleton.elim _ _
      exact Functor.hcongr_hom h (Sigma.SigmaHom.mk (𝟙 WalkingParallelPair.zero) :
        (⟨i, .zero⟩ : BoundaryCopies R) ⟶ ⟨i, .zero⟩)
    · obtain rfl : φ = WalkingParallelPair.collapse.map WalkingParallelPairHom.left :=
        Subsingleton.elim _ _
      exact Functor.hcongr_hom h (Sigma.SigmaHom.mk WalkingParallelPairHom.left :
        (⟨i, .zero⟩ : BoundaryCopies R) ⟶ ⟨i, .one⟩)
    · exact absurd (leOfHom φ) (by decide)
    · obtain rfl : φ = WalkingParallelPair.collapse.map (𝟙 WalkingParallelPair.one) :=
        Subsingleton.elim _ _
      exact Functor.hcongr_hom h (Sigma.SigmaHom.mk (𝟙 WalkingParallelPair.one) :
        (⟨i, .one⟩ : BoundaryCopies R) ⟶ ⟨i, .one⟩)

/-- A cocone on the span `⊔_R C1 ⟵ ⊔_R ∂C2 ⟶ Paths V` identifies, in its leg out of `Paths V`,
the two sides of every relation. -/
theorem inr_map_eq (s : PushoutCocone (collapseLeg R) (pairLeg R)) (x y : Paths V)
    (f₁ f₂ : x ⟶ y) (hr : R f₁ f₂) : s.inr.toFunctor.map f₁ = s.inr.toFunctor.map f₂ := by
  have c := congrArg Cat.Hom.toFunctor s.condition
  let i : RelPairs R := ⟨x, y, ⟨(f₁, f₂), hr⟩⟩
  have e₁ := Functor.congr_hom c.symm (Sigma.SigmaHom.mk WalkingParallelPairHom.left :
    (⟨i, .zero⟩ : BoundaryCopies R) ⟶ ⟨i, .one⟩)
  have e₂ := Functor.congr_hom c.symm (Sigma.SigmaHom.mk WalkingParallelPairHom.right :
    (⟨i, .zero⟩ : BoundaryCopies R) ⟶ ⟨i, .one⟩)
  exact e₁.trans e₂.symm

/-- The square `⊔_R ∂C2 ⥤ Paths V` (`pairLeg`, picking out each related pair),
`⊔_R ∂C2 ⥤ ⊔_R C1` (`collapseLeg`, the coproduct of the collapse functors), closed by
`Quotient.functor R : Paths V ⥤ Quotient R` (`quotientLeg`) and `⊔_R C1 ⥤ Quotient R`
(`arrowLeg`), is a pushout square in `Cat`: the quotient category `Quotient R` is the source's
pushout `(⊔_R C1) ∪_{⊔_R ∂C2} F(G)`, for every quiver `V : Type w` and every `R : HomRel (Paths V)`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 10.1
(p. 25).
Catalogue: qt-def-presentation-of-a-category-by-generators-and-relations. -/
theorem isPushout_quotient :
    IsPushout (collapseLeg R) (pairLeg R) (arrowLeg R) (quotientLeg R) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (collapseLeg_comp_arrowLeg R)
    (fun s => Cat.Hom.ofFunctor (Quotient.lift R s.inr.toFunctor (inr_map_eq R s))) ?_ ?_ ?_)
  · intro s
    refine Cat.Hom.ext (collapseLeg_cancel R _ _ ?_)
    have w : (collapseLeg R).toFunctor ⋙ (arrowLeg R).toFunctor =
        (pairLeg R).toFunctor ⋙ Quotient.functor R :=
      congrArg Cat.Hom.toFunctor (collapseLeg_comp_arrowLeg R)
    have c : (collapseLeg R).toFunctor ⋙ s.inl.toFunctor =
        (pairLeg R).toFunctor ⋙ s.inr.toFunctor :=
      congrArg Cat.Hom.toFunctor s.condition
    calc (collapseLeg R).toFunctor ⋙ (arrowLeg R).toFunctor ⋙
          Quotient.lift R s.inr.toFunctor (inr_map_eq R s)
        = ((collapseLeg R).toFunctor ⋙ (arrowLeg R).toFunctor) ⋙
          Quotient.lift R s.inr.toFunctor (inr_map_eq R s) := rfl
      _ = (pairLeg R).toFunctor ⋙ (Quotient.functor R ⋙
          Quotient.lift R s.inr.toFunctor (inr_map_eq R s)) := by rw [w]; rfl
      _ = (pairLeg R).toFunctor ⋙ s.inr.toFunctor :=
        congrArg ((pairLeg R).toFunctor ⋙ ·)
          (Quotient.lift_spec R s.inr.toFunctor (inr_map_eq R s))
      _ = (collapseLeg R).toFunctor ⋙ s.inl.toFunctor := c.symm
  · intro s
    exact Cat.Hom.ext (Quotient.lift_spec R s.inr.toFunctor (inr_map_eq R s))
  · intro s m _ hm
    exact Cat.Hom.ext (Quotient.lift_unique R s.inr.toFunctor (inr_map_eq R s) m.toFunctor
      (congrArg Cat.Hom.toFunctor hm))

/-- The generating arrows of a presentation lie in `Type w`, the universe of the generating
objects: for generating objects `a b` of `P : Category.Presentation.{w} X`, the type `a ⟶ b` of
generating arrows is a term of `Type w` (Mathlib's `Quiver.{w}` has `Hom : V → V → Type w`).

Catalogue: qt-def-presentation-of-a-category-by-generators-and-relations. -/
theorem gen_hom_type {X : Type u} [Category.{v} X] (P : Category.Presentation.{w} X)
    (a b : P.Gen) : ∃ T : Type w, T = (a ⟶ b) :=
  ⟨_, rfl⟩

end CategoryTheory.PresentationPushout

namespace CategoryTheory.WalkingParallelPairAgreement

universe v u

open Limits

/-- Agreement of Mathlib's `WalkingParallelPair` with `∂C2`, the source's description of ∂C2:
it has
exactly two objects, exactly two morphisms from `zero` to `one`, none from `one` to `zero`, and
the only endomorphism of an object is its identity. So `zero ≠ one`, and the two morphisms
`zero ⟶ one` are its only non-identity morphisms.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 10.1,
prose (p. 25).
Catalogue: qt-def-walking-parallel-pair. -/
theorem walkingParallelPair_card_agreement :
    Fintype.card WalkingParallelPair = 2 ∧
      Fintype.card (WalkingParallelPair.zero ⟶ WalkingParallelPair.one) = 2 ∧
      IsEmpty (WalkingParallelPair.one ⟶ WalkingParallelPair.zero) ∧
      (∀ (j : WalkingParallelPair) (f : j ⟶ j), f = 𝟙 j) := by
  refine ⟨by decide, by decide, ⟨fun f => by cases f⟩, fun j f => ?_⟩
  cases f
  rfl

/-- Agreement of Mathlib's `WalkingParallelPair` with `∂C2`, the source's description of maps
out of ∂C2: for every pair of parallel morphisms `f g : X ⟶ Y` of a
category `C` there is exactly one functor `∂C2 ⥤ C` sending `zero` to `X`, `one` to `Y`, `left`
to `f` and `right` to `g` (the maps are compared along the equalities of objects). The functor
is Mathlib's `parallelPair f g`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 10.1,
prose (p. 25).
Catalogue: qt-def-walking-parallel-pair. -/
theorem walkingParallelPair_functor_agreement {C : Type u} [Category.{v} C] {X Y : C}
    (f g : X ⟶ Y) :
    ∃! F : WalkingParallelPair ⥤ C, ∃ (h₀ : F.obj .zero = X) (h₁ : F.obj .one = Y),
      F.map WalkingParallelPairHom.left = eqToHom h₀ ≫ f ≫ eqToHom h₁.symm ∧
      F.map WalkingParallelPairHom.right = eqToHom h₀ ≫ g ≫ eqToHom h₁.symm := by
  refine ⟨parallelPair f g, ⟨rfl, rfl, by simp, by simp⟩, ?_⟩
  rintro F ⟨h₀, h₁, hl, hr⟩
  refine Functor.ext (fun j => ?_) (fun j j' φ => ?_)
  · cases j
    exacts [h₀, h₁]
  · cases φ
    · simp [hl]
    · simp [hr]
    · simp

/-- Agreement of the collapse map with the source, the source's collapse sentence: a functor
`∂C2 ⥤ C1` (with `C1` the category `Fin 2`) is the identity on objects, `zero ↦ 0` and `one ↦ 1`,
exactly when it is the module's `WalkingParallelPair.collapse`, and the collapse functor sends
the two distinct morphisms `left ≠ right` to the same arrow `0 ⟶ 1`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 10.1,
prose (p. 25, as the module cites).
Catalogue: qt-def-walking-parallel-pair. -/
theorem walkingParallelPair_collapse_agreement :
    (∀ F : WalkingParallelPair ⥤ Fin 2,
      F.obj .zero = 0 ∧ F.obj .one = 1 ↔ F = WalkingParallelPair.collapse) ∧
      WalkingParallelPairHom.left ≠ WalkingParallelPairHom.right ∧
      WalkingParallelPair.collapse.map WalkingParallelPairHom.left =
        WalkingParallelPair.collapse.map WalkingParallelPairHom.right := by
  refine ⟨fun F => ⟨fun ⟨h₀, h₁⟩ => ?_, fun h => ?_⟩, by decide, Subsingleton.elim _ _⟩
  · refine Functor.ext (fun j => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    cases j
    exacts [h₀, h₁]
  · subst h
    exact ⟨rfl, rfl⟩

end CategoryTheory.WalkingParallelPairAgreement

namespace CategoryTheory.PresentationSanity

universe w u v

open Limits

/-- The tautological presentation `F U(X) → X` of a small category `X`: all objects and all arrows
of `X` generate, and two paths are related when they compose to the same arrow of `X`. -/
def tautological (X : Type u) [SmallCategory X] : Category.Presentation.{u} X where
  Gen := X
  rel := pathsHomRel X
  equiv := (quotientPathsEquiv X).symm

/-- The relations of the tautological presentation are the composition table of `X`. -/
theorem tautological_rel_iff (X : Type u) [SmallCategory X] {a b : Paths X} (p q : a ⟶ b) :
    (tautological X).rel p q ↔ (pathComposition X).map p = (pathComposition X).map q :=
  Iff.rfl

/-- Instance of the source: the tautological presentation of the walking parallel pair `∂C2`. -/
def walkingParallelPairPresentation : Category.Presentation.{0} WalkingParallelPair :=
  tautological WalkingParallelPair

/-- In the tautological presentation of `∂C2` the two generating arrows `left` and `right` stay
apart: no relation identifies them. -/
theorem walkingParallelPairPresentation_left_ne_right :
    ¬ walkingParallelPairPresentation.rel
      ((Paths.of WalkingParallelPair).map WalkingParallelPairHom.left)
      ((Paths.of WalkingParallelPair).map WalkingParallelPairHom.right) := by
  intro h
  have h' : composePath (Quiver.Hom.toPath (V := WalkingParallelPair) WalkingParallelPairHom.left) =
      composePath (Quiver.Hom.toPath (V := WalkingParallelPair) WalkingParallelPairHom.right) :=
    (tautological_rel_iff WalkingParallelPair _ _).1 h
  rw [composePath_toPath, composePath_toPath] at h'
  cases h'

/-- A presentation without generating objects presents only the empty category. -/
theorem isEmpty_of_isEmpty_gen {X : Type u} [Category.{v} X] (P : Category.Presentation.{w} X)
    [h : IsEmpty P.Gen] : IsEmpty X :=
  ⟨fun x => h.false (P.equiv.functor.obj x).as⟩

/-- A category with a presentation at level `w` is essentially `w`-small. -/
theorem essentiallySmall_of_presentation {X : Type u} [Category.{v} X]
    (P : Category.Presentation.{w} X) : EssentiallySmall.{w} X :=
  ⟨⟨Quotient P.rel, inferInstance, ⟨P.equiv⟩⟩⟩

/-- A presentation is carried along an equivalence of categories: being presented by `(G, R)` is
invariant under equivalence. -/
def ofEquivalence {X : Type u} [Category.{v} X] {Y : Type u} [Category.{v} Y]
    (P : Category.Presentation.{w} X) (e : Y ≌ X) : Category.Presentation.{w} Y where
  Gen := P.Gen
  rel := P.rel
  equiv := e.trans P.equiv

/-- A category presented with at most one generating object is connected: any two of its objects
are isomorphic. -/
theorem nonempty_iso_of_subsingleton_gen {X : Type u} [Category.{v} X]
    (P : Category.Presentation.{w} X) [h : Subsingleton P.Gen] (x y : X) : Nonempty (x ≅ y) := by
  have hxy : P.equiv.functor.obj x = P.equiv.functor.obj y := by
    have has : (P.equiv.functor.obj x).as = (P.equiv.functor.obj y).as := h.elim _ _
    cases hx : P.equiv.functor.obj x
    cases hy : P.equiv.functor.obj y
    rw [hx, hy] at has
    exact congrArg _ has
  exact ⟨P.equiv.functor.preimageIso (eqToIso hxy)⟩

/-- Non-instance: the discrete category on two objects has no presentation with a single
generating object. -/
theorem not_presentation_discrete_bool :
    ¬ ∃ P : Category.Presentation.{0} (Discrete Bool), Subsingleton P.Gen := by
  rintro ⟨P, hP⟩
  obtain ⟨e⟩ := nonempty_iso_of_subsingleton_gen P (Discrete.mk true) (Discrete.mk false)
  exact absurd (Discrete.eq_of_hom e.hom) (by decide)

/-- The one-object category of the group `ℤ/2` has a presentation, although its non-identity arrow
is an involution, which no free category has: relations are needed. -/
theorem presentation_involution :
    Nonempty (Category.Presentation.{0} (SingleObj (Multiplicative (ZMod 2)))) :=
  ⟨tautological _⟩

/-- The collapse `∂C2 → C1` fixes the object `1`. -/
theorem collapse_obj_one : WalkingParallelPair.collapse.obj .one = 1 :=
  rfl

end CategoryTheory.PresentationSanity
