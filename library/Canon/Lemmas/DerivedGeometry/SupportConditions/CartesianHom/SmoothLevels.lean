/-
The levels of a smooth point as a diagram of smooth dg points.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelLift
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.CechLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSection
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.NerveValues
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The levels of a smooth point as smooth dg points

Over the nonempty finite sets and their injective maps the levels of a smooth point form a
diagram of smooth dg points, whose components of algebras are the levels.

## Main definitions and results

* `DerivedGeometry.tuplePower.InjectiveIndex`: nonempty finite sets and injective maps, with
  `pointIndex` and `pointIndexHom`.
* `DerivedGeometry.Prestack.exists_smoothLevels`: the diagram of smooth dg points.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial IsInvertibleEdge AreNaturallyEquivalent nerveValues altSlice)
open InfinityCat.NerveEdge

noncomputable section

namespace DerivedGeometry

namespace tuplePower

/-- The injective maps of nonempty finite sets. -/
def injectiveMaps : MorphismProperty SmallIndex.{u} :=
  fun _ _ φ => Function.Injective (AsSmall.down.map φ).hom

instance : (injectiveMaps.{u}).IsMultiplicative where
  id_mem _ := fun _ _ h => h
  comp_mem _ _ hφ hψ := hψ.comp hφ

/-- Nonempty finite sets and their injective maps. -/
abbrev InjectiveIndex : Type (u + 1) :=
  WideSubcategory injectiveMaps.{u}

/-- A nonempty finite set as an index. -/
abbrev pointIndex (S : FintypeCat.{0}) [h : Nonempty S] : InjectiveIndex.{u} :=
  ⟨AsSmall.up.obj ⟨S, h⟩⟩

/-- An injection as a map of indices. -/
abbrev pointIndexHom {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (φ : S ⟶ T)
    (hφ : Function.Injective φ) : pointIndex.{u} S ⟶ pointIndex T :=
  ⟨AsSmall.up.map (ObjectProperty.homMk φ), hφ⟩

/-- Composition of injections is composition of the maps of indices. -/
theorem pointIndexHom_comp {S T R : FintypeCat.{0}} [Nonempty S] [Nonempty T] [Nonempty R]
    (φ : S ⟶ T) (ψ : T ⟶ R) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (h : Function.Injective (φ ≫ ψ)) :
    pointIndexHom.{u} (φ ≫ ψ) h = pointIndexHom φ hφ ≫ pointIndexHom ψ hψ :=
  rfl

variable {C : Type (u + 1)} [Category.{u} C] {A U Y : SSet.{u + 1}} {f : U ⟶ Y} (q : Y ⟶ A)
  (F : A ⟶ nerve C) {c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌}
  (hc : ∀ S, IsStronglyInitial (c S)) (L : nerve SmallIndex.{u} ⟶ Y)

/-- The values of the diagram of initial tuples are the levels. -/
theorem nonempty_iso_levelFunctor_nerveValues
    (hL : ∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
      ((image f).app (op (AsSmall.down.obj S).1)).app _ (c (AsSmall.down.obj S)))
    (hl : ∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
      ∃ l : Edge (c (AsSmall.down.obj S)) (((tuplePower f).map
          (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))),
        L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
          ((image f).app (op (AsSmall.down.obj S).1)).app _ l.edge) :
    Nonempty (AsSmall.down ⋙ levelFunctor q F hc ≅ nerveValues (L ≫ q ≫ F)) := by
  refine ⟨NatIso.ofComponents
    (fun S => eqToIso (congrArg (fun y => obj (F.app _ (q.app _ y))) (hL S).symm))
    fun {S T} φ => ?_⟩
  obtain ⟨l, hl⟩ := hl φ
  have key : ∀ {A B A' B' : C} (g : A' ⟶ B') (p p' : A = A') (r : B' = B) (r' : B = B'),
      (eqToHom p ≫ g ≫ eqToHom r) ≫ eqToHom r' = eqToHom p' ≫ g := by
    intro A B A' B' g p p' r r'
    subst p r
    simp
  exact (congrArg (· ≫ eqToHom (congrArg (fun y => obj (F.app _ (q.app _ y))) (hL T).symm))
    (levelFunctor_map_levelSection q F hc L hL φ l hl)).trans
      (key _ _ (congrArg (fun y => obj (F.app _ (q.app _ y))) (hL S).symm) _ _)

end tuplePower

namespace Prestack

open tuplePower (Index InjectiveIndex SmallIndex injectiveMaps pointIndex pointIndexHom)

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- The animated algebra of a smooth dg point is that of its point. -/
theorem smoothPoints_point_proj :
    ((smoothPoints Y).ι ≫ dgPoints.point Y) ≫ Y.proj = smoothPoints.algebra Y ≫ toAnimated k := by
  ext m x
  exact x.1.2

variable {y₀ : Y.points _⦋0⦌}
  {c : ∀ S : Index, ((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj
    (op S.1)) _⦋0⦌} (hc : ∀ S, IsStronglyInitial (c S))

/-- Levels with the edge equation of initial tuples are presented by smooth dg points on the
injective maps, their algebras having the levels as `π₀`. -/
theorem exists_smoothLevels_of_section (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hy : IsSmoothPoint Y y₀) (L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points)
    (hL : ∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
      ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ (c (AsSmall.down.obj S)))
    (hl : ∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
      ∃ l : Edge (c (AsSmall.down.obj S))
          (((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).map
            (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))),
        L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
          ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ l.edge) :
    ∃ j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}),
      AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
        (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y) ∧
      Nonempty (wideSubcategoryInclusion injectiveMaps.{u} ⋙ AsSmall.down ⋙
          tuplePower.levelFunctor Y.proj (animatedAlgebras.piZero k) hc ≅
        nerveValues ((j ≫ smoothPoints.algebra Y) ≫ toAnimated k ≫
          animatedAlgebras.piZero k)) := by
  let i := nerveMap (wideSubcategoryInclusion injectiveMaps.{u})
  have hi₀ : ∀ d : InjectiveIndex.{u},
      i.app (op ⦋0⦌) (nerveEquiv.symm d) = nerveEquiv.symm d.obj := fun d =>
    ComposableArrows.ext₀ rfl
  have hi₁ : ∀ {d d' : InjectiveIndex.{u}} (φ : d ⟶ d'),
      i.app (op ⦋1⦌) (nerve.edgeMk φ).edge = ComposableArrows.mk₁ φ.hom := fun φ =>
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨j, hj⟩ := exists_lift_smoothPoints hT (i ≫ L) (fun a {y} e he => by
      obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective a
      have := (AsSmall.down.obj d.obj).2
      have h := (congrArg (L.app _) (hi₀ d)).trans (hL d.obj)
      exact isSmoothPoint_of_edge_image hy (hc _) (e.ofEq h rfl)
        (InfinityCat.isInvertibleEdge_of_edge_eq (f := e) (f' := e.ofEq h rfl) rfl he))
    (fun {a b} e => by
      obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective a
      obtain ⟨d', rfl⟩ := nerveEquiv.symm.surjective b
      obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
      obtain ⟨l, hl⟩ := hl φ.hom
      have := (AsSmall.down.obj d.obj).2
      change animatedAlgebras.IsSmooth (Y.proj.app _ (L.app _ (i.app _ (nerve.edgeMk φ).edge)))
      rw [hi₁ φ, hl]
      exact isSmooth_image_of_injective hy _ φ.property (hc _) (hc _) l)
  refine ⟨j, hj, ?_⟩
  obtain ⟨e₁⟩ := tuplePower.nonempty_iso_levelFunctor_nerveValues Y.proj
    (animatedAlgebras.piZero k) hc L hL hl
  obtain ⟨e₂⟩ := InfinityCat.nonempty_iso_nerveValues_nerveMap
    (wideSubcategoryInclusion injectiveMaps.{u}) (L ≫ Y.proj ≫ animatedAlgebras.piZero k)
  have h := (hj.comp_right Y.proj).comp_right (animatedAlgebras.piZero k)
  rw [Category.assoc j, smoothPoints_point_proj] at h
  have h' : AreNaturallyEquivalent (i ≫ L ≫ Y.proj ≫ animatedAlgebras.piZero k)
      ((j ≫ smoothPoints.algebra Y) ≫ toAnimated k ≫ animatedAlgebras.piZero k) := by
    simpa only [Category.assoc] using h
  obtain ⟨e₃⟩ := InfinityCat.nonempty_iso_nerveValues h'
  exact ⟨Functor.isoWhiskerLeft _ e₁ ≪≫ e₂ ≪≫ e₃⟩

/-- **The levels of a smooth point as smooth dg points.**  The diagram of initial tuples, restricted
to the injective maps, lifts to smooth dg points, and the components of its algebras are the
levels. -/
theorem exists_smoothLevels (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hy : IsSmoothPoint Y y₀) :
    ∃ (L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points)
      (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1})),
      (∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
        ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _
          (c (AsSmall.down.obj S))) ∧
      (∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
        ∃ l : Edge (c (AsSmall.down.obj S))
            (((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).map
              (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))),
          L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
            ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ l.edge) ∧
      AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
        (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y) ∧
      Nonempty (wideSubcategoryInclusion injectiveMaps.{u} ⋙ AsSmall.down ⋙
          tuplePower.levelFunctor Y.proj (animatedAlgebras.piZero k) hc ≅
        nerveValues ((j ≫ smoothPoints.algebra Y) ≫ toAnimated k ≫
          animatedAlgebras.piZero k)) := by
  obtain ⟨L, hL, hl⟩ := tuplePower.exists_levelSection c hc
  obtain ⟨j, hj, he⟩ := exists_smoothLevels_of_section hc hT hy L hL hl
  exact ⟨L, j, hL, hl, hj, he⟩

end Prestack

end DerivedGeometry
