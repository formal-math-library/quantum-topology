/-
Graphs between surfaces whose marked points have the same rays.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.HalfSurface

/-!
# Graphs and the lengths of framing vectors

Figures forget the lengths of framings.  So a graph between two decorated surfaces is a graph with
the same figure between the surfaces with other marked points that have the same rays, and a theory
sees no difference between graphs of equal maps there.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_reframedGraph`: the graph.
* `FieldTheoryResults.Orbifold.Rigidity.map_eq_comp_of_figure_eq`: the maps of graphs with one figure.
* `FieldTheoryResults.Orbifold.Rigidity.map_reframedGraph_eq`: graphs with equal maps.
-/

open Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR DefectTQFT DefectTQFT.MappingCylinder

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {m : Set (MarkedPoint C R.surface)} {hfin : m.Finite}
  {hinj : InjOn MarkedPoint.pt m} {m' : Set (MarkedPoint C R'.surface)} {hfin' : m'.Finite}
  {hinj' : InjOn MarkedPoint.pt m'} {W : BordismB R.surface R'.surface}

/-- **A graph between decorated surfaces is one between surfaces with the same rays.** -/
theorem exists_reframedGraph (h : SameRays R.marks m) (h' : SameRays R'.marks m')
    (G : CobordismGraph (S := R) (S' := R') W) :
    ∃ G₀ : CobordismGraph (S := withMarks R m hfin hinj) (S' := withMarks R' m' hfin' hinj') W,
      G.figure = G₀.figure := by
  let M := reframeOut (⟨W, G, 0⟩ : DecoratedCobordism R R') hfin' hinj' h'
  exact ⟨(reframeIn M hfin hinj h).graph,
    ((figure_reframeIn M hfin hinj h).trans (figure_reframeOut _ _ _ _)).symm⟩

variable {k : Type v} [Field k] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **Graphs with one figure have corresponding maps** under the isomorphisms that identity
cylinders give between surfaces with the same rays. -/
theorem map_eq_comp_of_figure_eq (hZ : IsGraphFunctor obj map μ ε) (h : SameRays R.marks m)
    (h' : SameRays R'.marks m') {Θ : obj R ≅ obj (withMarks R m hfin hinj)}
    (hΘ : ∀ A : DecoratedCobordism R (withMarks R m hfin hinj),
      DecoratedCobordism.IsMappingCylinder (S := R) (S' := withMarks R m hfin hinj)
        (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) A → map A = Θ.hom)
    {Θ' : obj R' ≅ obj (withMarks R' m' hfin' hinj')}
    (hΘ' : ∀ A : DecoratedCobordism R' (withMarks R' m' hfin' hinj'),
      DecoratedCobordism.IsMappingCylinder (S := R') (S' := withMarks R' m' hfin' hinj')
        (Diffeomorph.refl (𝓡 2) R'.surface.carrier ∞) A → map A = Θ'.hom)
    {G : CobordismGraph (S := R) (S' := R') W}
    {G₀ : CobordismGraph (S := withMarks R m hfin hinj) (S' := withMarks R' m' hfin' hinj') W}
    (hG : G.figure = G₀.figure) (n : ℤ) :
    map (⟨W, G₀, n⟩ : DecoratedCobordism (withMarks R m hfin hinj) (withMarks R' m' hfin' hinj')) =
      Θ.inv ≫ map (⟨W, G, n⟩ : DecoratedCobordism R R') ≫ Θ'.hom := by
  obtain ⟨A, hA⟩ := exists_identity_cylinder hfin hinj h
  obtain ⟨B, hB⟩ := exists_identity_cylinder hfin' hinj' h'
  rw [Iso.eq_inv_comp, ← hΘ A hA, ← hΘ' B hB]
  exact (map_comp_eq_of_figure_eq hZ h h' hA hB W G G₀ n hG).symm

/-- **Graphs with equal maps** have equal maps between surfaces with the same rays. -/
theorem map_reframedGraph_eq (hZ : IsGraphFunctor obj map μ ε) (h : SameRays R.marks m)
    (h' : SameRays R'.marks m') {G G' : CobordismGraph (S := R) (S' := R') W}
    {G₀ G₀' : CobordismGraph (S := withMarks R m hfin hinj) (S' := withMarks R' m' hfin' hinj') W}
    (hG : G.figure = G₀.figure) (hG' : G'.figure = G₀'.figure) {n : ℤ}
    (hmap : map (⟨W, G, n⟩ : DecoratedCobordism R R') =
      map (⟨W, G', n⟩ : DecoratedCobordism R R')) :
    map (⟨W, G₀, n⟩ : DecoratedCobordism (withMarks R m hfin hinj) (withMarks R' m' hfin' hinj')) =
      map (⟨W, G₀', n⟩ :
        DecoratedCobordism (withMarks R m hfin hinj) (withMarks R' m' hfin' hinj')) := by
  obtain ⟨Θ, hΘ⟩ := exists_rayEquiv hZ hfin hinj h
  obtain ⟨Θ', hΘ'⟩ := exists_rayEquiv hZ hfin' hinj' h'
  rw [map_eq_comp_of_figure_eq hZ h h' hΘ hΘ' hG, hmap,
    ← map_eq_comp_of_figure_eq hZ h h' hΘ hΘ' hG']

end FieldTheoryResults.Orbifold.Rigidity

end
