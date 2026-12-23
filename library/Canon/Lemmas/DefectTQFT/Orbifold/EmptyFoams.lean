/-
Foams in bordisms without points.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Foams in bordisms without points

Any triangulations of the ends of a bordism without points extend to it.  Its foam has no strata,
and so the graph without ribbons is a ribbonisation.

## Main results

* `DefectTQFT.isEmpty_vertices`: triangulations of a space without points have no vertices.
* `DefectTQFT.exists_isRibbonisation_of_isEmpty`: the triangulation and the foam.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT

/-- Triangulations of a space without points have no vertices. -/
theorem isEmpty_vertices {X : Type} [TopologicalSpace X] [IsEmpty X] (T : TriangulationB X) :
    IsEmpty (Fin T.numVertices) :=
  ⟨fun v =>
    let s : T.Simplex 0 := ⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩
    isEmptyElim (s.toSingular ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩)⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Any triangulations of the ends of a bordism without points** extend to it, with a foam and the
weight `1`. -/
theorem exists_isRibbonisation_of_isEmpty (D : SpecialOrbifoldDatum k θ)
    {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface) [IsEmpty W.carrier]
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface) :
    ∃ (t : BordismTriangulation W τ τ') (hm : (surfaceWithDualPoints D S τ).marks = ∅)
      (hm' : (surfaceWithDualPoints D S' τ').marks = ∅),
      D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t)
        (CobordismGraph.withoutRibbons hm hm' W) ∧ D.volumeFactor t = 1 := by
  have hS : IsEmpty S.surface.carrier := Function.isEmpty W.inEnd
  have hS' : IsEmpty S'.surface.carrier := Function.isEmpty W.outEnd
  have := isEmpty_vertices τ.toTriangulation
  have := isEmpty_vertices τ'.toTriangulation
  let e : S.surface.carrier ≃ₜ W.carrier :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_of_const fun x => isEmptyElim x
      continuous_invFun := continuous_of_const fun x => isEmptyElim x }
  obtain ⟨T⟩ : Nonempty (TriangulationB W.carrier) :=
    ⟨{ τ.toTriangulation with toHomeomorph := τ.toTriangulation.toHomeomorph.trans e }⟩
  have := isEmpty_vertices T
  have hs : IsEmpty (T.Simplex 3) :=
    ⟨fun s => isEmptyElim (T.nonempty_of_mem s.1 s.2.1).choose⟩
  let t : BordismTriangulation W τ τ' :=
    { toTriangulation := T
      isOfClass := ⟨le_rfl, fun s hs => isEmptyElim (T.nonempty_of_mem s hs).choose⟩
      sign := fun _ => 1
      isFundamentalCycle := by
        refine ⟨finrank_euclideanSpace_fin, ?_, fun x => isEmptyElim x⟩
        simp [TriangulationB.signedChain, zero_mem]
      inVertex := fun v => isEmptyElim v
      outVertex := fun v => isEmptyElim v
      strictMono_inVertex := fun v => isEmptyElim v
      strictMono_outVertex := fun v => isEmptyElim v
      inVertex_mem := fun s hs => isEmptyElim (τ.toTriangulation.nonempty_of_mem s hs).choose
      outVertex_mem := fun s hs => isEmptyElim (τ'.toTriangulation.nonempty_of_mem s hs).choose
      inVertex_apply := fun _ y' => isEmptyElim (T.toHomeomorph y')
      outVertex_apply := fun _ y' => isEmptyElim (T.toHomeomorph y') }
  have hm : (surfaceWithDualPoints D S τ).marks = ∅ :=
    Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim (α := S.surface.carrier) p.pt
  have hm' : (surfaceWithDualPoints D S' τ').marks = ∅ :=
    Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim (α := S'.surface.carrier) p.pt
  have := isEmpty_vertices t.toTriangulation
  refine ⟨t, hm, hm', ?_, by simp [SpecialOrbifoldDatum.volumeFactor]⟩
  have he : ∀ d, IsEmpty (t.toTriangulation.Simplex d) := fun d =>
    ⟨fun s => isEmptyElim (t.toTriangulation.nonempty_of_mem s.1 s.2.1).choose⟩
  have := he 1
  have := he 2
  have := he 3
  let G := CobordismGraph.withoutRibbons hm hm' W
  have : IsEmpty (Fin G.diagram.graph.ribbons) := ⟨fun x => x.elim0⟩
  have : IsEmpty (Fin G.diagram.graph.coupons) := ⟨fun x => x.elim0⟩
  refine ⟨G, Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim,
    isEmptyElim, ⟨t.toTriangulation.toHomeomorph, 1 / 8,
      ⟨le_rfl, fun s hs => isEmptyElim (t.toTriangulation.nonempty_of_mem s hs).choose⟩,
      fun F => isEmptyElim F, by norm_num, fun c => isEmptyElim c, fun _ c => isEmptyElim c,
      fun _ ρ => isEmptyElim ρ⟩,
    fun ρ => isEmptyElim ρ, fun c => isEmptyElim c, fun e => isEmptyElim e,
    fun F => isEmptyElim F, fun F => isEmptyElim F, rfl⟩

end DefectTQFT

end
