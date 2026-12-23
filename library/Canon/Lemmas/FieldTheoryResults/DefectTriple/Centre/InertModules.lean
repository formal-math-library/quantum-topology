/-
Inert edges of the operad of left modules inside its envelope.
-/
import Canon.ChainFactorization.HigherCentre.LeftModules
import Canon.Lemmas.InfinityCat.FullPartCoCartesian
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian

/-!
# Inert edges of the operad of left modules

The operad of left modules lies in its symmetric monoidal envelope as the families with one point
in each member.  Its inert edges are the edges between such families that are coCartesian in the
envelope (Lurie, *Higher algebra*, 2.2.4.1).

## Main results

* `FieldTheoryResults.DefectTriple.isInertEdgeOver_moduleOperad_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The edges of the operad of left modules. -/
theorem exists_eq_mk₁ (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) :
    ∃ (X Y : ModuleFamily.{u}) (f : X ⟶ Y), e.1 = ComposableArrows.mk₁ f ∧
      Function.Bijective X.index ∧ Function.Bijective Y.index := by
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective e.1
  have h : ∀ i, (nerve ModuleFamily.{u}).δ i e.1 ∈
      {x : (nerve ModuleFamily.{u}) _⦋0⦌ | Function.Bijective (nerveEquiv x).index} := fun i =>
    (vertex_mem_fullSubcomplex_iff _).1 ((moduleOperad.{u} : SSet.{u}).δ i e).2
  have h' : ∀ i, Function.Bijective
      (nerveEquiv ((nerve ModuleFamily.{u}).δ i (ComposableArrows.mk₁ f))).index := fun i =>
    (congrArg (fun z => Function.Bijective
      (nerveEquiv ((nerve ModuleFamily.{u}).δ i z)).index) hf).mp (h i)
  exact ⟨X, Y, f, hf, h' 1, h' 0⟩

/-- A pointed map is inert when a morphism of families with one point in each member over it has
one preimage for every point. -/
theorem isInert_of_fibre_singleton {X Y : ModuleFamily.{u}} (f : X ⟶ Y)
    (hX : Function.Bijective X.index) (hY : Function.Bijective Y.index)
    {ι : Fin Y.points.1 → Fin X.points.1} (hι : ∀ j, f.1.1.fibre j = [ι j]) :
    FinPtd.IsInert (m := FinPtd.of X.card) (n := FinPtd.of Y.card) f.1.2 := by
  have hmap : ∀ i j, f.1.1.map i = some j ↔ i = ι j := fun i j => by
    rw [← f.1.1.mem_fibre, hι, List.mem_singleton]
  intro b
  obtain ⟨j, rfl⟩ := hY.2 b
  refine ⟨X.index (ι j), ?_, fun a ha => ?_⟩
  · change f.1.2 (X.index (ι j)) = _
    rw [f.2, (hmap _ _).2 rfl]
    rfl
  · obtain ⟨i, rfl⟩ := hX.2 a
    change f.1.2 (X.index i) = _ at ha
    rw [f.2] at ha
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.1 ha
    rw [(hmap i j').1 hj', hY.1 e]

/-- The family pushed forward along an inert map has one point in each member if the first one
has. -/
theorem bijective_index_pushforward {X : ModuleFamily.{u}} (hX : Function.Bijective X.index) {k : ℕ}
    {α : Fin X.card → Option (Fin k)}
    (hα : FinPtd.IsInert (m := FinPtd.of X.card) (n := FinPtd.of k) α) :
    Function.Bijective (ModuleFamily.pushforward X α).index := by
  have hs : ∀ t : Fin (Fintype.card (ModuleFamily.Kept X α)),
      α (X.index ((Fintype.equivFin (ModuleFamily.Kept X α)).symm t).1) =
        some ((ModuleFamily.pushforward X α).index t) := fun t => (Option.some_get _).symm
  refine ⟨fun t t' h => ?_, fun b => ?_⟩
  · refine (Fintype.equivFin (ModuleFamily.Kept X α)).symm.injective (Subtype.ext (hX.1 ?_))
    obtain ⟨a, -, ha⟩ := hα ((ModuleFamily.pushforward X α).index t)
    exact (ha _ (hs t)).trans (ha _ ((hs t').trans (congrArg some h.symm))).symm
  · obtain ⟨a, ha, -⟩ := hα b
    obtain ⟨i, rfl⟩ := hX.2 a
    refine ⟨Fintype.equivFin (ModuleFamily.Kept X α) ⟨i, by
      rw [show α (X.index i) = some b from ha]; rfl⟩, Option.some.inj ((hs _).symm.trans ?_)⟩
    rw [Equiv.symm_apply_apply]
    exact ha

/-- **The inert edges of the operad of left modules** are those that are coCartesian in its
envelope. -/
theorem isInertEdgeOver_moduleOperad_iff (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) :
    IsInertEdgeOver moduleOperad.proj e ↔ IsCoCartesianEdge moduleEnvelope e.1 := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨X, Y, f, hf, hX, hY⟩ := exists_eq_mk₁ e
  have hproj : moduleOperad.proj.app _ e =
      ComposableArrows.mk₁ (ModuleFamily.indexFunctor.map f) :=
    (congrArg (moduleEnvelope.app _) hf).trans (nerveMap_app_mk₁ ModuleFamily.indexFunctor f)
  refine ⟨fun he => ?_, fun he => ⟨?_, isCoCartesianEdge_fullSubcomplex_ι_comp _ _ e he⟩⟩
  · have hi : FinPtd.IsInert (ModuleFamily.indexFunctor.map f) :=
      (congrArg (fun x : ComposableArrows FinPtd.{u} 1 => FinPtd.IsInert x.hom) hproj).mp he.1
    refine isCoCartesianEdge_of_fullPart (innerFibration_nerveMap _) he.2
      (e₀ := ComposableArrows.mk₁ (ModuleFamily.toPushforward X f.1.2)) ?_ ?_
      (ModuleFamily.isCoCartesianEdge_toPushforward X f.1.2) ?_
    · rw [hf]
      exact ComposableArrows.ext₀ rfl
    · exact (nerveMap_app_mk₁ ModuleFamily.indexFunctor _).trans hproj.symm
    · exact bijective_index_pushforward hX hi
  · obtain ⟨ι, hι⟩ := exists_fibre_singleton f (hf ▸ he)
    exact (congrArg (fun x : ComposableArrows FinPtd.{u} 1 => FinPtd.IsInert x.hom) hproj).mpr
      (isInert_of_fibre_singleton f hX hY hι)

end FieldTheoryResults.DefectTriple

end
