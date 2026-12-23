import Canon.Lemmas.FurtherTheory.Gray.TriangulatorLaws
import Canon.Lemmas.FurtherTheory.Gray.ZorroLaws

/-!
# Written-out linear Gray categories with duals

A linear Gray category with duals whose cells and operations are written out has the operations of
a linear Gray category with duals, and each of these can be written out.

## Main results

* `DefectTQFT.GrayDualOperations.exists_withLaws_iff`.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory

namespace DefectTQFT.GrayDualOperations

/-- **The written-out linear Gray categories with duals are the linear Gray categories with
duals**: operations are those of a `GrayDualOperations k` exactly when they are the operations of
a Gray category with duals that is linear over `k`. -/
theorem exists_withLaws_iff {k : Type uk} [Field k] (O : GrayDualOperations.{w, v, u, u₀} k False) :
    (∃ P : GrayDualOperations.{w, v, u, u₀} k,
      (⟨P.toGrayOperations, P.sharp, P.dagger, P.ev, P.coev, P.fold, P.zorro, P.straight,
        P.zorro_eq, P.straight_eq, P.triangulator, False.elim⟩ :
          GrayDualOperations.{w, v, u, u₀} k False) = O) ↔
      ∃ T : Realisation.{w, v, u, u₀} k, T.operations = O := by
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨R, E, hs, hd, he, hc, hf, ht⟩ := P.exists_duals trivial
    let O : GrayDualOperations.{w, v, u, u₀} k False := { P with exists_duals := False.elim }
    let c : FurtherNotions.GrayDuals.Comparison O :=
      { R with
        duals := E
        map_sharp := hs
        map_dagger := hd
        map_ev := he
        map_coev := hc
        map_fold := hf
        map_zorro := FurtherTheory.GrayComparison.map_zorro (O := O) R E hs hd hf
        map_straight := FurtherTheory.GrayComparison.map_straight (O := O) R
        map_triangulator := ht }
    have : Fact O.toGrayOperations.IsCoherent :=
      ⟨FurtherTheory.GrayRealisation.isCoherent R⟩
    exact (FurtherTheory.GrayDuals.hasTriangulatorLaws c).isLinearGrayCategoryWithDuals
  · intro h
    obtain ⟨c⟩ := FurtherNotions.GrayDuals.nonempty_comparison h
    exact ⟨{ O with
      exists_duals := fun _ => ⟨c.toRealisation, c.duals, c.map_sharp, c.map_dagger, c.map_ev,
        c.map_coev, c.map_fold, c.map_triangulator⟩ }, rfl⟩

end DefectTQFT.GrayDualOperations
