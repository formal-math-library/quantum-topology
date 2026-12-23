/-
Equivariant homotopies and Borel constructions.
-/
import Canon.Lemmas.BorelConstruction.Chart
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# Equivariant homotopies and Borel constructions

An equivariant homotopy induces a homotopy of the maps of Borel constructions.

## Main results

* `BorelChart.homotopic_mapSpace`.
-/

open MilnorJoin MulAction Set Topology

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [ContinuousSMul G X]

/-- The maps of Borel constructions of equivariantly homotopic maps are homotopic. -/
theorem homotopic_mapSpace (F : C(unitInterval × X, Y))
    (hF : ∀ (g : G) t x, F (t, g • x) = g • F (t, x)) {f₀ f₁ : C(X, Y)}
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) :
    (mapSpace f₀ hf₀).Homotopic (mapSpace f₁ hf₁) := by
  have hq : IsOpenQuotientMap fun p : unitInterval × (Point G × X) =>
      (p.1, (BorelConstruction.mk p.2.1 p.2.2 : borelSpace G X)) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
  let H : unitInterval × borelSpace G X → borelSpace G Y := fun p =>
    mapSpace ⟨fun x => F (p.1, x), by fun_prop⟩ (fun g x => hF g p.1 x) p.2
  have hH : Continuous H := by
    rw [hq.isQuotientMap.continuous_iff]
    exact continuous_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      (F.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  refine ⟨⟨⟨H, hH⟩, fun y => ?_, fun y => ?_⟩⟩
  · obtain ⟨e, x, rfl⟩ := exists_mk y
    exact congrArg (BorelConstruction.mk e) (h₀ x)
  · obtain ⟨e, x, rfl⟩ := exists_mk y
    exact congrArg (BorelConstruction.mk e) (h₁ x)

end BorelChart
