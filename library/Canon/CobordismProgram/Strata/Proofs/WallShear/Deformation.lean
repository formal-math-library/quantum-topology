import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MoveDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Widen
import Canon.CobordismProgram.Strata.Proofs.WallShear.Move

/-!
# Making the last time positive along the wall

A family of bordisms with fields which is transverse to a wall, also inside its cuts, deforms by
shears of the last time to one whose last time is positive along the wall: at each point of the
wall some tangent vector has a positive first coordinate and a positive last time.  Equivalently
the differential of the last time is no nonpositive multiple of that of the first coordinate, so
no critical point of the last time lies on the wall and the critical points of its restriction to
the wall all have one type.  The members keep every property that shears keep, transversality
and positivity among them, so the deformation is relative to any set of parameters.

## Main results

* `CobordismProgram.Strata.exists_wallDeformation`: the deformation.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow

open CobordismLow.Generic (Move IsChartBound atParam exists_isChartBound)
open CobordismLow.DimensionOne (pullField pullFamily)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Strata

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a b : SimplexCategory} {D : FieldType (n + 1)}

/-- The vertical tangent spaces of a pullback are those of the family. -/
theorem verticalTangent_total_pullFamily (τ : BordismFamily (n + 1) m k b.len)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (p : Point (n + 1) a.len) :
    verticalTangent (pullFamily u τ).total p = verticalTangent τ.total (p.1, u p.2) := by
  simp only [verticalTangent, CobordismLow.DimensionOne.fibre_total_pullFamily]

/-- Transversality to the wall passes to pullbacks. -/
theorem IsWallTransverse.pullFamily {τ : BordismFamily (n + 1) m k b.len} (h : IsWallTransverse τ)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    IsWallTransverse (CobordismLow.DimensionOne.pullFamily u τ) where
  exists_ne p hp h0 := by
    simpa only [verticalTangent_total_pullFamily] using h.exists_ne (p.1, u p.2)
      (CobordismLow.DimensionOne.pullPoint u τ ⟨p, hp⟩).2 h0
  exists_ne_of_mem p hp h0 i j hij := by
    simpa only [verticalTangent_total_pullFamily] using h.exists_ne_of_mem (p.1, u p.2)
      (CobordismLow.DimensionOne.pullPoint u τ ⟨p, hp⟩).2 h0 i j hij

/-- **The deformation.** A family transverse to the wall deforms to one that is also positive
along it, keeping every property which shears along the wall keep wherever it holds. -/
theorem exists_wallDeformation (x : StructuredFamily (fieldStructure D) m k b)
    (hx : IsWallTransverse x.family) :
    ∃ (y : StructuredFamily (fieldStructure D) m k b) (G : Tower.Deformation x y),
      IsWallTransverse y.family ∧ IsWallPositive y.family ∧
      ∀ (Q : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
        (S : Set (TopologicalSimplex b.len)),
        (∀ (τ : StructuredFamily (fieldStructure D) m k ⦋0⦌) (N : ℕ)
          (F : Move (n + 1) N (TopologicalSimplex 0)) (hF : F.Fits τ.1),
            IsWallShear F τ.1 → Q τ → Q (Move.moveField τ hF)) →
        (∀ s ∈ S, Q (atParam x s)) → G.KeepsOver Q S := by
  obtain ⟨N, hN⟩ := CobordismLow.Generic.exists_isChartBound x.family
  have hN' : IsChartBound x.family (N + 1) := hN.mono (Nat.le_succ N)
  obtain ⟨M, hM0, hM⟩ := exists_slope_bound hx
  obtain ⟨F, hF0, hfit, hone⟩ := exists_wallShear x.family hN' hM0
  obtain ⟨G, hG, -⟩ := CobordismLow.Tower.exists_moveDeformation x F hF0
    (fun a w ↦ (hfit a w).1) (ContinuousMap.const _ (1 : ℝ))
  let w := CobordismLow.Tower.scaledValues (ContinuousMap.const _ (1 : ℝ))
    (ContinuousMap.id (TopologicalSimplex b.len)) (ContinuousMap.const _ (1 : I))
  refine ⟨_, G, (hfit b w).2.isWallTransverse (hfit b w).1 (hx.pullFamily _), ?_,
    fun Q S hQ hS s hs r ↦ ?_⟩
  · intro p hp h0
    obtain ⟨hpτ, hT⟩ := (hfit b w).2.of_mem_wall (hfit b w).1 hp h0
    obtain ⟨v, hv, hv0, hv1⟩ := hM (p.1, p.2)
      (CobordismLow.DimensionOne.pullPoint _ x.family ⟨p, hpτ⟩).2 h0
    have hv' : v ∈ verticalTangent (pullFamily (ContinuousMap.id _) x.family).total p := by
      rw [verticalTangent_total_pullFamily]
      exact hv
    refine ⟨_, hT v hv', by rwa [(hfit b w).2.tangentMap_fst], ?_⟩
    rw [zero_mul, add_zero]
    have hw : w p.2 = (p.2, 1) := by simp [w, CobordismLow.Tower.scaledValues]
    have he : ((F.pull w).tangentMap p v) = F.tangentMap (p.1, (p.2, 1)) v := by
      rw [← hw]
      rfl
    rw [he, hone p.1 p.2 h0 v]
    exact hv1
  · change Q (G.family ⦋0⦌ _ _)
    rw [hG]
    exact hQ _ _ _ _ (hfit _ _).2 (hS s hs)

end CobordismProgram.Strata
