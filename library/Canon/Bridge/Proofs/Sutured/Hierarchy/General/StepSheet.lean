/-
Step sheets in any three-manifold, with any edge.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Bound
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.ClosedPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Exists

/-!
# Step sheets in a taut piece of any three-manifold

In a taut piece of any manifold, with any edge, a step sheet exists beyond any number of copies of
`R₊`.  Its base map agrees with the given one on the edge; the class inside may differ, as the
components away from the edge are dropped; on the edge the step sheet itself agrees with a shifted
sheet of the given base map.

## Main results

* `Canon.Sutured.Piece.IsStraight.of_eqOn_edge`
* `Canon.Sutured.Piece.exists_isStepSheet_of_isTaut`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ₁ : N → ℂ} {δ : ℝ} {o : N → ℝ}

/-- Straightness depends on the values on the edge only. -/
theorem IsStraight.of_eqOn_edge (hs : P.IsStraight φ₀ δ) (h : EqOn φ₁ φ₀ P.edge) :
    P.IsStraight φ₁ δ := by
  obtain ⟨h1, h2, W, e, hW, hSW, he, hbij, hfib⟩ := hs
  refine ⟨h1, h2, W, e, hW, hSW, he, hbij, fun x hx t ht => ⟨(hfib x hx t ht).1, ?_⟩⟩
  rw [h (hbij.mapsTo (mk_mem_prod hx ht)).1, h hx.1]
  exact (hfib x hx t ht).2

/-- In a taut piece a step sheet exists beyond any number `k₀` of copies of `R₊`, if from there on
no shifted sheet has a trivial rim circle. -/
theorem exists_isStepSheet_of_isTaut [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (h₀ : P.IsSheet φ₀) (hs : P.IsStraight φ₀ δ)
    (ho : P.IsSideChoice δ o) (k₀ : ℕ)
    (hnt : ∀ k, k₀ ≤ k → ∀ φ, P.IsSheet φ → P.IsShifted φ₀ δ o k φ →
      ¬ P.HasTrivialCircle (P.rim φ)) :
    ∃ φ₁ k φ, k₀ ≤ k ∧ EqOn φ₁ φ₀ P.edge ∧
      (∃ ψ, P.IsSheet ψ ∧ P.IsShifted φ₀ δ o k ψ ∧ EqOn φ ψ P.edge) ∧
      P.IsRepresentative φ₁ δ o k φ ∧ P.IsStepSheet φ := by
  obtain ⟨B, hB⟩ := exists_chi_le_of_isTaut hN hP h₀ hs ho
  obtain ⟨k, ψ, hk, hψ, -, hnext⟩ := exists_le_add_of_bound
    (exists_isRepresentative_of_spheresBoundBalls hP.spheresBoundBalls h₀ hs.1 ho) hB k₀
  let p : Set N → Prop := fun K => Disjoint K P.edge
  set C := {x | x ∈ P.sheet ψ ∧ p (connectedComponentIn (P.sheet ψ) x)}
  have hrest : IsCompact (P.sheet ψ \ C) := by
    convert hψ.isSheet.isCompact_setOf_component fun K => ¬ p K using 1
    ext x
    exact ⟨fun h => ⟨h.1, fun hp => h.2 ⟨h.1, hp⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  obtain ⟨φ₁, φ, hφ, heq, hsheet, hedge, -, hnext'⟩ := hψ.exists_drop_closedPart hN
    hP.spheresBoundBalls hnext (C := C) (fun x hx => hx.1) (hψ.isSheet.isCompact_setOf_component p)
    hrest (disjoint_left.2 fun x ⟨hx, hp⟩ he =>
      disjoint_left.1 hp (mem_connectedComponentIn hx) he)
  have hm : P.MeetsEdge φ := fun x hx => by
    rw [hsheet] at hx ⊢
    obtain ⟨y, hy, hye⟩ := not_disjoint_iff.1 fun hd => hx.2 ⟨hx.1, hd⟩
    have hsub : connectedComponentIn (P.sheet ψ) x ⊆ P.sheet ψ \ C := fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz,
        fun hzC => hx.2 ⟨hx.1, connectedComponentIn_eq hz ▸ hzC.2⟩⟩
    exact ⟨y, isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) hsub hy, hye⟩
  have hrim : P.rim φ = P.rim ψ := Set.ext fun x => and_congr_right fun hx => by rw [hedge hx]
  exact ⟨φ₁, k, φ, hk, heq, ⟨ψ, hψ.isSheet, hψ.isShifted, hedge⟩, hφ, hm,
    hrim ▸ hnt k hk ψ hψ.isSheet hψ.isShifted, φ₁, δ, o, k, hs.of_eqOn_edge heq, ho, hφ, hnext'⟩

end Canon.Sutured.Piece

end
