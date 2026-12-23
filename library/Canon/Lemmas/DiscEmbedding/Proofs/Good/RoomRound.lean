/-
The round on caps in a room.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CapDiscs
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RoundOfRoom
import Canon.Lemmas.DiscEmbedding.Proofs.Good.TurnedFamilies

/-!
# The round on caps in a room

Let the caps of a storey be negligible in a room whose loops die off the body.  Trimmed caps with
rows in the room and, for arbitrarily thin widths, discs with exact collars on the turned circles of
the corners turn back into caps of the same storey with rows, and the discs carry the upper storey
of a round.

## Main results

* `DiscEmbedding.IsStorey.exists_round_of_trimmed`: the round from trimmed caps and discs.
* `DiscEmbedding.IsStorey.exists_round_of_room`: the round on caps in a room.
-/

open Set Metric Module Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M] [IsManifold J ∞ M]
  [T2Space M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}
  {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M}

/-- **A round from trimmed caps.**  The caps are negligible in the room `U`; their trimmed union has
rows there and, for all small widths, discs with exact collars on turned circles of the corners,
with dual tori. -/
theorem IsStorey.exists_round_of_trimmed (h : IsStorey J X C n P S)
    (hdim : finrank ℝ EM = 4) (hC : ∀ k, IsTube J circlePeriods (C k)) (hX : IsClosed X)
    (hor : ∀ d ∈ P, d.2.PreservesOrientation ν o) {U : Set M} (hU : IsOpen U)
    (hUW : U ⊆ (J.interior M \ X) \ storeyBody P S)
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U)
    (hnegW : IsNegligible ((J.interior M \ X) \ storeyBody P S) (⋃ d ∈ P, d.2.support))
    (hloops : ∀ (p : ↥U) (c : Path p p),
      (c.map (continuous_inclusion hUW)).Homotopic (Path.refl _))
    {N : ℕ} (g : Fin N ≃ P) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {E : PlumbedDiscs J M (Σ a, (g a).1.1)}
    (hf : ∀ a i p, E.toFun ⟨a, i⟩ p = (g a).1.2.toFun i (c • p))
    (hr : ∀ a, E.radius ≤ (g a).1.2.radius / c)
    (hpairs : ∀ z, z ∈ E.pairs ↔ ∃ a, ∃ w ∈ (g a).1.2.pairs,
      z = ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)))
    (hsign : ∀ a, ∀ w ∈ (g a).1.2.pairs,
      E.sign ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)) = (g a).1.2.sign w)
    {A : Set M} (hA : IsClosed A) (hAT : A ∪ E.support = ⋃ d ∈ P, d.2.support)
    (hAcol : ∀ a i x, c ≤ ‖x‖ → ‖x‖ ≤ 1 → (g a).1.2.toFun i (x, 0) ∈ A)
    (hrimE : ∀ i x, ‖x‖ = 1 → E.toFun i (x, 0) ∈ A) (hUAc : IsPathConnected (U \ A))
    (hWAc : IsPathConnected (((J.interior M \ X) \ storeyBody P S) \ A))
    (Q : E.CornerPlan) (hQ : Q.fins ⊆ U \ A)
    (hdiscs : ∀ η₁ > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ η₁ ∧
      (∀ pq ∈ E.pairs, IsTube J circlePeriods (Q.circle η pq)) ∧
      ∃ (D : PlumbedDiscs J M E.pairs) (j : E.pairs → ℤ), (∀ uv ∈ D.pairs, uv.1.1 = uv.2.1) ∧
        D.AttachedTo ((U \ A)ᶜ ∪ (E.support ∪ Q.fins)) ∧ D.PreservesOrientation ν o ∧
        (∀ k : E.pairs, D.HasCollar k (Q.turnedCircle η (j k) k.1)) ∧
        IsNegligible ((U \ A) \ (E.support ∪ Q.fins)) D.support ∧
        Nonempty (DualTori J ((U \ A)ᶜ ∪ (E.support ∪ Q.fins)) D))
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ R : Round J X C n m, storeyBody R.caps R.body = storeyBody P S ∧
      (∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
        (R.circle k ∘ collarSwap) 0) ∧
      IsNegligible ((J.interior M \ X) \ storeyBody P S)
        (R.body ∪ (⋃ d, (R.plan d).fins) ∪ R.upperBody) := by
  set W := (J.interior M \ X) \ storeyBody P S with hWdef
  obtain ⟨hGc, -, hcaps, -⟩ := h.storeyBody_spec hC
  have hW : IsOpen W := ((J.isOpen_interior (n := ∞) (by simp)).sdiff hX).sdiff hGc
  have hsep : ∀ a b, a ≠ b → ∀ i x, ‖x‖ < 1 →
      (g a).1.2.toFun i (x, 0) ∉ (g b).1.2.support := fun a b hne i x hx hm => by
    obtain ⟨i', y, hy, he⟩ := mem_iUnion.1 hm
    have hne' : (g a).1 ≠ (g b).1 := Subtype.coe_injective.ne (g.injective.ne hne)
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h1 | h1
    · exact h.toFun_ne_of_ne hC _ (g a).2 _ (g b).2 hne' i i' x y hx h1 he.symm
    · refine (hUW (hball _ (g a).2 i x hx)).2 ?_
      rw [← he]
      exact h.rim_mem_storeyBody hC (g b).2 h1
  have hout : ∀ a i x, c ≤ ‖x‖ → ‖x‖ ≤ 1 → (g a).1.2.toFun i (x, 0) ∉ Q.fins :=
    fun a i x h1 h2 hm => (hQ hm).2 (hAcol a i x h1 h2)
  obtain ⟨u, hu, hsmall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (Q.exists_turnedFamilies hc0 hc1 hf hr hpairs hsign (fun a => (hcaps _ (g a).2).1) hsep hout)
  obtain ⟨η, hη, hηu, htube, D, j, hself, hatt, hD, hcol, hnegD, ⟨DT⟩⟩ :=
    hdiscs (u / 2) (half_pos hu)
  obtain ⟨D', Q', e, hcore, hcol', hbal, hgerm, hF, hfins, hscale, hcirc⟩ :=
    hsmall ⟨hη, hηu.trans_lt (half_lt_self hu)⟩ j
  have hor' : ∀ a, (D' a).PreservesOrientation ν o := fun a i p hp => by
    have h1 : ((1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (D' a).radius :=
      ⟨by simp, mem_ball_self (D' a).radius_pos⟩
    exact Manifold.Orientation.PreservesAt.of_isPreconnected
      ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) (D' a).radius)).isPreconnected
      (fun q hq => (((D' a).contMDiffOn i).contMDiffAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
      (fun q hq => (D' a).bijective_mfderiv i q hq) h1
      ((hor _ (g a).2 i _ ⟨by simp, mem_ball_self (g a).1.2.radius_pos⟩).congr_of_eventuallyEq
        (hgerm a i).symm) hp
  have hT : ∀ Y : Set M, Y \ ((⋃ d ∈ P, d.2.support) ∪ Q.fins) =
      (Y \ A) \ (E.support ∪ Q.fins) := fun Y => by
    rw [Set.sdiff_sdiff, ← union_assoc, hAT]
  have hset : Uᶜ ∪ ((⋃ d ∈ P, d.2.support) ∪ Q.fins) = (U \ A)ᶜ ∪ (E.support ∪ Q.fins) := by
    rw [Set.compl_sdiff, ← hAT, union_assoc A, union_comm A Uᶜ, union_assoc]
  have hFW : Q.fins ⊆ W \ A := fun y hy => ⟨hUW (hQ hy).1, (hQ hy).2⟩
  have hnegF : IsNegligible (W \ ⋃ d ∈ P, d.2.support) Q.fins := by
    rw [← hAT, ← Set.sdiff_sdiff]
    exact Q.isNegligible_fins (hW.sdiff hA) hFW
  have : ∀ a, Finite (g a).1.1 := fun a => h.finite_cap _ (g a).2
  refine h.exists_round_of_families hdim hX g D' hcore hcol' hbal hor' Q' hU hUW
    (fun a => (subset_iUnion (fun a => (Q' a).fins) a).trans (hF.subset.trans
      (hQ.trans sdiff_subset))) hfins e (mul_pos hc0 hη) hscale
    (fun k => (hcirc k).1 (htube _ k.2)) (fun γ => ?_) ?_ ?_ ?_ hD ?_ hself ?_ ?_
    (fun k => (hcirc k).2.symm ▸ hcol k) hm
  · exact (FundamentalGroup.circleLoop_homotopic_refl_iff
      ((ContinuousMap.inclusion hUW).comp γ)).1 (hloops (γ 1) (FundamentalGroup.circleLoop γ))
  · rw [hF, hT]
    exact Q.isPathConnected_diff_fins (hW.sdiff hA) (fun i x hx hm => hm.2 (hrimE i x hx)) hWAc hFW
  · rw [hF, hT]
    exact Q.isPathConnected_diff_fins (hU.sdiff hA) (fun i x hx hm => hm.2 (hrimE i x hx)) hUAc hQ
  · rw [hF]
    exact hnegW.union hnegF
  · rw [hF, hset]
    exact hatt
  · rw [hF, hT]
    exact hnegD
  · rw [hF, hset]
    exact DT

/-- **A round on caps in a room.**  The caps of a storey on positive circles are negligible in a
connected open set whose loops die off the body, have null double loops and dual tori there: there
is a round on the storey's body, with positive circles, negligible off it. -/
theorem IsStorey.exists_round_of_room (h : IsStorey J X C n P S) (hdim : finrank ℝ EM = 4)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hX : IsClosed X)
    (hor : ∀ d ∈ P, d.2.PreservesOrientation ν o)
    (hWc : IsPathConnected ((J.interior M \ X) \ storeyBody P S)) {U : Set M} (hU : IsOpen U)
    (hUc : IsPathConnected U) (hUW : U ⊆ (J.interior M \ X) \ storeyBody P S)
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U)
    (hneg : IsNegligible U (⋃ d ∈ P, d.2.support))
    (hnegW : IsNegligible ((J.interior M \ X) \ storeyBody P S) (⋃ d ∈ P, d.2.support))
    (hloops : ∀ (p : ↥U) (c : Path p p),
      (c.map (continuous_inclusion hUW)).Homotopic (Path.refl _))
    (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops U)
    (hDT : ∀ d ∈ P, ∃ T : DualTori J Uᶜ d.2, ∀ e ∈ P, e ≠ d → ∀ i p, T.torus i p ∉ e.2.support)
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ R : Round J X C n m, storeyBody R.caps R.body = storeyBody P S ∧
      (∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
        (R.circle k ∘ collarSwap) 0) ∧
      IsNegligible ((J.interior M \ X) \ storeyBody P S)
        (R.body ∪ (⋃ d, (R.plan d).fins) ∪ R.upperBody) := by
  obtain ⟨N, g, c, E, A, Q, hc0, hc1, hf, hr, hpairs, hsign, hA, hAT, hAcol, -, -, hrimE, -,
    hUAc, hWAc, -, hQ, hdiscs⟩ := h.exists_capDiscs hC hdim hX hor hWc hU hUc hUW hball hneg
      hnegW hnull hDT isOpen_univ (subset_univ _)
  refine h.exists_round_of_trimmed hdim hC hX hor hU hUW hball hnegW hloops g hc0 hc1.le hf hr
    hpairs hsign hA.isClosed hAT hAcol hrimE hUAc hWAc Q (hQ.trans inter_subset_right)
    (fun η₁ hη₁ => ?_) hm
  obtain ⟨η, D, j, hη, hle, -, htube, -, hself, hatt, hD, hcol, -, hnegD, hDT'⟩ := hdiscs η₁ hη₁
  exact ⟨η, hη, hle, htube, D, j, hself, hatt, hD, hcol, hnegD, hDT'⟩

end DiscEmbedding

end
