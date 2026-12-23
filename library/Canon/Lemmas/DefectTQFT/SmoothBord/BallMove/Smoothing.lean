/-
Smooth families of functions in the normal form of an exchange.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Normal
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.Largest.Deformation
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel

/-!
# Smoothing of an exchange in normal form

Two families of functions in the normal form of an exchange agree outside a ball, and near this ball
they are smooth.  So both are made smooth at once, by deformations outside a larger ball.

## Main result

* `Manifold.IsRaised.exists_smooth`
-/

open Set Filter Topology Metric
open OrientedStratified (Euc)
open scoped Manifold ContDiff

namespace Manifold

open DefectTQFT (raisedFunctions)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {n N : ℕ} {G G' : M → Fin N → ℝ} {i : Euc n → M}
  {q : Fin (n + 2) ↪o Fin N} {p : Fin (n + 2) → Euc n} {h h' : Fin (n + 2) → ℝ} {r : ℝ}

theorem IsRaised.contMDiffAt (hG : IsRaised r G i q p h) {z : Euc n} (hz : z ∈ ball 0 r)
    (hi : IsLocalDiffeomorphAt (𝓡 n) I ∞ i z) : ContMDiffAt I 𝓘(ℝ, Fin N → ℝ) ∞ G (i z) := by
  refine hi.contMDiffAt_of_comp (contMDiffAt_pi_space.2 fun w => ?_)
  by_cases hw : w ∈ range q
  · obtain ⟨v, rfl⟩ := hw
    obtain ⟨a, ha⟩ := hG.1
    have h1 : ContDiff ℝ ∞ fun y => a + raisedFunctions p h y v := contDiff_const.add <|
      (innerSL ℝ (p v)).contDiff.add ((DefectTQFT.ballBump n).contDiff.mul contDiff_const)
    exact h1.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (mem_of_superset (isOpen_ball.mem_nhds hz) fun y hy => ha y hy v)
  · obtain ⟨b, hb⟩ := hG.2 w hw
    exact contMDiffAt_const.congr_of_eventuallyEq
      (mem_of_superset (isOpen_ball.mem_nhds hz) fun y hy => (hb y hy).1)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {U : Set M}

/-- Two families in the normal form of an exchange are smoothed at once, without a change in a
smaller ball. -/
theorem IsRaised.exists_smooth (hU : IsOpen U) (hUI : U ⊆ I.interior M) (hs : IsSmoothable I U G)
    {r' : ℝ} (hr' : 2 / 3 ≤ r') (hrr : r' < r)
    (hi : ∀ z ∈ ball 0 r, IsLocalDiffeomorphAt (𝓡 n) I ∞ i z) (hG : IsRaised r G i q p h)
    (hG' : IsRaised r G' i q p h') (heq : ∀ y ∉ i '' closedBall 0 (2 / 3), G' y = G y) :
    ∃ l l' : M → Fin N → ℝ, ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l ∧ ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l' ∧
      IsDeformation I U G l ∧ IsDeformation I U G' l' ∧ IsRaised r' l i q p h ∧
      IsRaised r' l' i q p h' ∧ ∀ y ∉ i '' closedBall 0 (2 / 3), l' y = l y := by
  have hc (t : ℝ) (ht : t < r) : IsClosed (i '' closedBall 0 t) :=
    ((isCompact_closedBall 0 t).image_of_continuousOn fun z hz =>
      (hi z (closedBall_subset_ball ht hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hO := isOpen_image_of_forall_isLocalDiffeomorphAt isOpen_ball hi
  obtain ⟨l, l', hl, hl', hGl, hGl', hB, hll⟩ := hs.exists_isDeformation_pair (F' := G') hU hUI
    (hc (2 / 3) (hr'.trans_lt hrr)) (hc r' hrr) hO (image_mono (closedBall_subset_closedBall hr'))
    (image_mono (closedBall_subset_ball hrr)) (fun _ ⟨z, hz, hx⟩ => hx ▸
      ⟨hG.contMDiffAt hz (hi z hz), hG'.contMDiffAt hz (hi z hz)⟩) heq
  have hmem {z} (hz : z ∈ ball (0 : Euc n) r') : i z ∈ i '' closedBall 0 r' :=
    mem_image_of_mem i (ball_subset_closedBall hz)
  have hsub {z} (hz : z ∈ ball (0 : Euc n) r') : z ∈ ball (0 : Euc n) r :=
    ball_subset_ball hrr.le hz
  obtain ⟨⟨a, ha⟩, hb⟩ := hG
  obtain ⟨⟨a', ha'⟩, hb'⟩ := hG'
  refine ⟨l, l', hl, hl', hGl, hGl', ⟨⟨a, fun z hz v => ?_⟩, fun w hw => ?_⟩,
    ⟨⟨a', fun z hz v => ?_⟩, fun w hw => ?_⟩, hll⟩
  · rw [(hB _ (hmem hz)).1, ha z (hsub hz)]
  · obtain ⟨b, hb⟩ := hb w hw
    exact ⟨b, fun z hz => by simpa only [(hB _ (hmem hz)).1] using hb z (hsub hz)⟩
  · rw [(hB _ (hmem hz)).2, ha' z (hsub hz)]
  · obtain ⟨b, hb⟩ := hb' w hw
    exact ⟨b, fun z hz => by simpa only [(hB _ (hmem hz)).2] using hb z (hsub hz)⟩

end Manifold
