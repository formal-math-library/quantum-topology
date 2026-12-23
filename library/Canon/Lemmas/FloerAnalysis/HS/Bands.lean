/-
Disjoint bands about finitely many disjoint circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand

/-!
# Disjoint bands about a family of circles

Finitely many pairwise disjoint embedded circles on a σ-compact Riemann surface have band
coordinates with pairwise disjoint images, avoiding any closed set off the circles.

## Main result

* `FloerAnalysis.exists_bands`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [SigmaCompactSpace S]

/-- **Disjoint bands.**  For finitely many pairwise disjoint smooth closed curves with non-zero
velocity, injective up to the period, and a closed set `K` off them there are band coordinates
about the curves whose strips `|t| < 1` have pairwise disjoint images, off `K`. -/
theorem exists_bands {ι : Type*} [Finite ι] {γ : ι → ℝ → S}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hper : ∀ i, Periodic (γ i) (2 * Real.pi)) (hne : ∀ i s, curveVelocity (γ i) s ≠ 0)
    (hinj : ∀ i s t, γ i s = γ i t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    {K : Set S} (hK : IsClosed K) (hKγ : ∀ i, Disjoint (range (γ i)) K) :
    ∃ G : ι → ℝ × ℝ → S, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i)) ∧
      (∀ i s t, G i (s + 2 * Real.pi, t) = G i (s, t)) ∧ (∀ i s, G i (s, 0) = γ i s) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 →
        G i p ∉ K ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i) p) ∧
      (∀ i (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G i q →
        p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) ∧
      ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j := by
  have hc : ∀ i, IsCompact (range (γ i)) := fun i => by
    have h := isCompact_Icc.image (hγ i).continuous (s := Icc 0 (0 + 2 * Real.pi))
    rwa [(hper i).image_Icc Real.two_pi_pos 0] at h
  have hsep : ∀ i j, i ≠ j → ∃ V W : Set S, IsOpen V ∧ IsOpen W ∧ range (γ i) ⊆ V ∧
      range (γ j) ⊆ W ∧ Disjoint V W := fun i j hij =>
    SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hdis hij)
  classical
  choose! V W hV hW hγV hγW hVW using hsep
  have key : ∀ i, ∃ U : Set S, IsOpen U ∧ range (γ i) ⊆ U ∧ U ⊆ Kᶜ ∧
      ∀ j, j ≠ i → U ⊆ V i j ∩ W j i := by
    intro i
    refine ⟨Kᶜ ∩ ⋂ j : {j // j ≠ i}, V i j ∩ W j i, hK.isOpen_compl.inter
      (isOpen_iInter_of_finite fun j => (hV i j (Ne.symm j.2)).inter (hW j i j.2)),
      fun x hx => ⟨fun hxK => disjoint_left.1 (hKγ i) hx hxK,
        mem_iInter.2 fun j => ⟨hγV i j (Ne.symm j.2) hx, hγW j i j.2 hx⟩⟩,
      inter_subset_left, fun j hj x hx => mem_iInter.1 hx.2 ⟨j, hj⟩⟩
  choose U hU hγU hUK hUVW using key
  choose G hG hGper hG0 hGloc hGinj using fun i =>
    exists_band (hγ i) (hper i) (hne i) (hinj i) (hU i) (fun s => hγU i (mem_range_self s))
  refine ⟨G, hG, hGper, hG0, fun i p hp => ⟨hUK i (hGloc i p hp).1, (hGloc i p hp).2⟩, hGinj,
    fun i j p q hp hq h => ?_⟩
  by_contra hij
  have h1 := (hUVW i j (Ne.symm hij) (hGloc i p hp).1).1
  have h2 := (hUVW j i hij (hGloc j q hq).1).2
  rw [← h] at h2
  exact disjoint_left.1 (hVW i j hij) h1 h2

end FloerAnalysis

end
