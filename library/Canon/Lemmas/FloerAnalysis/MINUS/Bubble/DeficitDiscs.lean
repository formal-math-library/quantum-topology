/-
The multiplicities of the discs in the windows and the points of concentration share the
multiplicity of the strips.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Deficit
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip

/-!
# The deficit for limits that are discs

When the limits in the windows are strip forms of discs that are holomorphic near the divisors,
the count of `sum_ncard_add_le` is made at a regular point of a small connected set that avoids
the finitely many points in the values of the limits at the points of concentration: the
multiplicities of the discs and the number of the points of concentration together are at most
the bound on the multiplicity of the strips.

## Main results

* `FloerAnalysis.Bubble.exists_isPreconnected_closure_avoid`: the small connected set.
* `FloerAnalysis.Bubble.sum_multiplicity_add_le`: the count.
-/

open Set Filter Metric
open HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Bubble

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [RiemannSurface S] [Nonempty S] in
/-- A non-empty open set of a surface contains, outside any given finite set, the closure of a
connected non-empty open set. -/
theorem exists_isPreconnected_closure_avoid [T2Space S] [CompactSpace S] {G : Set S}
    (hG : IsOpen G) (hne : G.Nonempty) {F : Set S} (hF : F.Finite) :
    ∃ P : Set S, IsOpen P ∧ P.Nonempty ∧ IsPreconnected P ∧ closure P ⊆ G \ F := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨p₁, hp₁⟩ := hne
  set φ := chartAt ℂ p₁
  obtain ⟨p₀, hp₀⟩ : (G \ F).Nonempty := by
    have hinf : (φ '' (φ.source ∩ G)).Infinite := infinite_of_mem_nhds (φ p₁)
      ((φ.isOpen_image_of_subset_source (φ.open_source.inter hG) inter_subset_left).mem_nhds
        ⟨p₁, ⟨mem_chart_source ℂ p₁, hp₁⟩, rfl⟩)
    obtain ⟨_, ⟨q, hq, rfl⟩, hqF⟩ := hinf.exists_notMem_finite (hF.image φ)
    exact ⟨q, hq.2, fun h => hqF (mem_image_of_mem φ h)⟩
  obtain ⟨K, hK, hKc, hKsub⟩ :=
    exists_mem_nhds_isClosed_subset ((hG.sdiff hF.isClosed).mem_nhds hp₀)
  have hmem : p₀ ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  exact ⟨connectedComponentIn (interior K) p₀, isOpen_interior.connectedComponentIn,
    ⟨p₀, mem_connectedComponentIn hmem⟩, isPreconnected_connectedComponentIn,
    (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hKc).trans hKsub⟩

variable [CompactSpace S] {d : ℕ}

/-- **The deficit for discs.**  With windows whose limits are strip forms of discs `v j`, of
multiplicity `n j` in the connected set `G`, the sum of the multiplicities and of the numbers of
the points of concentration is at most the bound `m` on the crossings of the strips. -/
theorem sum_multiplicity_add_le {κ W : Type*} [Fintype κ] [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)
    {a b : Fin d → Set S} {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    {f : ℕ → ℝ × ℝ → SymmetricProductSpace S d}
    {J : ℕ → ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hf : ∀ i, IsStripSolution (torus b) (torus a) (J i) univ (f i))
    (hJ : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ V, ∀ ξ : Fin d → ℂ,
      J i z x ξ = Complex.I • ξ)
    {G : Set S} (hG : IsOpen G) (hGne : G.Nonempty)
    (hGV : ∀ p ∈ G, ∀ t : Fin d → S, (∃ j, t j = p) → SymmetricProductSpace.mk t ∈ V)
    (hGab : ∀ p ∈ G, ∀ k, p ∉ a k ∧ p ∉ b k) {m : ℕ}
    (hm : ∀ i, ∀ p ∈ G,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ SymmetricProductSpace.points (f i z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          p ∈ SymmetricProductSpace.points (f i z)}.ncard ≤ m)
    {c : ℕ → κ → ℝ} (hc : Pairwise fun i j => Tendsto (fun k => |c k i - c k j|) atTop atTop)
    {B : κ → Set (ℝ × ℝ)} (hB : ∀ j, (B j).Finite)
    (hBS : ∀ j, B j ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    {x y : κ → SymmetricProductSpace S d}
    {ψ : ∀ j, WhitneyClass (torus a) (torus b) (x j) (y j)}
    {v : κ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hwd : ∀ j, IsWhitneyDisk (torus a) (torus b) (x j) (y j) (v j))
    (hcls : ∀ j, Quot.mk _ ⟨v j, hwd j⟩ = ψ j) (hhol : ∀ j, IsHolomorphicIn V (v j))
    {n : κ → ℤ}
    (hn : ∀ j, ∀ p ∈ G, HasClassMultiplicity SymmetricProductSpace.mk a b p (ψ j) (n j))
    (hlim : ∀ j, TendstoLocallyUniformlyOn (fun k z => e (shiftTime (f k) (c k j) z))
      (fun z => e (stripForm (v j) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B j))
    (hmeet : ∀ N ⊆ G, IsOpen N → N.Nonempty → ∀ j, ∀ z ∈ B j, ∀ δ > 0, ∀ᶠ k in atTop,
      ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        ∃ p ∈ N, p ∈ SymmetricProductSpace.points (shiftTime (f k) (c k j) y))
    (hreg : ∀ N ⊆ G, IsOpen N → N.Nonempty → ∃ p ∈ N, ∀ j,
      n j ≤ ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        p ∈ SymmetricProductSpace.points (stripForm (v j) z)}.ncard : ℤ)) :
    ∑ j, (n j + (B j).ncard) ≤ m := by
  set F : Set S := ⋃ j, ⋃ z ∈ B j, {q | q ∈ SymmetricProductSpace.points (stripForm (v j) z)}
  have hF : F.Finite := finite_iUnion fun j => (hB j).biUnion fun z _ => Multiset.finite_toSet _
  obtain ⟨P, hPo, hPne, hPc, hPsub⟩ := exists_isPreconnected_closure_avoid hG hGne hF
  have hPG : P ⊆ G := fun p hp => (hPsub (subset_closure hp)).1
  obtain ⟨p, hp, hcount⟩ := hreg P hPG hPo hPne
  have hfin : ∀ j, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (stripForm (v j) z)}.Finite := fun j =>
    (finite_and_ncard_preimage_le hV (fun k => (hGab p (hPG hp) k).1)
      (fun k => (hGab p (hPG hp) k).2) (hGV p (hPG hp)) (hn j p (hPG hp)) (hwd j) (hcls j)
      (hhol j)).1
  have h := sum_ncard_add_le he hV hf hJ hPc (fun q hq => hGV q (hPG hq))
    (fun q hq => hGab q (hPG hq)) (fun i q hq => hm i q (hPG hq)) hc hB hBS
    (g := fun j => stripForm (v j)) (fun j => StripDisc.continuousOn_stripForm (v j)) hlim
    (fun j z hz q hq hqz => (hPsub hq).2 (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, hz, hqz⟩⟩))
    (fun _ => subset_rfl) (hmeet P hPG hPo hPne) hp hfin
  refine le_trans (Finset.sum_le_sum fun j _ => add_le_add_left (hcount j) _) ?_
  exact_mod_cast h

end FloerAnalysis.Bubble
