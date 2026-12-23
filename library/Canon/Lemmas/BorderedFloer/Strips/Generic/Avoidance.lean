/-
A piece of non-positive index forbids the curves of a stratum.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Exclusion
import Canon.Lemmas.BorderedFloer.Strips.Generic.RegularPiece
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Directions

/-!
# Avoidance of a stratum

Let a Banach space carry a piece of zeros at a pair of a structure and a member of a stratum,
near which a derivative that is onto is bijective, and let the members of the stratum near that
pair be values of small zeros.  A smaller piece then has no stratum member near the pair over a
structure for which all of it is regular.

## Main results

* `BorderedFloer.Strips.exists_piece_avoiding`: the smaller piece.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis Function

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {W L : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [SecondCountableTopology W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **The piece that avoids a stratum.** -/
theorem exists_piece_avoiding (t : StratumType H) (J₀ : H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {F : H.structuresSplitOver V → W → L} {D : H.structuresSplitOver V → W → W →L[ℝ] L}
    {w₀ : W} {U : Set W} (hU : IsOpen U) (hF : ∀ K, ContDiffOn ℝ 1 (F K) U)
    (hd : ∀ K, ∀ η ∈ U, HasFDerivAt (F K) (D K η) η)
    {N : Set (H.structuresSplitOver V)} (hN : N ∈ 𝓝 J₀) {δ : ℝ} (hδ : 0 < δ)
    (hδU : closedBall w₀ δ ⊆ U)
    (hpiece : ∀ piece : H.structuresSplitOver V → Set W,
      (piece = fun K => {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0}) →
      (∀ K, IsCompact (piece K)) ∧ TR.IsSeqCompactFamily piece ∧
        TR.IsRegularityOpen piece (fun K η => Surjective (D K η)) ∧
        ∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
          ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
            TR.IsNullSingularAt piece (fun K η => Surjective (D K η)) (directionFamily K Y) η')
    (hbij : ∀ᶠ a : H.structuresSplitOver V × W in 𝓝 (J₀, w₀),
      Surjective (D a.1 a.2) → Bijective (D a.1 a.2))
    [RegularSpace (H.structuresSplitOver V)]
    (Φ : W → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V ×
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (J₀, w),
      q.2 ∈ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) →
        ∃ η ∈ closedBall w₀ r, F q.1 η = 0 ∧ Φ η = q.2) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (J₀, w),
        (∀ η ∈ piece q.1, Reg q.1 η) →
          q.2 ∉ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
  obtain ⟨N₁, hN₁, U₁, hU₁, hprod⟩ := mem_nhds_prod_iff.1 hbij
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hU₁ (closedBall_mem_nhds w₀ hδ))
  obtain ⟨N₂, hN₂, hN₂c, hN₂sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hN hN₁)
  obtain ⟨hc, hc1, hc2, hc3⟩ := hpiece _ rfl
  obtain ⟨h1, h2, h3⟩ := restrict_piece (fun K {_} Y => directionFamily K Y) hc1 hc2 hc3
    (hN₂c.prod Metric.isClosed_closedBall)
  set piece : H.structuresSplitOver V → Set W := fun K =>
    {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0} ∩ {η | (K, η) ∈ N₂ ×ˢ closedBall w₀ r}
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, piece,
    fun K η => Surjective (D K η), h1, h2, h3, ?_⟩
  obtain ⟨O, hOsub, hO, hO0⟩ := eventually_nhds_iff.1
    ((hcover r hr).and ((continuous_fst.tendsto (J₀, w)).eventually
      (eventually_mem_nhds_iff.2 hN₂)))
  refine eventually_nhds_iff.2 ⟨O, fun q hq hreg hmem => ?_, hO, hO0⟩
  have hqN : q.1 ∈ N₂ := mem_of_mem_nhds (hOsub q hq).2
  have hK : IsCompact (piece q.1) := by
    by_cases hK : q.1 ∈ N₂
    · rw [show piece q.1 = {η | q.1 ∈ N ∧ η ∈ closedBall w₀ δ ∧ F q.1 η = 0} ∩ closedBall w₀ r from
        Set.ext fun η => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hK, h.2⟩⟩]
      exact (hc q.1).inter_right isClosed_closedBall
    · exact absurd hqN hK
  obtain ⟨η, hη, hnot⟩ := not_bijective_piece hmem hU (hF q.1) hK
    (fun η h => hδU h.1.2.1) (fun η h => h.1.2.2) Φ (by
      refine eventually_nhds_iff.2 ⟨{w' | (q.1, w') ∈ O}, fun w' hw' hin => ?_,
        hO.preimage (continuous_const.prodMk continuous_id), hq⟩
      obtain ⟨η, hη, h0, he⟩ := (hOsub _ hw').1 hin
      exact ⟨η, ⟨⟨(hN₂sub hqN).1, (hrU hη).2, h0⟩, hqN, hη⟩, he⟩)
  refine hnot ?_
  rw [(hd q.1 η (hδU hη.1.2.1)).fderiv]
  exact hprod (mk_mem_prod (hN₂sub hqN).2 (hrU hη.2.2).1) (hreg η hη)

end BorderedFloer.Strips
