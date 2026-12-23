/-
Flat discs with null meridians from first stages whose sockets carry witnessed storeys.
-/
import Canon.Lemmas.DiscEmbedding.Main.PlacedMeridian
import Canon.Lemmas.DiscEmbedding.Tower.RimCircle
import Canon.Lemmas.DiscEmbedding.Tower.TowerModels

/-!
# Flat discs over a covering from witnessed root storeys

Let the first stages of collared discs have simply connected preimage of their complement in a
covering, and let their sockets carry storeys with witnesses that together are negligible there.
Then a fibre circle near each rim dies off the storeys and witnesses, the tower models may be
chosen off its null homotopy, and the flat discs made from them have null meridians.

## Main results

* `DiscEmbedding.exists_flatDiscs_of_witnessedStages`: the flat discs and their meridians.
-/

open Set Metric Function OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

/-- **Flat discs with null meridians from witnessed storeys on the sockets.** -/
theorem exists_flatDiscs_of_witnessedStages {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [T2Space M] [IsManifold (𝓡∂ 4) ∞ M]
    {Cov : Type*} [TopologicalSpace Cov] {p : Cov → M} (hp : IsCoveringMap p)
    (hsurj : Surjective p) (hN : IsNodeStep M) {ι : Type} [Finite ι] {n : ι → ℕ}
    {f : ι → Plane → M} {F : ι → Plane × Plane → M} {δ : ℝ}
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (hcol : IsCollared F δ) {b : ι → Bool}
    {P₀ : PairedDiscs (𝓡∂ 4) M ι} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀r : 16 * ε₀ ≤ P₀.radius)
    (hrim : ∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ →
      P₀.toFun i (x, v) = shrunkDisc (F i) δ (x, sheetFlip (b i) v))
    (hdisc : ∀ i, P₀.disc i = (fun x => shrunkDisc (F i) δ (x, 0)) '' closedBall 0 1)
    (htube : ∀ k ∈ P₀.couples, Disjoint (P₀.tubeCore ε₀ k) (collarUnion F δ))
    (hsc : IsSimplyConnected
      (p ⁻¹' ((𝓡∂ 4).interior M \ (collarUnion F δ ∪ ⋃ i, P₀.stage ε₀ i))))
    {C : (Σ i, Fin (n i) × Bool) → ℂ × ℂ → M} (hC : ∀ c, IsTube (𝓡∂ 4) circlePeriods (C c))
    {m : (Σ i, Fin (n i) × Bool) → ℕ}
    {P : (Σ i, Fin (n i) × Bool) → Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)}
    {S E : (Σ i, Fin (n i) × Bool) → Set M} (hm : ∀ c, 6 ≤ m c)
    (hS : ∀ c, IsStorey (𝓡∂ 4) (⋃ _ : Unit, range fun s : ℝ => C c ((s : ℂ), 0))
      (fun _ : Unit => C c) (m c) (P c) (S c))
    (hSX : ∀ c,
      S c ∩ (collarUnion F δ ∪ ⋃ i, P₀.stage ε₀ i) = range fun s : ℝ => C c ((s : ℂ), 0))
    (hE : ∀ c, IsCompact (E c) ∧ E c ⊆ (𝓡∂ 4).interior M ∧
      Disjoint (E c) ((collarUnion F δ ∪ ⋃ i, P₀.stage ε₀ i) ∪ storeyBody (P c) (S c)))
    (hloop : ∀ c W, IsOpen W → E c ⊆ W → W ⊆ (𝓡∂ 4).interior M →
      ∀ d ∈ P c, d.2.HasNullDoubleLoops W)
    (hsep : ∀ c d, c ≠ d →
      S c ∩ S d ⊆ collarUnion F δ ∪ ⋃ i, P₀.stage ε₀ i ∧ Disjoint (E c) (S d ∪ E d))
    (hside : ∃ r > (0 : ℝ), ∀ c z w, |z.im| < r → ‖w‖ < r →
      (C c (z, w) ∈ collarUnion F δ ∪ ⋃ i, P₀.stage ε₀ i → w.re ≤ 0) ∧
      ∀ d, d ≠ c → (C c (z, w) ∈ S d → w.re ≤ 0) ∧
        ∀ z' w', |z'.im| < r → ‖w'‖ < r → C c (z, w) = C d (z', w') → 0 < w.re → w'.re ≤ 0)
    (hcore : ∀ c (s : ℝ), C c ((s : ℂ), 0) ∉ collarUnion F δ)
    (hneg : IsNegligible ((𝓡∂ 4).interior M \ (collarUnion F δ ∪ ⋃ i, P₀.stage ε₀ i))
      (⋃ c, (S c ∪ E c)))
    (hmodel : ∃ a > (0 : ℝ), ∀ U, IsOpen U → (⋃ i, P₀.stage ε₀ i) ⊆ U → ∀ ε₁ > (0 : ℝ),
      ∃ ε ∈ Ioo 0 ε₁, ∃ (η : ℝ) (ψ : ι → ℂ × ℂ → M) (ζ ν : (Σ i, Fin (n i) × Bool) → ℝ),
        (0 < η ∧ η ≤ ε) ∧
        (∀ i, ContinuousOn (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i))) ∧
          InjOn (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i))) ∧
          MapsTo (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i)))
            (U ∩ (𝓡∂ 4).interior M) ∧
          (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ topRadius [] → ψ i (z, w) = P₀.toFun i (z, η • w)) ∧
          ∀ y ∈ blockDom (cellRadius []) (topRadius []) (rootHandle (n i)),
            ψ i y ∈ collarUnion F δ → ‖y.1‖ = 1) ∧
        (Pairwise fun i j => Disjoint
          (ψ i '' blockDom (cellRadius []) (topRadius []) (rootHandle (n i)))
          (ψ j '' blockDom (cellRadius []) (topRadius []) (rootHandle (n j)))) ∧
        (∀ c, 0 < ζ c ∧ ζ c * topRadius [] ≤ ε ∧ |ν c| = 1) ∧
        (∀ c s w, ‖w‖ ≤ topRadius [] →
          ψ c.1 (longMap (cellRadius []) (rootHandle (n c.1) c.2) (edgePoint s w)) =
            stateCollar (shiftCircle (C c) ε) (ζ c) s 0 (StageEmbedding.stageFibre (ν c) w)) ∧
        ∀ c z w, |z.im| ≤ a → ‖w‖ ≤ a →
          C c (z, w) ∈ ⋃ i, ψ i '' blockDom (cellRadius []) (topRadius []) (rootHandle (n i)) →
            w.re ≤ ε) :
    ∃ (e : ι → closedBall (0 : Plane) 1 × Plane → M) (r₁ : ℝ), 0 < r₁ ∧
      (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ i (s : sphere (0 : Plane) 1) (v : Plane), e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
        F i (s, r₁ • univUnitBall v)) ∧
      ∀ i, ∃ m : C(Circle,
          ↥(⋃ j, range fun x : closedBall (0 : Plane) 1 => e j (x, 0))ᶜ),
        (∀ z, (m z : M) =
          e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z)) ∧
        m.Nullhomotopic := by
  set X := collarUnion F δ
  have hXc : IsClosed X := (isCompact_collarUnion hF δ).isClosed
  have hW : IsCompact (⋃ c, (S c ∪ E c)) :=
    isCompact_iUnion fun c => (hS c).isCompact.union (hE c).1
  have hWX : Disjoint (⋃ c, (S c ∪ E c)) X := by
    refine disjoint_iUnion_left.2 fun c => disjoint_union_left.2 ⟨?_, ?_⟩
    · refine disjoint_left.2 fun y hy hyX => ?_
      obtain ⟨s, rfl⟩ := (hSX c).subset ⟨hy, Or.inl hyX⟩
      exact hcore c s hyX
    · exact (hE c).2.2.mono_right (subset_union_left.trans subset_union_left)
  obtain ⟨ρ, K, hρ, -, hρδ, hK, -, hKd, -, hseg⟩ := hcol.exists_null_rimCircles hF hp hsurj
    (hcol.eventually_snd_eq_zero_of_mem_stage hF P₀ hε₀ hε₀r htube hdisc) hsc hW hWX hneg
    zero_lt_one
  rw [disjoint_union_right] at hKd
  obtain ⟨η, Gs, R, κ, ⟨hη, hηρ⟩, hGs, hR, hκc, hκi, hκint, hκd, hκrim, hκoff⟩ :=
    exists_towerModels_of_witnesses hN hXc hK
      (fun i => P₀.isCompact_stage hε₀ hε₀r i) hKd.1 hC hm hS hSX hE
      (fun c => hKd.2.mono_right (subset_iUnion (fun d => S d ∪ E d) c))
      hloop hsep hside hmodel (half_pos hρ)
  obtain ⟨r', hr', hrim⟩ := hrim
  obtain ⟨e, he, hd, hb, hm'⟩ := exists_flatDiscs_nullMeridians hF hcol b hη
    (show η < ρ by linarith) hρδ hGs hR hκc hκi hκint hκd
    (fun i z w hz hw => (hκrim i z w hz hw).trans (hrim i z (η • w) (hz ▸ hr'.le)))
    (X₁ := X ∪ K) subset_union_left hκoff fun i => by
      obtain ⟨s, r₀, h0, h1, hK', m, hmz, hnull⟩ := hseg i
      exact ⟨s, r₀, h0, h1, fun r hr v hv => Or.inr (hK' r hr v hv),
        (ContinuousMap.inclusion (sdiff_subset_sdiff_left subset_union_right)).comp m,
        hmz, hnull.comp_right _⟩
  exact ⟨e, η / 2 * (3 / 8), by positivity, he, hd, hb, hm'⟩

end DiscEmbedding

end
