/-
Tower models on the stages of paired discs with witnessed storeys on their sockets.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar
import Canon.Lemmas.DiscEmbedding.Tower.RootSockets
import Canon.Lemmas.DiscEmbedding.Tower.RootStageData
import Canon.Lemmas.DiscEmbedding.Tower.TowerModels

/-!
# Towers on the stages of paired discs

Let the stages of paired discs attached to a closed set have frames at their turned sockets, and
let each socket carry a storey with a compact witness, meeting one another only in the stages.
Given a node step, extension steps, good first blocks and maps of their models follow: disjoint,
thin fibres of the discs over the circles, and off the closed set and any given compact set
elsewhere.

## Main results

* `DiscEmbedding.PairedDiscs.exists_towerModels_of_sockets`: the models.
* `DiscEmbedding.PairedDiscs.exists_towerModels_of_storeys`: the same with the sockets of the two
  sides numbered apart.
* `DiscEmbedding.IsCollared.exists_rimBox`: near their rims shrunk discs meet half collars only on
  the rims.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open StageEmbedding StageHandle

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [T2Space M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- **Towers on the stages of paired discs.** The sockets are numbered by `f`, a couple and a side
each; on each stands a storey `S` with witness `E`. -/
theorem PairedDiscs.exists_towerModels_of_sockets (hN : IsNodeStep M) {ι : Type} [Finite ι]
    (P : PairedDiscs (𝓡∂ 4) M ι) {ε δ : ℝ} (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube (𝓡∂ 4) circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    {X K : Set M} (hXc : IsClosed X) (hX : P.AttachedTo X)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X)
    (hXrim : ∃ a > (0 : ℝ), ∀ i x v, P.toFun i (x, v) ∈ X → 1 - a ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ a →
      ‖x‖ = 1)
    (hK : IsCompact K) (hKSt : Disjoint K (⋃ i, P.stage ε i))
    {n : ι → ℕ} {f : (Σ i, Fin (n i) × Bool) → {k // k ∈ P.couples} × Bool} (hf : Injective f)
    (j : (Σ i, Fin (n i) × Bool) → ℤ)
    {e : ι → ℝ} {c : ι → Bool → ℝ} {φ : ι → Bool → ℝ → ℝ} {N : ι → M × ℂ → M} {κ : ι → ℝ}
    (hF : ∀ i, IsStageFrame (𝓡∂ 4) (P.toFun i) (e i)
      (fun l s => P.turnedSocket ε δ (j ⟨i, (l, s)⟩) (f ⟨i, (l, s)⟩).2 (f ⟨i, (l, s)⟩).1)
      (c i) (φ i) (P.stage ε i) (N i) (κ i))
    (hplanar : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (L : Bool → ℝ → ℝ) (β : Fin (n i) → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
        (∀ s, IsTurn (c i s) (φ i s) η (L s)) ∧
        (∀ l, ContinuousOn (β l) SaddleBlock.surface ∧ InjOn (β l) SaddleBlock.surface ∧
          ∀ s t y, |y| ≤ 1 → β l (bandPoint L s t y) =
            P.turnedSocket ε δ (j ⟨i, (l, s)⟩) (f ⟨i, (l, s)⟩).2 (f ⟨i, (l, s)⟩).1
              (⟨t, holeLevel s * (η * y)⟩, 0)) ∧
        IsPlanarMap (P.toFun i) (P.stage ε i) (κ i) η β θ)
    {m : (Σ i, Fin (n i) × Bool) → ℕ}
    {Q : (Σ i, Fin (n i) × Bool) → Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)}
    {S E : (Σ i, Fin (n i) × Bool) → Set M} (hm : ∀ a, 6 ≤ m a)
    (hS : ∀ a, IsStorey (𝓡∂ 4)
      (⋃ _ : Unit, range fun t : ℝ => P.turnedSocket ε δ (j a) (f a).2 (f a).1 ((t : ℂ), 0))
      (fun _ : Unit => P.turnedSocket ε δ (j a) (f a).2 (f a).1) (m a) (Q a) (S a))
    (hSX : ∀ a, S a ∩ (X ∪ ⋃ i, P.stage ε i) =
      range fun t : ℝ => P.turnedSocket ε δ (j a) (f a).2 (f a).1 ((t : ℂ), 0))
    (hE : ∀ a, IsCompact (E a) ∧ E a ⊆ (𝓡∂ 4).interior M ∧
      Disjoint (E a) ((X ∪ ⋃ i, P.stage ε i) ∪ storeyBody (Q a) (S a)))
    (hKW : ∀ a, Disjoint K (S a ∪ E a))
    (hloop : ∀ a W, IsOpen W → E a ⊆ W → W ⊆ (𝓡∂ 4).interior M →
      ∀ d ∈ Q a, d.2.HasNullDoubleLoops W)
    (hsep : ∀ a b, a ≠ b → S a ∩ S b ⊆ X ∪ ⋃ i, P.stage ε i ∧ Disjoint (E a) (S b ∪ E b))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (η : ℝ) (G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop)
      (R : ι → ∀ k, RootPiece k) (μ : ι → ℂ × ℂ → M),
      (0 < η ∧ η ≤ δ₀) ∧ (∀ i, IsExtensionStep (G i)) ∧ (∀ i k, (R i k).IsGood (G i)) ∧
      (∀ i, ContinuousOn (μ i) (R i rootChambers).model) ∧
      (∀ i, InjOn (μ i) (R i rootChambers).model) ∧
      (∀ i, MapsTo (μ i) (R i rootChambers).model ((𝓡∂ 4).interior M)) ∧
      (Pairwise fun i j =>
        Disjoint (μ i '' (R i rootChambers).model) (μ j '' (R j rootChambers).model)) ∧
      (∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 → μ i (z, w) = P.toFun i (z, η • w)) ∧
      ∀ i, ∀ y ∈ (R i rootChambers).model, μ i y ∈ X ∪ K → ‖y.1‖ = 1 := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hC : ∀ a, IsTube (𝓡∂ 4) circlePeriods
      (P.turnedSocket ε δ (j a) (f a).2 (f a).1) := fun a =>
    (P.turnedSocket_spec (hsock (f a).1 (f a).2) (j a)).1
  refine exists_towerModels_of_witnesses hN hXc hK (fun i => P.isCompact_stage hε h16 i) hKSt hC hm
    hS hSX hE hKW hloop hsep
    (P.exists_turnedSocket_sides hε hεr hXc hX htube hδ hδr hsock hf j
      (fun a => (hS a).isCompact.isClosed) (fun a => (hSX a).subset) fun a => ?_)
    (P.exists_stageModels hε h16 hXc hX htube hXrim
      (C := fun a => P.turnedSocket ε δ (j a) (f a).2 (f a).1) hF hplanar) hδ₀
  obtain ⟨r, hr, h⟩ := (hS a).exists_collar (fun _ => hC a) ()
  exact ⟨r, hr, fun z w hz hw hmem => (h z w hz hw hmem).2.2⟩

/-- **Towers on first stages from witnessed storeys on the sockets.** -/
theorem PairedDiscs.exists_towerModels_of_storeys (hN : IsNodeStep M) {ι : Type} [Finite ι]
    (P : PairedDiscs (𝓡∂ 4) M ι) {ε δ : ℝ} (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube (𝓡∂ 4) circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    {X : Set M} (hXc : IsClosed X) (hX : P.AttachedTo X)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X)
    (hXrim : ∃ a > (0 : ℝ), ∀ i x v, P.toFun i (x, v) ∈ X → 1 - a ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ a →
      ‖x‖ = 1)
    (j : Bool → {k // k ∈ P.couples} → ℤ)
    {n : ι → ℕ} {f : (Σ i, Fin (n i) × Bool) → {k // k ∈ P.couples} × Bool} (hf : Injective f)
    {e : ι → ℝ} {c : ι → Bool → ℝ} {φ : ι → Bool → ℝ → ℝ} {N : ι → M × ℂ → M} {κ : ι → ℝ}
    (hF : ∀ i, IsStageFrame (𝓡∂ 4) (P.toFun i) (e i)
      (fun l s => P.turnedSocket ε δ (j (f ⟨i, (l, s)⟩).2 (f ⟨i, (l, s)⟩).1) (f ⟨i, (l, s)⟩).2
        (f ⟨i, (l, s)⟩).1)
      (c i) (φ i) (P.stage ε i) (N i) (κ i))
    (hplanar : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (L : Bool → ℝ → ℝ) (β : Fin (n i) → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
        (∀ s, IsTurn (c i s) (φ i s) η (L s)) ∧
        (∀ l, ContinuousOn (β l) SaddleBlock.surface ∧ InjOn (β l) SaddleBlock.surface ∧
          ∀ s t y, |y| ≤ 1 → β l (bandPoint L s t y) =
            P.turnedSocket ε δ (j (f ⟨i, (l, s)⟩).2 (f ⟨i, (l, s)⟩).1) (f ⟨i, (l, s)⟩).2
              (f ⟨i, (l, s)⟩).1 (⟨t, holeLevel s * (η * y)⟩, 0)) ∧
        IsPlanarMap (P.toFun i) (P.stage ε i) (κ i) η β θ)
    {m : ℕ} (hm : 6 ≤ m)
    {S E : {k // k ∈ P.couples} ⊕ {k // k ∈ P.couples} → Set M}
    {Q : {k // k ∈ P.couples} ⊕ {k // k ∈ P.couples} →
      Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)}
    (hwit : (∀ a, IsStorey (𝓡∂ 4)
        (⋃ _ : Unit, range fun t : ℝ => (Sum.elim (fun k => P.turnedSocket ε δ (j true k) true k)
          (fun k => P.turnedSocket ε δ (j false k) false k) a) ((t : ℂ), 0))
        (fun _ : Unit => (Sum.elim (fun k => P.turnedSocket ε δ (j true k) true k)
          (fun k => P.turnedSocket ε δ (j false k) false k) a)) m (Q a) (S a)) ∧
      (∀ a, S a ∩ (X ∪ ⋃ i, P.stage ε i) =
        range fun t : ℝ => (Sum.elim (fun k => P.turnedSocket ε δ (j true k) true k)
          (fun k => P.turnedSocket ε δ (j false k) false k) a) ((t : ℂ), 0)) ∧
      (∀ a, IsCompact (E a) ∧ E a ⊆ (𝓡∂ 4).interior M ∧
        Disjoint (E a) ((X ∪ ⋃ i, P.stage ε i) ∪ storeyBody (Q a) (S a))) ∧
      (∀ a W, IsOpen W → E a ⊆ W → W ⊆ (𝓡∂ 4).interior M →
        ∀ d ∈ Q a, d.2.HasNullDoubleLoops W) ∧
      ∀ a b, a ≠ b → S a ∩ S b ⊆ X ∪ ⋃ i, P.stage ε i ∧ Disjoint (E a) (S b ∪ E b))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (η : ℝ) (G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop)
      (R : ι → ∀ k, RootPiece k) (μ : ι → ℂ × ℂ → M),
      (0 < η ∧ η ≤ δ₀) ∧ (∀ i, IsExtensionStep (G i)) ∧ (∀ i k, (R i k).IsGood (G i)) ∧
      (∀ i, ContinuousOn (μ i) (R i rootChambers).model) ∧
      (∀ i, InjOn (μ i) (R i rootChambers).model) ∧
      (∀ i, MapsTo (μ i) (R i rootChambers).model ((𝓡∂ 4).interior M)) ∧
      (Pairwise fun i j =>
        Disjoint (μ i '' (R i rootChambers).model) (μ j '' (R j rootChambers).model)) ∧
      (∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 → μ i (z, w) = P.toFun i (z, η • w)) ∧
      ∀ i, ∀ y ∈ (R i rootChambers).model, μ i y ∈ X → ‖y.1‖ = 1 := by
  let g : (Σ i, Fin (n i) × Bool) → {k // k ∈ P.couples} ⊕ {k // k ∈ P.couples} :=
    fun a => if (f a).2 then Sum.inl (f a).1 else Sum.inr (f a).1
  have hgC : ∀ a, Sum.elim (fun k => P.turnedSocket ε δ (j true k) true k)
      (fun k => P.turnedSocket ε δ (j false k) false k) (g a) =
        P.turnedSocket ε δ (j (f a).2 (f a).1) (f a).2 (f a).1 := fun a => by
    simp only [g]
    cases (f a).2 <;> rfl
  have hback : ∀ a, Sum.elim (fun k => (k, true)) (fun k => (k, false)) (g a) = f a := fun a => by
    simp only [g]
    generalize f a = x
    rcases x with ⟨k, _ | _⟩ <;> rfl
  have hg : Injective g := fun a b hab => hf ((hback a).symm.trans
    ((congrArg (Sum.elim _ _) hab).trans (hback b)))
  obtain ⟨hS, hSX, hE, hloop, hsep⟩ := hwit
  obtain ⟨η, G, R, μ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    P.exists_towerModels_of_sockets hN hε hεr hδ hδr hsock hXc hX htube hXrim
      (K := ∅) isCompact_empty (empty_disjoint _) hf (fun a => j (f a).2 (f a).1) hF hplanar
      (m := fun _ => m) (Q := fun a => Q (g a)) (S := fun a => S (g a)) (E := fun a => E (g a))
      (fun _ => hm) (fun a => hgC a ▸ hS (g a)) (fun a => hgC a ▸ hSX (g a))
      (fun a => hE (g a)) (fun a => empty_disjoint _) (fun a => hloop (g a))
      (fun a b hab => hsep _ _ (hg.ne hab)) hδ₀
  exact ⟨η, G, R, μ, h1, h2, h3, h4, h5, h6, h7, h8, fun i y hy hyX => h9 i y hy (Or.inl hyX)⟩

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Discs which near their rims are shrunk discs meet the half collars there only on the rims. -/
theorem IsCollared.exists_rimBox {ι : Type} {F : ι → Plane × Plane → M} {δ : ℝ}
    (h : IsCollared F δ) (P : PairedDiscs (𝓡∂ 4) M ι) {b : ι → Bool}
    (hrim : ∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ →
      P.toFun i (x, v) = shrunkDisc (F i) δ (x, sheetFlip (b i) v)) :
    ∃ a > (0 : ℝ), ∀ i x v, P.toFun i (x, v) ∈ collarUnion F δ → 1 - a ≤ ‖x‖ → ‖x‖ ≤ 1 →
      ‖v‖ ≤ a → ‖x‖ = 1 := by
  obtain ⟨r', hr', hrim⟩ := hrim
  refine ⟨min (δ / 2) (1 - r'), lt_min (half_pos h.pos) (by linarith),
    fun i x v hm h1 h2 hv => ?_⟩
  rw [hrim i x v (by linarith [min_le_right (δ / 2) (1 - r')])] at hm
  refine (h.shrunkDisc_mem_collarUnion_iff i h2 ?_).1 hm
  rw [PlumbedDiscs.norm_sheetFlip]
  exact hv.trans (min_le_left _ _)

end DiscEmbedding
