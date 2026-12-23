import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedFrame
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.SocketTurn

/-!
# The stages of paired discs, numbered

The couples of paired discs are numbered within their stages, and each socket circle receives the
slot opposite its own.  Then every stage has a frame, and for small sizes turns along the sockets
and the crosses of its couples.

## Main results

* `DiscEmbedding.PairedDiscs.exists_pairedNumbering`: the numbering.
* `DiscEmbedding.PairedDiscs.eventually_exists_pairedCross`: turns and crosses.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PairedDiscs

open StageEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {P : PairedDiscs J M ι} {ε δ : ℝ} {i : ι}

/-- **The numbering.** The sockets of paired discs are the slots of their couples, counted within
the stages. -/
theorem exists_pairedNumbering (P : PairedDiscs J M ι) :
    ∃ (n : ι → ℕ) (q : ∀ i, Fin (n i) → {k // k ∈ P.couples}),
      (∀ i a, (q i a).1.1.1 = i) ∧ (∀ i, Injective (q i)) ∧
      (∀ i, ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q i a).1 = k) ∧
      Bijective fun x : Σ i, Fin (n i) × Bool => (q x.1 x.2.1, !x.2.2) := by
  have he : ∀ i, ∃ n : ℕ, Nonempty ({k : {k // k ∈ P.couples} // k.1.1.1 = i} ≃ Fin n) := fun i =>
    Finite.exists_equiv_fin _
  choose n e using he
  let q : ∀ i, Fin (n i) → {k // k ∈ P.couples} := fun i a => ((e i).some.symm a).1
  have hq : ∀ i a, (q i a).1.1.1 = i := fun i a => ((e i).some.symm a).2
  have hqi : ∀ i, Injective (q i) := fun i =>
    Subtype.val_injective.comp (e i).some.symm.injective
  have hall : ∀ i, ∀ k (h : k ∈ P.couples), k.1.1 = i → ∃ a, q i a = ⟨k, h⟩ := fun i k h hi =>
    ⟨(e i).some ⟨⟨k, h⟩, hi⟩, by simp [q]⟩
  refine ⟨n, q, hq, hqi, fun i k h hi => (hall i k h hi).imp fun a ha => congrArg Subtype.val ha,
    ?_, ?_⟩
  · rintro ⟨i, a, s⟩ ⟨i', a', s'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2
    obtain rfl : i = i' := by rw [← hq i a, h1, hq i' a']
    rw [hqi i h1, Bool.not_inj h2]
  · rintro ⟨⟨k, hk⟩, s⟩
    obtain ⟨a, ha⟩ := hall k.1.1 k hk rfl
    exact ⟨⟨k.1.1, a, !s⟩, by simp [ha]⟩

/-- **Turns and crosses.** -/
theorem eventually_exists_pairedCross [T2Space M] [IsManifold J ∞ M] {n : ℕ} {e : ℝ}
    {C : Fin n → Bool → ℂ × ℂ → M} {D : ℂ × ℂ → M} {S : Set M} {N : M × ℂ → M} {κ : ℝ}
    (hδ : 0 < δ) (hF : IsStageFrame J D e C pairedCentre (pairedLine δ) S N κ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ κ ∧
      ∃ (T : Bool → ℝ → ℝ) (β : Fin n → ℝ × ℝ × ℝ → M),
        (∀ s, IsTurn (pairedCentre s) (pairedLine δ s) η (T s)) ∧
        ∀ l, ContinuousOn (β l) SaddleBlock.surface ∧ InjOn (β l) SaddleBlock.surface ∧
          ∀ s t y, |y| ≤ 1 → β l (bandPoint T s t y) =
            C l s (⟨t, StageHandle.holeLevel s * (η * y)⟩, 0) := by
  have hsmall : ∀ s, ∀ᶠ η in 𝓝[>] (0 : ℝ), pairedLine δ s η - pairedLine δ s (-η) < 1 :=
    fun s => Eventually.filter_mono nhdsWithin_le_nhds <|
      (((continuous_pairedLine δ s).sub
        ((continuous_pairedLine δ s).comp continuous_neg)).tendsto' 0 0 (by simp)).eventually_lt
          tendsto_const_nhds one_pos
  filter_upwards [self_mem_nhdsWithin,
    Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds hF.pos), eventually_all.2 hsmall]
    with η (hη : 0 < η) hηκ hs
  choose T hTc hTm hTs hT1 hTsq using fun s => exists_socketTurn (pairedCentre s)
    (continuous_pairedLine δ s) (strictMono_pairedLine hδ s) hη (hs s)
  have hT : ∀ s, IsTurn (pairedCentre s) (pairedLine δ s) η (T s) := fun s =>
    ⟨hTc s, hTm s, hTs s, hT1 s, hTsq s⟩
  choose β hβ using fun l => exists_crossBase (hF.crossing l) hη hηκ hT
  exact ⟨hη, hηκ, T, β, hT, hβ⟩

end DiscEmbedding.PairedDiscs
