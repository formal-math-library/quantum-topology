/-
Lemmas only: the doubles of surfaces that contain a given one without small discs.
-/
import Canon.Lemmas.BareCurves.Regluing.DoubleDiscs
import Canon.Lemmas.BareCurves.Regluing.DoubleMap

/-!
# The doubles of surfaces that contain a given one without small discs

## Main result

* `BareCurves.IsAlmostAll.isMost`: the double of such a surface contains the double of the given one
  without small discs.
-/

open Metric Set

noncomputable section

namespace BareCurves

open Double

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {P : Finset T} {ρ r : ℝ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {ψ : T → S}

/-- **The double of the surface contains most of the double.** -/
theorem IsAlmostAll.isMost [CompactSpace T] [CompactSpace S] (hρ0 : 0 < ρ)
    (hρ : ∀ x : Double T, fold x ∈ P → ∀ z ∈ ball (0 : ℂ) 1,
      chartAt ℂ x x + ρ * z ∈ (chartAt ℂ x).target) (hr : r < 1)
    (h : IsAlmostAll (⋃ p ∈ P, chartDisc p (ρ * r)) (⋃ p ∈ P, chartDisc p ρ) ψ) :
    IsMost r (fun x : {x : Double T // fold x ∈ P} => disc ρ x.1) (map ψ) ∧
      ∀ x ∉ discs P ρ r, map ψ (swap x) = swap (map ψ x) := by
  obtain ⟨O, hO, hi, hf⟩ := h.exists_opens
  have h1 := (contMDiffOn_of_isHolomorphic hi hf).2
  have hb (t : T) (ht : t ∈ O) := (h1 t ht).1
  have hψ : InjOn ψ O := injOn_iff_injective.2 hi.injective
  have hsub {x : Double T} (hx : x ∉ discs P ρ r) : fold x ∈ O :=
    hO fun h2 => hx ((discs_eq hρ0 hρ hr.le).ge h2)
  have hsub' : (⋃ x : {x : Double T // fold x ∈ P}, disc ρ x.1 '' closedBall 0 r)ᶜ ⊆
      fold ⁻¹' O := fun x hx => hsub fun h2 =>
    hx (iUnion_mono (fun x => image_mono ball_subset_closedBall) h2)
  have hN {x : Double T} (hx : fold x ∉ ⋃ p ∈ P, chartDisc p ρ) : x ∉ discs P ρ 1 := fun h2 =>
    hx (mul_one ρ ▸ (discs_eq hρ0 hρ le_rfl).le h2)
  refine ⟨⟨(mdifferentiableOn_map hi hf).mono hsub', (injOn_map hψ hb).mono hsub',
    fun C hC hC' => ?_, ?_⟩, fun x hx => map_swap (hb _ (hsub hx)).2⟩
  · obtain ⟨p, hp, h2⟩ := h.exists_mem (upper ⁻¹' C ∪ lower ⁻¹' C)
      ((hC.preimage isClosedEmbedding_upper.continuous).union
        (hC.preimage isClosedEmbedding_lower.continuous)) (by
      obtain ⟨x, hx⟩ := hC'
      obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := upper_or_lower x
      exacts [⟨t, .inl hx⟩, ⟨t, .inr hx⟩])
    have hpO : p ∈ O := hsub (x := upper p) fun h3 => hN (x := upper p) hp
      (iUnion_mono (fun x => image_mono (ball_subset_ball hr.le)) h3)
    rcases h2 with h2 | h2
    · exact ⟨upper p, hN hp, map_upper (f := ψ) p ▸ h2⟩
    · exact ⟨lower p, hN hp, (map_lower (hb p hpO).2).symm ▸ h2⟩
  · rw [eulerCharacteristic_eq_two_mul isRealStructure_swap isHalf_upper,
      eulerCharacteristic_eq_two_mul isRealStructure_swap isHalf_upper]
    linarith [h.le]

end BareCurves
