/-
Discs of a side pushed off all the arcs of a knot in it.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NormalChartPush
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds

/-!
# Discs off the knot

The arcs of a straight knot in a side have normal charts in disjoint open sets about their half
discs, off the circles.  Pushing in one chart after the other moves every disc of the side whose
rim lies on the circles off the knot.  The move which straightened the knot carries the discs
back to discs off the knot itself.

## Main results

* `FloerAnalysis.MOV.exists_disc_push_family`: discs pushed off several arcs.
* `FloerAnalysis.MOV.exists_disc_off_straight`: discs off a straight knot.
* `FloerAnalysis.MOV.IsEndMove.exists_disc`: discs off the knot before straightening.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

section Family

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : Type*} {u : S × ℝ → M} {A : Set M} {k : Type*} [Finite k]
  {σ : k → EuclideanSpace ℝ (Fin 2) → S} {η : k → ℝ} {a : k → Set M}
  {ψ : k → EuclideanSpace ℝ (Fin 3) → M}

/-- A disc of the side whose rim misses disjoint normal charts of several arcs gives a disc of
the side off all these arcs with the same rim. -/
theorem exists_disc_push_family (h : ∀ i, IsNormalChart u A (σ i) (η i) (a i) (ψ i))
    (hdis : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j)))
    (F : C(closedBall (0 : ℂ) 1, M)) (hF : range F ⊆ A)
    (hrim : ∀ i, ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F ζ ∉ range (ψ i)) :
    ∃ F' : C(closedBall (0 : ℂ) 1, M), range F' ⊆ A \ ⋃ i, a i ∧
      ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F' ζ = F ζ := by
  suffices ∀ s : Set k, s.Finite → ∃ F' : C(closedBall (0 : ℂ) 1, M),
      range F' ⊆ A \ ⋃ i ∈ s, a i ∧ ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F' ζ = F ζ by
    simpa [biUnion_univ] using this univ finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨F, by simpa using hF, fun _ _ => rfl⟩
  | @insert i s hi _ ih =>
    obtain ⟨F', hF', heq⟩ := ih
    obtain ⟨f, L, -, hL, hfix, hkeep, hpush⟩ := (h i).exists_push
    refine ⟨f.comp F', ?_, fun ζ hζ =>
      (hfix _ fun hl => hrim i ζ hζ (heq ζ hζ ▸ hL hl)).trans (heq ζ hζ)⟩
    rintro - ⟨ζ, rfl⟩
    obtain ⟨hA, hoff⟩ := hF' (mem_range_self ζ)
    obtain ⟨hA', hai⟩ := hpush _ hA
    refine ⟨hA', fun hm => ?_⟩
    simp only [mem_iUnion, exists_prop] at hm
    obtain ⟨j, hj | hj, hmem⟩ := hm
    · exact hai (hj ▸ hmem)
    · by_cases hr : F' ζ ∈ range (ψ i)
      · exact disjoint_left.1 (hdis fun e : i = j => hi (e ▸ hj)) (hkeep hr)
          (((h j).image_eq.symm ▸ image_subset_range _ _ : a j ⊆ range (ψ j)) hmem)
      · rw [ContinuousMap.comp_apply, hfix _ fun hl => hr (hL hl)] at hmem
        exact hoff (mem_biUnion hj hmem)

end Family

variable {M : ClosedOrientedManifold 3}

/-- A straight end is one of the reversed collar. -/
theorem IsStraightAt.reverse {S : Type*} [TopologicalSpace S] {u : S × ℝ → M.carrier}
    {R : Set M.carrier} {p : S} (h : IsStraightAt u R p) :
    IsStraightAt (fun z => u (z.1, -z.2)) R p := by
  obtain ⟨W, hW, η, hη, heq⟩ := h
  have hbox : ∀ V : Set S, (fun z : S × ℝ => u (z.1, -z.2)) '' (V ×ˢ Ioo (-η) η) =
      u '' (V ×ˢ Ioo (-η) η) := fun V => by
    rw [show (fun z : S × ℝ => u (z.1, -z.2)) = u ∘ Prod.map id Neg.neg from rfl, image_comp,
      prodMap_image_prod, image_id, image_neg_eq_neg, neg_Ioo, neg_neg]
  exact ⟨W, hW, η, hη, by rw [hbox, hbox]; exact heq⟩

/-- Discs carried back by the homeomorphism of a move are off the knot, when the straightened
knot was missed, and have the same rims, when these lie off the support. -/
theorem IsEndMove.exists_disc {H₁ H₂ O A : Set M.carrier} {K : ℝ → M.carrier}
    {Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier} {T : M.carrier ≃ₜ M.carrier}
    (h : IsEndMove H₁ H₂ O K Φ T) (hA : A = H₁ ∨ A = H₂) (F : C(closedBall (0 : ℂ) 1, M.carrier))
    (hF : range F ⊆ A \ range (Φ ∘ K)) :
    ∃ F' : C(closedBall (0 : ℂ) 1, M.carrier), range F' ⊆ A \ range K ∧
      ∀ ζ, F ζ ∉ O → F' ζ = F ζ := by
  refine ⟨(⟨T.symm, T.symm.continuous⟩ : C(M.carrier, M.carrier)).comp F, ?_,
    fun ζ hζ => T.symm_apply_eq.2 (h.eq_self _ hζ).2.symm⟩
  rintro - ⟨ζ, rfl⟩
  obtain ⟨hA', hK⟩ := hF (mem_range_self ζ)
  refine ⟨?_, fun ⟨s, hs⟩ => hK ⟨s, ?_⟩⟩
  · rcases hA with rfl | rfl
    · exact (h.mem_fst _).1 (by simpa using hA')
    · exact (h.mem_snd _).1 (by simpa using hA')
  · rw [comp_apply, ← h.eq_on, hs]
    exact T.apply_symm_apply _

/-- A disc of a side, with rim in a closed set which misses the half discs of the arcs of a
straight knot or link `R`, gives one off `R` with the same rim, as soon as the arcs have normal
charts in all neighbourhoods of their half discs. -/
theorem exists_disc_off_straight {S : Type*} [TopologicalSpace S] {A R : Set M.carrier}
    {u : S × ℝ → M.carrier} {k : Type*} [Finite k] {D : k → closedBall (0 : ℂ) 1 → M.carrier}
    (harc : ∀ i U, IsOpen U → range (D i) ⊆ U → ∃ σ η ψ,
      IsNormalChart u A σ η (D i '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0}) ψ ∧ range ψ ⊆ U)
    (hD : ∀ i, IsEmbedding (D i))
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j)))
    (hDK : ∀ i x, D i x ∈ R ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (hcov : R ∩ A ⊆ ⋃ i, range (D i))
    {C : Set M.carrier} (hC : IsClosed C) (hDC : ∀ i, Disjoint (range (D i)) C)
    (F : C(closedBall (0 : ℂ) 1, M.carrier)) (hF : range F ⊆ A)
    (hrim : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F ζ ∈ C) :
    ∃ F' : C(closedBall (0 : ℂ) 1, M.carrier), range F' ⊆ A \ R ∧
      ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F' ζ = F ζ := by
  obtain ⟨U, hU, hUd⟩ := Canon.exists_pairwise_disjoint_open
    (fun i => isCompact_range (hD i).continuous) hd
  choose σ η ψ hψ hψU using fun i =>
    harc i (U i ∩ Cᶜ) ((hU i).1.inter hC.isOpen_compl)
      (subset_inter (hU i).2 (subset_compl_iff_disjoint_right.2 (hDC i)))
  obtain ⟨F', hF', heq⟩ := exists_disc_push_family hψ
    (fun i j hij => (hUd hij).mono ((hψU i).trans inter_subset_left)
      ((hψU j).trans inter_subset_left)) F hF
    fun i ζ hζ hm => (hψU i hm).2 (hrim ζ hζ)
  refine ⟨F', fun y hy => ⟨(hF' hy).1, fun hK => (hF' hy).2 ?_⟩, heq⟩
  obtain ⟨i, x, rfl⟩ := mem_iUnion.1 (hcov ⟨hK, (hF' hy).1⟩)
  exact mem_iUnion.2 ⟨i, x, (hDK i x).1 hK, rfl⟩

end FloerAnalysis.MOV

end
