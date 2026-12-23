/-
Maps of pieces in a disc pass redrawings outside it.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMovePairs
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Core
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Alike

/-!
# Maps in a disc pass redrawings outside

Two links have drawings that are changed alike outside a disc.  The comparisons are trace maps
that follow the free arcs along the transitions of the charts, shift the crossings inside and
renumber those outside alike, so chain maps made of the same pieces in the disc commute with
them.

## Main results

* `FloerLinks.OuterPassing.IsAlike.isRedrawn`: the comparisons redraw alike.
* `FloerLinks.OuterPassing.IsAlike.homMk_comm`: **maps in a disc pass changes alike outside.**
* `FloerLinks.LocalMaps.hasOuterPassing`: **maps in a disc pass redrawings outside.**
-/

noncomputable section

open CategoryTheory FoamCat Set
open FloerLinks.TraceMatching FloerLinks.LocalMaps

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L L' : Canon.Link} {A A₁ : Drawn L} {A' A₁' : Drawn L'} {U : Set (ℝ × ℝ)}
  {m m₁ : ℕ} {ω ω' : PlaneIsotopy}
  {σ : Fin A.diagram.numCrossings ≃ Fin A₁.diagram.numCrossings}
  {σ' : Fin A'.diagram.numCrossings ≃ Fin A₁'.diagram.numCrossings}
  {F : GradedChainMap N A.diagram A₁.diagram 0} {F' : GradedChainMap N A'.diagram A₁'.diagram 0}

/-- The traces of two comparisons redraw alike outside the disc. -/
theorem IsAlike.isRedrawn (h : IsAlike A A₁ A' A₁' U m m₁) (hF : IsTraceMap ω σ F)
    (hω : Follows A A₁ ω) (hF' : IsTraceMap ω' σ' F') (hω' : Follows A' A₁' ω') :
    IsRedrawn U m m₁ (A.chart.trans A₁.chart.symm) (A'.chart.trans A₁'.chart.symm) ω ω' σ σ' := by
  obtain ⟨-, -, -, -, -, hfit, -, -, hcross⟩ := id h.agree
  obtain ⟨-, -, -, -, -, -, hfit₁', -, hcross₁⟩ := id h.agree₁
  have hshift := fun (c : Fin A.diagram.numCrossings) (hc : m ≤ (c : ℕ)) =>
    renumbering_inner h.inside h.crossPoint hF hω hc
  refine ⟨?_, h.agree, h.agree₁, h.inside, h.inside',
    ⟨h.joined, image_freeSupport A A₁, fun _ hx => joinedIn_of_follows hω hx⟩,
    ⟨h.joined', image_freeSupport A' A₁', fun _ hx => joinedIn_of_follows hω' hx⟩,
    fun y hy hyU => ?_, hshift,
    fun _ hc => renumbering_inner h.inside' h.crossPoint' hF' hω' hc, fun c c' he hc => ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨A.apart, A'.apart, A₁.apart, A₁'.apart⟩
  · obtain ⟨z, hz, hzU, hj, hj'⟩ := h.cover y hy hyU
    exact ⟨z, hz, hzU, (h.outer fun hzi => hzU (interior_subset hzi)).symm, hj, hj'⟩
  -- the crossing points outside are moved alike
  have hlt := renumbering_lt_of_shift h.inside hshift hc
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
  have hpU : p ∉ interior U := fun hpU => Set.eq_empty_iff_forall_notMem.1 (hfit.2.2.1 c hc) p
    ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp [FoamCat.corners]))
      (subset_convexHull ℝ _ (by simp [FoamCat.corners])) hp.1, hpU⟩
  have h₁ := isCrossPoint_of_follows hF hω hp
  have h₂ := isCrossPoint_of_follows hF' hω' (isCrossPoint_congr (hcross c c' he hc) hp)
  rw [← h.outer hpU] at h₂
  let d : Fin A₁'.diagram.numCrossings := ⟨σ c, hlt.trans_le hfit₁'.1⟩
  rw [Placement.crossPoint_injective h₂ (isCrossPoint_congr (hcross₁ (σ c) d rfl hlt) h₁)]

/-- **Chain maps made of the same pieces in a disc pass changes alike outside it.** -/
theorem IsAlike.homMk_comm (h : IsAlike A A₁ A' A₁' U m m₁) {d : ℤ}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N A.diagram A'.diagram d} {f₁ : GradedChainMap N A₁.diagram A₁'.diagram d}
    (hf : IsLocalMapWith U m tf f) (hf₁ : IsLocalMapWith U m₁ tf f₁) {α : A.kom N ⟶ A₁.kom N}
    {α' : A'.kom N ⟶ A₁'.kom N} (hα : IsComparison A A₁ α) (hα' : IsComparison A' A₁' α') :
    FoamKom.homMk (X := A.kom N) (Y := A'.kom N) f ≫ α' =
      α ≫ FoamKom.homMk (X := A₁.kom N) (Y := A₁'.kom N) f₁ := by
  obtain ⟨ω, σ, F, hF, hω, rfl⟩ := exists_follower hα
  obtain ⟨ω', σ', F', hF', hω', rfl⟩ := exists_follower hα'
  exact (h.isRedrawn hF hω hF' hω').homMk_comp hF hF' hf hf₁

end FloerLinks.OuterPassing

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Chain maps made of the same pieces in a disc pass redrawings outside it.** -/
theorem hasOuterPassing (N : ℕ) : HasOuterPassing N := by
  intro L L' _ _ A A₁ A' A₁' U m m₁ d hag hag₁ hs hs' hch hch' hout hout₁ tf f f₁ _ hf hf₁ α α'
    hα hα'
  exact (OuterPassing.IsPassing.isAlike
    ⟨hag, hag₁, hs, hs', hch, hch', hout, hout₁⟩).homMk_comm hf hf₁ hα hα'

end FloerLinks.LocalMaps

end
