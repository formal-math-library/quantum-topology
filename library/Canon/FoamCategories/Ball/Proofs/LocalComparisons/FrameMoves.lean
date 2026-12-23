/-
Two diagrams that differ by a homeomorphism inside a frame are joined by moves.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.FrameCuts
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.FrameShift
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Retime
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Shrink
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# Moves that follow a homeomorphism in a frame

When a homeomorphism that is the identity off a frame inside a disc carries one diagram onto
another, crossings, over branches and directions included, a chain of moves inside the disc leads
from the first to the second, and its map follows the homeomorphism along the free arcs.

## Main results

* `FloerLinks.InnerMoves.exists_innerChain_frame`: the chain.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

/-- **Moves in a frame.**  A homeomorphism that rests off a frame inside the disc and carries the
first diagram onto the second is followed, up to sliding along the free arcs, by a chain of moves
inside the disc. -/
theorem exists_innerChain_frame {E₁ E₂ : DrawnDiagram} {o : ℝ × ℝ} {ρ ε A M : ℝ} {m : ℕ}
    (hA : 0 < A) (hM : 0 < M)
    (hband : ∀ x, x - o ∈ closedRegion (band ε (-A) A M) → x ∈ interior (roundDisc o ρ))
    (H₁ : IsInner E₁ (roundDisc o ρ) m) (H₂ : IsInner E₂ (roundDisc o ρ) m)
    (hagree : AgreeOutside E₁ E₂ (roundDisc o ρ) m)
    (hheight : ∀ x ∈ diagramSupport E₁, x - o ∈ closedRegion (band ε (-A) A M) →
      (x - o).2 ∈ Ioo (-M) M)
    (hspecial : ∀ z ∈ specialPoints E₁, z - o ∈ closedRegion (band ε (-A) A M) →
      z - o ∈ openRegion (band ε (-A) A M))
    (hinj : InjOn (tilt ε) (specialPoints E₁)) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∀ x, x - o ∉ openRegion (band ε (-A) A M) → g x = x)
    (himage : g '' diagramSupport E₁ = diagramSupport E₂)
    (σ : Fin E₁.numCrossings ≃ Fin E₂.numCrossings) (hσ : MatchesCrossings E₁ E₂ g σ)
    (hfwd : CarriesForwards E₁ E₂ g) :
    ∃ s, InnerChain (roundDisc o ρ) m E₁ E₂ s ∧
      ∀ x ∈ freeSupport E₁, JoinedIn (freeSupport E₂) (s x) (g x) := by
  obtain ⟨l, hl, hoff, hstr, hkeep⟩ :=
    exists_straightening_at hA hM hheight hspecial hinj g hg himage hσ
  obtain ⟨K, hK, hmem⟩ : ∃ K, IsCompact K ∧
      ∀ x, x ∈ K ↔ x - o ∈ closedRegion (band ε (-A) A M) := by
    refine ⟨(· + o) '' closedRegion (band ε (-A) A M),
      (isCompact_band ε (-A) A M).image (continuous_id.add continuous_const), fun x => ?_⟩
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [add_sub_cancel_right], fun h => ⟨x - o, h,
      sub_add_cancel x o⟩⟩
  have hout : ∀ x ∉ K, x - o ∉ openRegion (band ε (-A) A M) := fun x hx h =>
    hx ((hmem x).2 (openRegion_subset_closedRegion h))
  obtain ⟨S₁, hS₁, S₂, hS₂, k, hk, hG⟩ := exists_innerChain_cuts hK
    (fun x hx => hband x ((hmem x).1 hx)) H₁ H₂ hagree (fun x hx => hg x (hout x hx)) himage hσ
    hfwd hl (fun j x hx => hoff j x (hout x hx)) hstr hkeep
  obtain ⟨Sa, hSa, Ga, hGa, -, hGa', -⟩ := exists_innerChain_shrink H₁
  obtain ⟨G₁, hG₁, hG₁'⟩ := exists_innerChain_of_isShort H₁ hSa hS₁
  obtain ⟨Sb, hSb, Gb, -, hGb, -, hGb'⟩ := exists_innerChain_shrink H₂
  obtain ⟨G₂, hG₂, hG₂'⟩ := exists_innerChain_of_isShort H₂ hS₂ hSb
  refine ⟨_, (((hGa.trans hG₁).trans hk).trans hG₂).trans hGb, fun x hx => ?_⟩
  -- the first part slides in the first diagram
  have hy := (hG₁'.comp hGa') x hx
  have hfree : ∀ {a b}, JoinedIn (freeSupport E₁) a b → JoinedIn (freeSupport E₂) (g a) (g b) :=
    fun h => (h.map g.continuous).mono (mapsTo_freeSupport_of_image himage hσ).image_subset
  -- the middle differs from the homeomorphism by a slide
  set G := g.trans k.symm with hGdef
  have hGsymm : ∀ e, G.symm (E₁.tail e) = E₁.tail e ∧
      G.symm '' segment ℝ (E₁.tail e) (E₁.head e) = segment ℝ (E₁.tail e) (E₁.head e) :=
    fun e => ⟨G.symm_apply_eq.2 (hG e).1.symm, (congrArg (G.symm '' ·) (hG e).2.symm).trans
      ((image_image _ _ _).trans ((image_congr fun y _ => G.symm_apply_apply y).trans
        (image_id' _)))⟩
  set y := G₁ (Ga x) with hydef
  have hky : k y = g (G.symm y) :=
    (g.apply_symm_apply (k y)).symm
  have hmid : JoinedIn (freeSupport E₂) (k y) (g x) := by
    rw [hky]
    exact hfree ((slides_of_keeps hGsymm y hy.source_mem).trans hy)
  exact ((hGb'.comp hG₂') _ hmid.source_mem).trans hmid

end FloerLinks.InnerMoves
