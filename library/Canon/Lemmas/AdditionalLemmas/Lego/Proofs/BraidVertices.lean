/-
The moves between the markings of bracketings which are numbered by framed braids.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BlockBraiding
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FourLetters

/-!
# Moves and framed braids

In a surface with a parametrisation by the disc with holes, each bracketing has a standard marking
for every framed braid.  The moves multiply the framed braid by those of the exchanges of blocks and
of the twists of holes.

## Main definition

* `AdditionalLemmas.Lego.HasBraid k g b`: the framed braid of a homeomorphism of the model.

## Main results

* `AdditionalLemmas.Lego.HasBraid.cls_eq`: the class of the marking in a changed parametrisation.
* `AdditionalLemmas.Lego.IsExchange.leads`, `AdditionalLemmas.Lego.leads_holeTwist`: the moves.
-/

open scoped Manifold ContDiff
open Metric Set BordismPresentation BordismPresentation.GenusZero Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ} {g g' : ℂ ≃ₜ ℂ} {b b' : FramedBraidGroup k}

/-! ### Framed braids of homeomorphisms -/

/-- The framed braid `b` is that of the homeomorphism `g` of the disc with holes, up to isotopy. -/
def HasBraid (k : ℕ) (g : ℂ ≃ₜ ℂ) (b : FramedBraidGroup k) : Prop :=
  ∃ w, framedBraid k w = b ∧ ModelIsotopic k g (wordHomeo k w)

/-- Products. -/
theorem HasBraid.mul (hk : 2 ≤ k) (h : HasBraid k g b) (h' : HasBraid k g' b') :
    HasBraid k (g * g') (b * b') := by
  obtain ⟨w, rfl, h⟩ := h
  obtain ⟨w', rfl, h'⟩ := h'
  refine ⟨w * w', map_mul _ _ _, ?_⟩
  rw [map_mul]
  exact modelIsotopic_mul (isModelHomeo_wordHomeo hk w') h h'

/-- Words have their framed braid. -/
theorem hasBraid_wordHomeo (hk : 2 ≤ k) (w : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    HasBraid k (wordHomeo k w) (framedBraid k w) :=
  ⟨w, rfl, (modelIsotopic_wordHomeo_iff hk).2 rfl⟩

/-- Every homeomorphism of the model has a framed braid. -/
theorem exists_hasBraid (hk : 2 ≤ k) (hg : IsModelHomeo k g) : ∃ b, HasBraid k g b :=
  let ⟨w, hw⟩ := exists_modelIsotopic_wordHomeo hk hg
  ⟨_, w, rfl, hw⟩

/-- The twist of a hole. -/
theorem hasBraid_holeTwist (hk : 2 ≤ k) (j : Fin k) :
    HasBraid k (holeTwist k j) (framedGen k (.inr j)) := by
  have h := hasBraid_wordHomeo hk (.of (.inr j))
  rwa [wordHomeo, FreeGroup.lift_apply_of, framedBraid, FreeGroup.lift_apply_of] at h

/-- The half twist of two neighbouring holes. -/
theorem hasBraid_adjacentTwist (hk : 2 ≤ k) (i : Fin (k - 1)) :
    HasBraid k (adjacentTwist k i) (framedGen k (.inl i)) := by
  have h := hasBraid_wordHomeo hk (.of (.inl i))
  rwa [wordHomeo, FreeGroup.lift_apply_of, framedBraid, FreeGroup.lift_apply_of] at h

/-- Isotopic homeomorphisms have the same framed braid. -/
theorem HasBraid.congr (h : ModelIsotopic k g g') (h' : HasBraid k g' b) : HasBraid k g b :=
  let ⟨w, hw, hg⟩ := h'
  ⟨w, hw, modelIsotopic_trans h hg⟩

/-! ### The moves -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Φ : ℂ → S} {t t' : Bracketing Unit} {x : ℕ × ℕ × ℕ}

/-- **The class of the marking** of a bracketing in a parametrisation which is changed by a
homeomorphism depends on the framed braid only. -/
theorem HasBraid.cls_eq (hg : HasBraid k g b) (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (ht : size t = k)
    {M : StandardMarking X} (hM : IsTreeMarking X (Φ ∘ g) t M.1) :
    cls M = braidClass hΦ hk b ht := by
  obtain ⟨w, rfl, h⟩ := hg
  rw [← cls_wordStd]
  exact Subtype.ext (toClass_eq_of_modelIsotopic hΦ (isModelHomeo_wordHomeo hk w) h ht hM
    (isTreeMarking_treeStd _ hk ht))

/-- **Braidings** exchange the blocks of a node. -/
theorem IsExchange.leads {β : FramedBraidGroup k} (h : IsExchange x t t') (hΦ : IsParam X k Φ)
    (hk : 2 ≤ k) (ht : size t = k) (ht' : size t' = k)
    (hβ : HasBraid k (blockExchange k x.1 x.2.1 x.2.2) β) (b : FramedBraidGroup k) :
    (Letter.fwd .braiding).Leads (braidClass hΦ hk (b * β) ht) (braidClass hΦ hk b ht') := by
  obtain ⟨w, rfl⟩ := framedBraid_surjective k b
  obtain ⟨hp, hq, -, he⟩ := mem_pieces h.mem
  have hΨ := hΦ.comp_modelHomeo (isModelHomeo_wordHomeo hk w)
  have hN := isTreeMarking_treeStd
    (hΨ.comp_modelHomeo (isModelHomeo_blockExchange (s := x.1) hp hq (by omega))) hk ht
  have hM := isTreeMarking_treeStd hΨ hk ht'
  rw [← ((hasBraid_wordHomeo hk w).mul hk hβ).cls_eq hΦ hk ht hN,
    ← (hasBraid_wordHomeo hk w).cls_eq hΦ hk ht' hM]
  exact ⟨_, _, rfl, rfl, (h.isBraidingBy ht hN hM hΨ hk).isBraidingMove⟩

/-- **Twists** about the holes. -/
theorem leads_holeTwist (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (ht : size t = k) (j : Fin k)
    (b : FramedBraidGroup k) : (Letter.fwd .twist).Leads
      (braidClass hΦ hk (b * framedGen k (.inr j)) ht) (braidClass hΦ hk b ht) := by
  obtain ⟨w, rfl⟩ := framedBraid_surjective k b
  have hΨ := hΦ.comp_modelHomeo (isModelHomeo_wordHomeo hk w)
  obtain ⟨h, hh, c, d, hd, hcd, htw⟩ := exists_isLeftDehnTwist_holeTwist hΨ hk j.2
  have hM := isTreeMarking_treeStd (hΨ.comp_modelHomeo (isModelHomeo_holeTwist hk j.2)) hk ht
  have hN := isTreeMarking_treeStd hΨ hk ht
  rw [← ((hasBraid_wordHomeo hk w).mul hk (hasBraid_holeTwist hk j)).cls_eq hΦ hk ht hM,
    ← (hasBraid_wordHomeo hk w).cls_eq hΦ hk ht hN]
  refine ⟨_, _, rfl, rfl, c, h, .inr ⟨d, hd, hcd⟩, htw, isImage_of_eqOn ht (fun z hz => ?_) hM hN⟩
  exact (hh _ (turn_mem_modelDisc hk j.2 _ hz)).trans
    (congrArg _ ((holeTwist k j).symm_apply_apply z))

end AdditionalLemmas.Lego
