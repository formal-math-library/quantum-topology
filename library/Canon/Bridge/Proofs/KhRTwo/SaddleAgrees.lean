/-
Flat maps of saddles agree with Bar-Natan's theory.
-/
import Canon.Bridge.Proofs.KhRTwo.Comparison
import Canon.Bridge.Proofs.KhRTwo.DiscMoves
import Canon.Bridge.Proofs.KhRTwo.SaddleSign
import Canon.Bridge.Proofs.KhRTwo.SaddleValue
import Canon.Lemmas.FloerLinks.MorseFlat.MovedSteps

/-!
# Saddles agree

The foam map of a flat saddle keeps all that lies outside the disc of the saddle.  So under
comparisons of the complexes it is a multiple of the value of the mirror image in Bar-Natan's
theory, and since it is no proper multiple, the multiple is by a sign.

## Main results

* `KhRTwo.agrees_of_isSaddleStep`
-/

noncomputable section

open FloerLinks.MorseFlat FoamCat GlFoam Set
open Canon.LinkHomology
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
  {T : LocalTerm 2}

/-- **The flat map of a saddle agrees** with the value in Bar-Natan's theory, if the components of
both links leave the disc. -/
theorem agrees_of_isSaddleStep {F : GradedChainMap 2 X.diagram Y.diagram (((2 : ℕ) : ℤ) - 1)}
    (hF : HasLevelStep 4 U T F) (hf : IsFlatMap U T F) (hch : EqOn X.chart Y.chart (interior U)ᶜ)
    (hX : ∀ i, ∃ t, planeProj (X.link i t) ∉ X.chart '' U)
    (hY : ∀ i, ∃ t, planeProj (Y.link i t) ∉ X.chart '' U) {s} (hk : s.kind = .saddle)
    (hs : Knot.IsSaddleStep (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism E) s) :
    Agrees E F := by
  obtain ⟨φ, h⟩ := exists_isComparison X
  obtain ⟨φ', h'⟩ := exists_isComparison Y
  obtain ⟨C, b, L, L', V, V', pre, post, hM, ψ, hv, hψ⟩ := exists_value_of_isSaddleStep hk hs
  have ⟨m, hU, hm, hm', _⟩ := hf
  have himg : (X.chart '' U)ᶜ = (Y.chart '' U)ᶜ := by
    rw [← image_compl_eq X.chart.bijective, ← image_compl_eq Y.chart.bijective]
    exact (hch.mono (compl_subset_compl.2 interior_subset)).image_eq
  have hopen : IsOpen (X.chart '' U)ᶜ := (X.chart.isClosedMap _ hU.2.1.isClosed).isOpen_compl
  have hcX : ∀ x, (mirrorDrawn X).drawing.crossingPoint x ∈ (X.chart '' U)ᶜ := fun x => by
    obtain ⟨c, p, hp, hpx⟩ := exists_isAt x
    rw [hpx, mem_compl_iff, X.chart.injective.mem_set_image]
    exact notMem_of_isCrossPoint hU.1.convex hU.2.2.1 hU.2.2.2.2.2.1 (hm ▸ c.isLt) hp
  have hcY : ∀ x, (mirrorDrawn Y).drawing.crossingPoint x ∈ (X.chart '' U)ᶜ := fun x => by
    obtain ⟨c, p, hp, hpx⟩ := exists_isAt x
    rw [himg, hpx, mem_compl_iff, Y.chart.injective.mem_set_image]
    exact notMem_of_isCrossPoint hU.1.convex hU.2.2.1 hU.2.2.2.2.2.2.1 (hm' ▸ c.isLt) hp
  have hover : ∀ {Z : DrawnLink}, (∀ i, ∃ t, planeProj (Z.link i t) ∉ X.chart '' U) →
      ∀ i, ∃ s, (mirrorDrawn Z).link.shadow i s ∈ (X.chart '' U)ᶜ := fun {Z} hZ i => by
    obtain ⟨t, ht⟩ := hZ i
    refine ⟨t / (2 * Real.pi), ?_⟩
    show planeProj (Z.link i (2 * Real.pi * (t / (2 * Real.pi)))) ∉ _
    rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  obtain ⟨n, hn⟩ := hM.exists_eq_smul_saddleMap V V' hcX
    (exists_isOver_of_isOpen hopen hcX (hover hX)) (exists_isOver_of_isOpen hopen hcY (hover hY))
    (fun y hy => ⟨fun ⟨q, hq⟩ => (matches_of_agreeOutside hU hch).arc y hy q hq, fun ⟨q, hq⟩ =>
      (matches_of_agreeOutside hU.symm hch.symm).arc y (himg ▸ hy) q hq⟩)
    (keepsOutside_carry_of_isFlatMap hf hch h h') (raisesDegree_carry h h' F)
    (khovanovDifferential_comp_carry h h' F)
  obtain ⟨ε, rfl⟩ := isUnit_of_hasLevelStep h h' hF hn
  refine ⟨φ, φ', ψ, h, h', hv, agreesUnder_of_carry h h' ⟨ε, 1, one_ne_zero, fun z _ => ?_⟩⟩
  rw [hn, hψ, LinearMap.smul_apply, sub_self, smul_zero]
  exact Submodule.zero_mem _

end KhRTwo

end
