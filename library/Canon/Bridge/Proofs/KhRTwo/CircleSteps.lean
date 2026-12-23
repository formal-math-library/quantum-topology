/-
Births and deaths of circles have agreeing maps.
-/
import Canon.Bridge.Proofs.KhRTwo.BornCircle
import Canon.Bridge.Proofs.KhRTwo.Cleared
import Canon.Bridge.Proofs.KhRTwo.Comparison
import Canon.Bridge.Proofs.KhRTwo.DiscOutside
import Canon.Bridge.Proofs.KhRTwo.MirrorStep
import Canon.Bridge.Proofs.KhRTwo.OneSign
import Canon.Lemmas.FloerLinks.FlatMap.CircleInverse
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.Steps

/-!
# Births and deaths agree

The foam map of a circle put in or taken out keeps all that lies outside the disc of the circle.  So
under comparisons of the complexes it is a multiple of the value of the mirror image in Bar-Natan's
theory, and since it has an inverse on one side, the multiple is by a sign.

## Main results

* `KhRTwo.hasAgreeingSteps_birth`, `KhRTwo.hasAgreeingSteps_death`.
-/

noncomputable section

open FloerLinks.MorseFlat FoamCat GlFoam Set
open Canon.LinkHomology
open FurtherProofs.LasagnaAlgebra (mem_carrier_mirror mirrorCobordism)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
  {T : LocalTerm 2}

/-- The record of a link drawn outside a closed part of the plane lies over the rest. -/
theorem over_compl_of_disjoint (hU : IsClosed U) (hX : Disjoint (diagramSupport X.diagram) U) :
    (∀ x, (mirrorDrawn X).drawing.crossingPoint x ∈ (X.chart '' U)ᶜ) ∧
      ∀ p, ∃ y ∈ (X.chart '' U)ᶜ, IsOver (mirrorDrawn X) p y := by
  have hsh : ∀ i t, (mirrorDrawn X).link.shadow i t ∉ X.chart '' U := fun i t h => by
    have hi : planeProj (X.link i (2 * Real.pi * t)) ∈ X.chart '' diagramSupport X.diagram := by
      rw [Placement.image_support X.draws]
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, _, rfl⟩)
    exact disjoint_left.1 ((disjoint_image_iff X.chart.injective).2 hX) hi h
  have hcross : ∀ x, (mirrorDrawn X).drawing.crossingPoint x ∉ X.chart '' U := fun x => hsh _ _
  exact ⟨hcross, exists_isOver_compl (X.chart.isClosedMap _ hU) (fun x _ hx => absurd hx (hcross x))
    fun i s t hst h => absurd (h s (left_mem_Icc.2 hst.le)) (hsh i s)⟩

/-- **The flat map of a birth agrees** if it has a left inverse up to sign. -/
theorem agrees_of_isBirthStep {s} (hk : s.kind = .birth)
    (hs : Knot.IsBirthStep (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism S) s)
    {F : GradedChainMap 2 X.diagram Y.diagram (1 - 2)} (hF : IsFlatMap U T F)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) (hX : Disjoint (diagramSupport X.diagram) U)
    (hL : ∀ i, ∃ L : Y.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] X.diagram.Chain 2 ℤ i,
      ∀ x, L (F.toFun i x) = -x) : Agrees S F := by
  obtain ⟨φ, h⟩ := exists_isComparison X
  obtain ⟨φ', h'⟩ := exists_isComparison Y
  obtain ⟨M, hM, ψ, hv, hψ⟩ := exists_value_of_isBirthStep hk hs
  obtain ⟨hcross, hover⟩ := over_compl_of_disjoint (let ⟨_, hU, _⟩ := hF; hU.2.1.isClosed) hX
  obtain ⟨n, hn⟩ := hM.exists_eq_smul_circleIn hcross hover
    (keepsOutside_carry_of_isFlatMap hF hch h h') (raisesDegree_carry h h' F)
    (khovanovDifferential_comp_carry h h' F)
  obtain ⟨ε, hε⟩ := exists_sign_of_left h h' hn hL
  refine ⟨φ, φ', ψ, h, h', hv, agreesUnder_of_carry h h' ⟨ε, 1, one_ne_zero, fun z _ => ?_⟩⟩
  rw [hε, hψ, LinearMap.smul_apply, sub_self, smul_zero]
  exact Submodule.zero_mem _

/-- **The flat map of a death agrees** if it has a right inverse up to sign. -/
theorem agrees_of_isDeathStep {s} (hk : s.kind = .death)
    (hs : Knot.IsDeathStep (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism S) s)
    {F : GradedChainMap 2 X.diagram Y.diagram (1 - 2)} (hF : IsFlatMap U T F)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) (hY : Disjoint (diagramSupport Y.diagram) U)
    (hR : ∀ i, ∃ R : Y.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] X.diagram.Chain 2 ℤ i,
      ∀ x, F.toFun i (R x) = -x) : Agrees S F := by
  obtain ⟨φ, h⟩ := exists_isComparison X
  obtain ⟨φ', h'⟩ := exists_isComparison Y
  obtain ⟨M, hM, ψ, hv, hψ⟩ := exists_value_of_isDeathStep hk hs
  have himg : (X.chart '' U)ᶜ = (Y.chart '' U)ᶜ := by
    rw [← image_compl_eq X.chart.bijective, ← image_compl_eq Y.chart.bijective]
    exact (hch.mono (compl_subset_compl.2 interior_subset)).image_eq
  obtain ⟨hcross, hover⟩ := over_compl_of_disjoint (let ⟨_, hU, _⟩ := hF; hU.2.1.isClosed) hY
  obtain ⟨n, hn⟩ := hM.exists_eq_smul_circleOut hcross hover
    (himg ▸ keepsOutside_carry_of_isFlatMap hF hch h h') (raisesDegree_carry h h' F)
    (khovanovDifferential_comp_carry h h' F)
  obtain ⟨ε, hε⟩ := exists_sign_of_right h h' hn hR
  refine ⟨φ, φ', ψ, h, h', hv, agreesUnder_of_carry h h' ⟨ε, 1, one_ne_zero, fun z _ => ?_⟩⟩
  rw [hε, hψ, LinearMap.smul_apply, sub_self, smul_zero]
  exact Submodule.zero_mem _

/-- **Births have agreeing maps.** -/
theorem hasAgreeingSteps_birth : HasAgreeingSteps .birth := by
  intro P Q F G E s hk hs _
  have hs' : Knot.IsBirthStep F G E s := by simpa [Knot.MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨B, T, Φ, ε, hΦ, hcomp, -, hmap⟩ := exists_flatBirth 2 hs'
  obtain ⟨s', hk', hm⟩ := exists_isBirthStep_mirror (F' := (mirrorRecord B.before).frame)
    (G' := (mirrorRecord B.after).frame) (E' := mirrorCobordism E)
    (fun x => mem_carrier_mirror F.link x) (fun _ _ => Iff.rfl) hs'
  exact ⟨B.before, B.after, E, Knot.LinkCobordism.SameFrames.refl E, _, Φ, ε, hmap,
    agrees_of_isBirthStep hk' hm hΦ B.eqOn_chart (disjoint_iUnion_left.2 B.missesDisc.1)
      (B.isFlatStep_birth.exists_comp_toFun_eq_neg (discSegments_eq_empty B.missesDisc) one_le_two
        hΦ hcomp)⟩

/-- **Deaths have agreeing maps.** -/
theorem hasAgreeingSteps_death : HasAgreeingSteps .death := by
  intro P Q F G E s hk hs _
  have hs' : Knot.IsDeathStep F G E s := by simpa [Knot.MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨B, T, Φ, ε, hΦ, hcomp, -, hmap⟩ := exists_flatDeath 2 hs'
  obtain ⟨s', hk', hm⟩ := exists_isDeathStep_mirror (F' := (mirrorRecord B.after).frame)
    (G' := (mirrorRecord B.before).frame) (E' := mirrorCobordism E)
    (fun x => mem_carrier_mirror F.link x) (fun _ _ => Iff.rfl) hs'
  exact ⟨B.after, B.before, E, Knot.LinkCobordism.SameFrames.refl E, _, Φ, ε, hmap,
    agrees_of_isDeathStep hk' hm hΦ B.eqOn_chart.symm (disjoint_iUnion_left.2 B.missesDisc.1)
      (B.isFlatStep_death.exists_toFun_comp_eq_neg (discSegments_eq_empty B.missesDisc) one_le_two
        hΦ hcomp)⟩

end KhRTwo

end
