/-
Proof of the first combination theorem of Klein and Maskit.
-/
import Canon.Hyperbolic.KleinianCombination.Statements
import Canon.Lemmas.GroupTheory.KleinMaskitCombination
import Canon.Lemmas.Hyperbolic.SphereMoebiusAction
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# Proof of the Klein–Maskit combination theorem

`SL(2, ℂ)` acts on the Riemann sphere through its quotient `PSL(2, ℂ)`, each element by a
homeomorphism and each orbit map continuously.  A closed disc is not a circle, so neither disc is
the whole sphere; the abstract combination lemma then gives both conclusions.
-/

open Matrix Monoid
open scoped MatrixGroups OnePoint

namespace Hyperbolic

/-- Neither of two closed discs that fill a space and meet in a simple closed curve is the whole
space. -/
theorem ne_univ_of_inter_eq {X : Type*} [TopologicalSpace X] {J B₁ B₂ : Set X}
    (hJ : Surface.IsSimpleClosedCurve J)
    (h₂ : Nonempty (B₂ ≃ₜ Metric.closedBall (0 : ℂ) 1)) (hmeet : B₁ ∩ B₂ = J) :
    B₁ ≠ Set.univ := by
  rintro rfl
  obtain ⟨γ, hγ, hrange⟩ := hJ
  obtain ⟨e⟩ := h₂
  rw [Set.univ_inter] at hmeet
  exact (Circle.isEmpty_homeomorph_prod_closedBall PUnit.{1}).false
    ((Homeomorph.punitProd Circle).trans (hγ.toHomeomorph.trans
      ((Homeomorph.setCongr (hrange.trans hmeet.symm)).trans e)))

/-- The combination theorem of Klein and Maskit.

Route: ping-pong on normal forms of the amalgam gives injectivity; near the identity only elements
of the common subgroup remain, because the translates of a disc by the cosets of that subgroup in
its group are disjoint closed sets, none of which fills the other open disc
(`KleinMaskitCombination.IsCombinationPair.amalgamMap_injective` and
`KleinMaskitCombination.IsCombinationPair.discreteTopology_iSup`).  No fundamental domains or limit
sets are used, and the hypothesis that each group has an element outside the intersection is not
needed. -/
theorem kleinMaskit_combination_proved
    (G : Fin 2 → Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
    (hdiscrete : ∀ i, DiscreteTopology (G i))
    (J : Set (OnePoint ℂ)) (B : Fin 2 → Set (OnePoint ℂ))
    (hcurve : Surface.IsSimpleClosedCurve J)
    (hdisc : ∀ i, Nonempty (B i ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hfill : B 0 ∪ B 1 = Set.univ) (hmeet : B 0 ∩ B 1 = J)
    (hinvariant : ∀ g : SL(2, ℂ),
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ ⨅ i, G i →
        ∀ i, moebiusAtInfinity g '' B i = B i)
    (hmove : ∀ (i : Fin 2) (g : SL(2, ℂ)),
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G i →
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∉ ⨅ j, G j →
        Disjoint (moebiusAtInfinity g '' B i) (B i))
    (hproper : ∀ i, ∃ g ∈ G i, g ∉ ⨅ j, G j) :
    DiscreteTopology ↥(⨆ i, G i) ∧
      ∃ e : PushoutI (fun i => Subgroup.inclusion (iInf_le G i)) ≃* ↥(⨆ i, G i),
        ∀ (i : Fin 2) (g : G i),
          (e (PushoutI.of i g) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = g := by
  let := sphereMoebiusAction
  have : ContinuousConstSMul (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (OnePoint ℂ) :=
    ⟨fun q => QuotientGroup.induction_on q fun g => OnePoint.continuous_gl_smul _⟩
  have horbit : ∀ x : OnePoint ℂ,
      Continuous fun q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ => q • x := fun x =>
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (OnePoint.continuous_sl_smul_left x)
  have hclosed : ∀ i, IsClosed (B i) := fun i => by
    obtain ⟨e⟩ := hdisc i
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace (B i) := e.symm.compactSpace
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hne : ∀ i, B i ≠ Set.univ := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ne_univ_of_inter_eq hcurve (hdisc 1) hmeet
    · exact ne_univ_of_inter_eq hcurve (hdisc 0) (Set.inter_comm (B 1) (B 0) ▸ hmeet)
  have hP : KleinMaskitCombination.IsCombinationPair (⨅ i, G i) G B :=
    { le := iInf_le G
      isClosed := hclosed
      mem_or_mem := fun x => (hfill.symm ▸ Set.mem_univ x : x ∈ B 0 ∪ B 1)
      ne_univ := hne
      smul_mem := fun i h => QuotientGroup.induction_on h fun g hg x hx =>
        (hinvariant g hg i).subset ⟨x, hx, rfl⟩
      smul_notMem := fun i h => QuotientGroup.induction_on h fun g hg hgH x hx hmem =>
        Set.disjoint_left.mp (hmove i g hg hgH) ⟨x, hx, rfl⟩ hmem }
  have : DiscreteTopology ↥(⨅ i, G i) :=
    DiscreteTopology.of_subset (hdiscrete 0) (iInf_le G 0)
  exact ⟨hP.discreteTopology_iSup horbit,
    (MonoidHom.ofInjective hP.amalgamMap_injective).trans
      (MulEquiv.subgroupCongr hP.range_amalgamMap),
    fun i g => KleinMaskitCombination.IsCombinationPair.amalgamMap_of hP.le i g⟩

end Hyperbolic
