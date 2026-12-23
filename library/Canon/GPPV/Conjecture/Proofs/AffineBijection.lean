import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChargeParity
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChernClass.Main
import Canon.Lemmas.GaugeAnalysis.Proofs.TranslateEquiv

/-!
# Affine bijections of the Euler structures with first homology

The Chern class of an Euler structure of a rational homology sphere is twice a class, so some
structure is its own conjugate.  The difference with it is an affine bijection of the structures
with first homology, under which conjugation becomes the sign.

## Main results

* `Supplements.GPPV.exists_conj_eq_self`: a structure that is its own conjugate.
* `Supplements.GPPV.exists_equiv_isTranslate_conj`: the affine bijection.
-/

open AlgebraicTopology FurtherTheory.IsEulerChernClass
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GPPV

open ConjectureProofs.GPPV SmoothEulerStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {δ : Euler M ≃ H1 M}

/-- In a coordinate in which translates are sums the action of first homology is by sums. -/
theorem eq_add_of_homologyAction (hδ : ∀ h s t, IsTranslate h s t ↔ δ t = δ s + h) {h : H1 M}
    {s t : Euler M} (hst : HomologyAction h s t) : δ t = δ s + h := by
  refine hst.induction (motive := fun h t => δ t = δ s + h) (add_zero _).symm ?_
  intro h g V γ u v hu hv hγ hg huv ih
  rw [(hδ g _ _).1 (.of_isTwist hu hv hγ hg huv), ih, add_assoc]

/-- In a coordinate in which translates are sums conjugation changes the sign of differences. -/
theorem conj_eq_sub_of_eq_add [TopologicalSpace.MetrizableSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hδ : ∀ h s t, IsTranslate h s t ↔ δ t = δ s + h)
    {h : H1 M} {s t : Euler M} (hst : δ t = δ s + h) : δ t.conj = δ s.conj - h := by
  obtain ⟨V, γ, u, v, hu, hv, huv, hγ, hg, rfl, rfl⟩ :=
    (isTranslate_iff_exists_isTwist o).1 ((hδ h s t).2 hst)
  rw [sub_eq_add_neg]
  exact eq_add_of_homologyAction hδ (HomologyAction.of_isTwist hu hv hγ hg huv).conj

variable [T2Space M] [CompactSpace M] [TopologicalSpace.MetrizableSpace M]

/-- **Some structure is its own conjugate.** -/
theorem exists_conj_eq_self (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) : ∃ s : Euler M, s.conj = s := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  have := pathConnectedSpace_of_connected (M := M)
  obtain ⟨δ, hδ⟩ := GaugeAnalysis.exists_equiv_isTranslate o
  obtain ⟨⟨u, hu⟩, -⟩ := Quotient.exists_rep (δ.symm 0)
  obtain ⟨f, hf⟩ := exists_otherHom (M := M)
  obtain ⟨n, L, T, φ, k, h, hh, -⟩ := exists_isChargeChernClass_hasSumValue o hu hf
  obtain ⟨g, rfl⟩ := exists_two_smul_of_hasChargeClass hM o _ h ⟨n, L, T, φ, k, hh⟩
  obtain ⟨-, _, -, hact⟩ := hh
  refine ⟨δ.symm (δ (mk u hu) - g), δ.injective ?_⟩
  have h1 := eq_add_of_homologyAction hδ hact
  rw [conj_eq_sub_of_eq_add o hδ (s := mk u hu) (h := -g) (by simp [sub_eq_add_neg]),
    Equiv.apply_symm_apply, h1]
  abel

/-- **An affine bijection with first homology under which conjugation becomes the sign.** -/
theorem exists_equiv_isTranslate_conj (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ ι : Euler M ≃ H1 M, (∀ h s t, IsTranslate h s t ↔ ι t = ι s + h) ∧
      ∀ s, ι s.conj = -ι s := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨δ, hδ⟩ := GaugeAnalysis.exists_equiv_isTranslate o
  obtain ⟨s₀, hs₀⟩ := exists_conj_eq_self hM o
  refine ⟨δ.trans (Equiv.subRight (δ s₀)), fun h s t => (hδ h s t).trans ?_, fun s => ?_⟩
  · simp only [Equiv.trans_apply, Equiv.subRight_apply, sub_add_eq_add_sub, sub_left_inj]
  · have h := conj_eq_sub_of_eq_add o hδ (s := s₀) (t := s) (h := δ s - δ s₀) (by abel)
    rw [hs₀] at h
    simp only [Equiv.trans_apply, Equiv.subRight_apply, h]
    abel

end Supplements.GPPV

end
