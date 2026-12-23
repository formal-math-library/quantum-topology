/-
Annuli whose boundary circles are closed strings lie in the plane.
-/
import Canon.Lemmas.OpenClosedTFT.AnnulusStrip
import Canon.Lemmas.OpenClosedTFT.DisjointAnnuli

/-!
# Annuli at tree level

An annulus, and two annuli side by side, lie in the plane.  So they are surfaces at tree level when
all their boundary circles are closed strings.

## Main results

* `ComplementaryLemmas.OpenClosedTFT.isTreeLevel_twoCircles`: one annulus.
* `ComplementaryLemmas.OpenClosedTFT.isTreeLevel_twoAnnuli`: two annuli.
-/

open Surface.CutExamples

namespace ComplementaryLemmas.OpenClosedTFT

open OpenClosedAnnulus OpenClosedAnnulusStrip

variable {L : Type}

/-- The annulus in the plane. -/
noncomputable def annulusPlane (x : Annulus) : ℂ := Complex.equivRealProdCLM.symm (stripMap x)

theorem continuous_annulusPlane : Continuous annulusPlane :=
  Complex.equivRealProdCLM.symm.continuous.comp continuous_stripMap

theorem annulusPlane_injective : Function.Injective annulusPlane :=
  Complex.equivRealProdCLM.symm.injective.comp isEmbedding_stripMap.injective

theorem im_annulusPlane_mem (x : Annulus) : (annulusPlane x).im ∈ Set.Icc (0 : ℝ) 1 :=
  stripMap_snd_mem x

/-- An annulus whose boundary circles are closed strings is at tree level. -/
theorem isTreeLevel_twoCircles (ε : Fin 2 → Bool) {l : Fin 2 → Option L} (hl : ∀ i, l i = none)
    (k : Fin 2) : IsTreeLevel (twoCircles ε l) k :=
  ⟨⟨annulusPlane, continuous_annulusPlane, annulusPlane_injective⟩, fun k' => Or.inl ⟨hl k', rfl⟩⟩

/-- Two annuli whose boundary circles are closed strings are at tree level. -/
theorem isTreeLevel_twoAnnuli (ε : Fin 4 → Bool) {l : Fin 4 → Option L} (hl : ∀ i, l i = none)
    (k : Fin 4) : IsTreeLevel (twoAnnuli ε l) k := by
  have hne : ∀ x y : Annulus, annulusPlane x ≠ annulusPlane y + 2 * Complex.I := fun x y h => by
    have h1 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im, Complex.im_ofNat,
      Complex.I_re] at h1
    linarith [(im_annulusPlane_mem x).2, (im_annulusPlane_mem y).1]
  refine ⟨⟨Sum.elim annulusPlane fun x => annulusPlane x + 2 * Complex.I,
    continuous_annulusPlane.sumElim (continuous_annulusPlane.add continuous_const),
    annulusPlane_injective.sumElim ((add_left_injective _).comp annulusPlane_injective) hne⟩,
    fun k' => Or.inl ⟨hl k', rfl⟩⟩

end ComplementaryLemmas.OpenClosedTFT
