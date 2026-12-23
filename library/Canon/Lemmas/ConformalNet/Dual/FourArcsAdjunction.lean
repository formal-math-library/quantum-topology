/-
The adjoint of the bimodule of four arcs.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCyclic
import Canon.Lemmas.ConformalNet.Dual.FourArcs
import Canon.Lemmas.Subfactor.QuasiBasisNormalMap
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Conjugation
import Canon.Lemmas.VonNeumann.MinimalIndexTransport

/-!
# The adjoint of the bimodule of four arcs

A vector cyclic for two neighbouring arcs is cyclic and separating for the commutant of two
opposite arcs. So for a finite conformal net the bimodule of two opposite arcs over the other two
has its conjugate, written on its own space, as an adjoint.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_isCyclicSeparating_fourArcs`: the vector.
* `ConformalNet.Net.CircleRep.IsVacuum.nonempty_adjunction_fourArcs`: the conjugate is an adjoint.
-/

open Set VonNeumannAlgebra TomitaTakesaki

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

namespace CircleRep

variable {C : CircleRep A} (hC : C.IsVacuum) (hA : A.IsConformal) (hf : A.IsFinite)
  {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 4)
  (h₁ : b - a < 4) (h₂ : c - b < 4) (h₃ : d - c < 4) (h₄ : a + 4 - d < 4)

include hC hA hf hab hbc hcd hda in
/-- The commutant of two opposite arcs has a cyclic separating vector. -/
theorem IsVacuum.exists_isCyclicSeparating_fourArcs :
    ∃ Ω, IsCyclicSeparating (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant Ω := by
  have h₁ : b - a < 4 := by linarith
  have h₃ : d - c < 4 := by linarith
  obtain ⟨Ω, h, h'⟩ :=
    hC.exists_cyclic hA hf (J := ⟨a, b, hab⟩) (K := ⟨b, c, hbc⟩) h₁ h₂
  refine ⟨Ω, h.mono (image_mono fun z hz => ?_), ?_⟩
  · exact C.twoArcs_le_commutant hab hbc hcd hda h₁ h₂ h₃ h₄ (subset_generated _ (Or.inl hz))
  · rw [commutant_commutant]
    exact h'.mono (image_mono fun z hz => subset_generated _ (Or.inl hz))

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

include hC hA hf in
/-- **The conjugate of the bimodule of four arcs is its adjoint**, for every antiunitary
involution of its space. -/
theorem IsVacuum.nonempty_adjunction_fourArcs [TopologicalSpace.SeparableSpace H]
    (S : StandardForm M) (T : StandardForm N) (X : Bimodule M N) (U : X.space ≃ₗᵢ[ℂ] C.space)
    (hl : ∀ z, U.conjStarAlgEquiv z ∈ C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ h₁ h₃ ↔ z ∈ X.leftImage)
    (hr : ∀ z, U.conjStarAlgEquiv z ∈
      (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ h₂ h₄).commutant ↔ z ∈ X.rightCommutant)
    (j : X.space ≃ₗᵢ⋆[ℂ] X.space) (hj : ∀ v, j (j v) = v) :
    Nonempty (Bimodule.Adjunction S T X (X.conjugate j hj)) := by
  obtain ⟨n, E, e, hE, he⟩ :=
    hC.exists_quasiBasis_bimodule hA hf hab hbc hcd hda h₁ h₂ h₃ h₄ X U hl hr
  obtain ⟨Ω, hΩ⟩ := hC.exists_isCyclicSeparating_fourArcs hA hf hab hbc hcd hda h₂ h₄
  let D : X.IndexExpectation :=
    { toFun := E
      const := ∑ k, ‖e k‖ ^ 2 + 1
      const_pos := by positivity
      isExpectation := hE
      isNormalMap := he.isNormalMap hE
      bound := fun _ a ha v => he.norm_sum_apply_sq_le hE a ha v }
  refine Bimodule.IndexExpectation.nonempty_adjunction_conjugate (Ω := U.symm Ω) ?_ D S T j hj
  have key : ∀ {R : VonNeumannAlgebra C.space} {R' : VonNeumannAlgebra X.space},
      (∀ z, U.conjStarAlgEquiv z ∈ R ↔ z ∈ R') →
      Dense ((fun z : C.space →L[ℂ] C.space => z Ω) '' (R : Set _)) →
      Dense ((fun z : X.space →L[ℂ] X.space => z (U.symm Ω)) '' (R' : Set _)) := by
    intro R R' h hd
    refine (U.symm.surjective.denseRange.dense_image U.symm.continuous hd).mono ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨U.conjStarAlgEquiv.symm z, (h _).1 ?_, ?_⟩
    · rwa [U.conjStarAlgEquiv.apply_symm_apply]
    · show U.symm (z (U (U.symm Ω))) = U.symm (z Ω)
      rw [U.apply_symm_apply]
  exact ⟨key hr hΩ.dense, key (mem_commutant_conjStarAlgEquiv U hr) hΩ.dense_commutant⟩

end CircleRep

end Net

end ConformalNet
