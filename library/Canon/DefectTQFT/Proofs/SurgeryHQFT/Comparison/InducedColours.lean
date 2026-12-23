/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.CentreRank
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Absorption
import Canon.Lemmas.TensorCat.GCentre.InductionColour

/-!
# The surgery sum of the centre over induced objects

In the surgery formula of the centre of a graded fusion category the colours of a component of
degree `d` run over the simple objects of the centre of that degree, weighted by their dimensions.
The same value is obtained from the inductions of the simple objects of degree `d` of the category
itself, weighted by the dimensions of those.

## Main results

* `DefectTQFT.SurgeryHQFT.scalarDim_gCentre_eq`: dimensions in the centre are those of the
  objects below.
* `DefectTQFT.SurgeryHQFT.sum_colouredBraidTrace_induced`: the two sums agree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction
open CategoryTheory.PivotalCategoryB (scalarDim)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {γ : Grading G C}

/-- The dimension of an object of the centre is that of the object below it. -/
theorem scalarDim_gCentre_eq (hγ : γ.IsGFusion k) (A : γ.GCentre) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    scalarDim k A = scalarDim k A.1 := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  refine hγ.unit_end.1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (smul_scalarTrace_gCentre hγ (𝟙 A)).trans
    (endScalar_smul_id_eq hγ.unit_end (PivotalCategoryB.leftTrace (𝟙 A.1))).symm

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} (ht : wordRow d w (slotRow w t) = slotRow w t)

/-- **The surgery sum over induced objects**: colouring every component by the inductions of the
simple objects of its degree, with their dimensions as weights, gives the sum over the simple
objects of the centre with the weights of their dimensions. -/
theorem sum_colouredBraidTrace_induced (hγ : γ.IsGFusion k) (Z : BraidedGCrossed k G γ.GCentre)
    (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1) {m : ℕ} {S₁ : Fin m → C}
    (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)] :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    Z.IsGModular → ∀ {N : G → ℕ} {R : ∀ a, Fin (N a) → γ.GCentre}
      (hR : ∀ a, Z.grading.IsRepresentativeSimples k a (R a)) {M : G → ℕ}
      {y : ∀ a, Fin (M a) → C} (hy : ∀ a, γ.IsRepresentativeSimples k a (y a)),
    ∑ j : ∀ c, Fin (M (d c)), (∏ c, scalarDim k (y (d c) (j c))) *
        colouredBraidTrace Z w t d (fun c => Grading.GCentre.induced h₁ (y (d c) (j c)))
          (fun c => (hZ _ _).2 (Grading.GCentre.component_induced h₁ ((hy _).mem _))) ht =
      ∑ l : ∀ c, Fin (N (d c)), (∏ c, scalarDim k (R (d c) (l c))) *
        colouredBraidTrace Z w t d (fun c => R (d c) (l c)) (fun c => (hR _).mem (l c)) ht := by
  classical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro hmod N R hR M y hy
  have hdeg : ∀ c j, Z.grading.component (d c) (Grading.GCentre.induced h₁ (y (d c) j)) :=
    fun c j => (hZ _ _).2 (Grading.GCentre.component_induced h₁ ((hy _).mem _))
  refine sum_prod_exchange (fun c j => scalarDim k (y (d c) j))
    (fun c l => scalarDim k (R (d c) l))
    (O := fun c => {Y : γ.GCentre // Z.grading.component (d c) Y})
    (fun c j => ⟨_, hdeg c j⟩) (fun _ l => ⟨R _ l, (hR _).mem l⟩)
    (traceAt Z ht) fun c X => ?_
  have hdec : ∀ j, Nonempty (Decomposition (R (d c)) (Grading.GCentre.induced h₁ (y (d c) j))) :=
    fun j => (hR _).nonempty_decomposition (hdeg c j)
  have hsR : ∀ l (f : R (d c) l ⟶ R (d c) l), ∃ a : k, f = a • 𝟙 _ := fun l f => by
    obtain ⟨a, ha⟩ := ((hR (d c)).end_scalar l).2 f
    exact ⟨a, ha.symm.trans (Algebra.algebraMap_eq_smul_one a)⟩
  have hR0 : ∀ l, 𝟙 (R (d c) l) ≠ 0 := fun l he => one_ne_zero (α := k)
    (((hR (d c)).end_scalar l).1 (by rw [map_one, map_zero]; exact he))
  calc _ = ∑ j, scalarDim k (y (d c) j) * ∑ l,
        (Module.finrank k (R (d c) l ⟶ Grading.GCentre.induced h₁ (y (d c) j)) : k) *
          traceAt Z ht (Function.update X c ⟨R (d c) l, (hR _).mem l⟩) :=
      Finset.sum_congr rfl fun j _ => by
        rw [colouredBraidTrace_eq_sum Z ht hmod.1 (hR (d c)) (Function.update X c ⟨_, hdeg c j⟩)]
        simp only [Function.update_idem]
        rw [Function.update_self]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [Grading.GCentre.sum_scalarDim_mul_finrank_induced h₁ hγ.unit_end (hy (d c))
        (hR (d c)).homOrthogonal hsR hR0 hdec l ((hZ _ _).1 ((hR (d c)).mem l)),
        scalarDim_gCentre_eq hγ]

end DefectTQFT.SurgeryHQFT

end
