/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Split
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.CentreRank
import Canon.Lemmas.TensorCat.GCentre.InductionColour

/-!
# Every homogeneous colour splits into colours of slits

A simple object of degree `a` of the `G`-centre is a retract of the induction of the dual of a
label of degree `a⁻¹`, as induction is left adjoint to the forgetful functor. The centre is
semisimple, so every object of degree `a` splits into such colours.

## Main results

* `FurtherProofs.HQFTComparison.exists_retract_induced`: the retraction of a simple object.
* `FurtherProofs.HQFTComparison.nonempty_colourSplit`: every colour of degree `a` splits.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open TensorCat.Grading.GCentre HQFT.StateSum CenterInduction Pivotal

universe w w' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
/-- An object of degree `a` that is not zero receives a morphism that is not zero from the dual
of a label of degree `a⁻¹`. -/
theorem exists_rightDual_hom_ne_zero {a : G} {X : C} (hX : γ.component a X) (h0 : 𝟙 X ≠ 0) :
    ∃ (i : Fin (R.n a⁻¹)) (g : ((R.S a⁻¹ i)ᘁ : C) ⟶ X), g ≠ 0 := by
  let _ : ExactPairing (Xᘁ : C) X := PivotalCategoryB.leftDualPairing X
  obtain ⟨D⟩ := (R.isRepresentative a⁻¹).nonempty_decomposition
    (γ.of_exactPairing_right X (Xᘁ : C) hX)
  by_contra hcon
  push Not at hcon
  refine h0 ?_
  rw [← rightMate_id (Xᘁ : C) X, ← D.total, rightMate_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [rightMate_comp (Y' := ((R.S a⁻¹ (D.idx j))ᘁ : C)),
    hcon _ (rightMate (Xᘁ : C) X (R.S a⁻¹ (D.idx j)) ((R.S a⁻¹ (D.idx j))ᘁ : C) (D.π j)),
    comp_zero]

/-- A member of a representative family of the centre in degree `a` is a retract of a colour of
slits. -/
theorem exists_retract_induced [IsIdempotentComplete C] {a : G} {m : ℕ}
    {B : Fin m → γ.GCentre} (hB : (grading γ).IsRepresentativeSimples k a B) (l : Fin m) :
    ∃ (hi lo : R.Label) (f : induced (R.isRepresentative 1) (R.obj lo ⊗ ((R.obj hi)ᘁ : C)) ⟶ B l)
      (s : B l ⟶ induced (R.isRepresentative 1) (R.obj lo ⊗ ((R.obj hi)ᘁ : C))),
      hi.1 = a⁻¹ ∧ lo.1 = 1 ∧ s ≫ f = 𝟙 (B l) := by
  classical
  have h0 : 𝟙 (B l).1 ≠ 0 := fun he =>
    Grading.id_ne_zero_of_end_bijective (hB.end_scalar l) (hom_ext he)
  obtain ⟨i, g, hg⟩ := exists_rightDual_hom_ne_zero R (hB.mem l) h0
  obtain ⟨u, hu⟩ := (R.isRepresentative 1).unit_mem rfl
  let V : C := R.obj ⟨1, u⟩ ⊗ ((R.obj ⟨a⁻¹, i⟩)ᘁ : C)
  let φ : V ≅ ((R.obj ⟨a⁻¹, i⟩)ᘁ : C) := whiskerRightIso (eqToIso hu) _ ≪≫ λ_ _
  let f : induced (R.isRepresentative 1) V ⟶ B l :=
    indDesc (R.isRepresentative 1) V (B l) (φ.hom ≫ g)
  have hf : f ≠ 0 := by
    intro he
    have h1 : indUnit (R.isRepresentative 1) V ≫ f.f = φ.hom ≫ g :=
      indUnit_descHom (R.isRepresentative 1) V (B l) (φ.hom ≫ g)
    rw [he] at h1
    exact hg ((cancel_epi φ.hom).1 ((h1.symm.trans comp_zero).trans comp_zero.symm))
  have hV : γ.component a V := by
    have h2 : γ.component (a⁻¹)⁻¹ ((R.S a⁻¹ i)ᘁ : C) :=
      γ.of_exactPairing_right (R.S a⁻¹ i) _ ((R.isRepresentative a⁻¹).mem i)
    rw [inv_inv] at h2
    exact γ.of_iso φ.symm h2
  obtain ⟨E⟩ := hB.nonempty_decomposition (component_induced (R.isRepresentative 1) hV)
  obtain ⟨j, hj⟩ : ∃ j, E.ι j ≫ f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hf ?_
    rw [← E.total_comp f]
    exact Finset.sum_eq_zero fun j _ => by rw [hcon j, comp_zero]
  obtain rfl : E.idx j = l := by
    by_contra hne
    exact hj (hB.eq_zero _ _ hne _)
  obtain ⟨c, hc⟩ := (hB.end_scalar (E.idx j)).2 (E.ι j ≫ f)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  refine ⟨⟨a⁻¹, i⟩, ⟨1, u⟩, f, c⁻¹ • E.ι j, rfl, rfl, ?_⟩
  have hc0 : c ≠ 0 := fun he => hj (by rw [← hc, he, zero_smul])
  rw [Linear.smul_comp, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rfl

variable [IsAlgClosed k]

/-- **Colours split into colours of slits**: in the centre of a spherical `G`-fusion category
with non-zero dimension in degree `1`, every colour of degree `a` has a splitting. -/
theorem nonempty_colourSplit (hγ : γ.IsGFusion k)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (a : G) (A : γ.GCentre)
    (hA : γ.component a A.1) : Nonempty (ColourSplit R a A) := by
  have := hγ.isIdempotentComplete
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have hd : ∑ i, PivotalCategoryB.scalarDim k (R.S 1 i) ^ 2 ≠ 0 := by
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hdim
  obtain ⟨n, I, hI⟩ := (DefectTQFT.SurgeryHQFT.isGModular_gCentre hγ (R.isRepresentative 1) hd
    fun g A => Grading.Crossing.ofAnchor (hγ.anchor g) A).1.exists_representativeSet
  have hrep := hI.isRepresentativeSimples a
  obtain ⟨D⟩ := hrep.nonempty_decomposition hA
  choose hi lo f s hhi hlo hsf using exists_retract_induced R hrep
  exact ⟨{
    ι := Fin D.n
    hi := fun l => hi (D.idx l)
    lo := fun l => lo (D.idx l)
    deg_hi := fun l => hhi _
    deg_lo := fun l => hlo _
    p := fun l => D.π l ≫ s (D.idx l)
    q := fun l => f (D.idx l) ≫ D.ι l
    sum_p_q := by simp [reassoc_of% hsf, D.total]
    p_q_p := fun l => by simp [reassoc_of% hsf, reassoc_of% D.ι_π l]
    q_p_q := fun l => by simp [reassoc_of% hsf, reassoc_of% D.ι_π l] }⟩

end FurtherProofs.HQFTComparison

end
