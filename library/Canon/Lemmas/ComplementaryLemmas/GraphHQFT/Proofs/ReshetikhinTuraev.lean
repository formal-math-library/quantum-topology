/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedSpanTop
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedValue
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.Proofs.QuotientTheory
import Canon.Lemmas.DefectTQFT.GModular.TwistScalars
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.TensorCat.GCrossed.ModularOverPUnit

/-!
# The surgery HQFT of a modular category

A modular category is a `G`-modular category for the trivial group `G`.  Its surgery HQFT with
gluing anomaly is its Reshetikhin–Turaev theory, in which the spaces of surfaces are quotients of
the spaces that all coloured ribbon graphs span.

## Main results

* `ComplementaryLemmas.SurgeryRT.isSurgeryExtendedHQFT_iff_isIsomorphic_rtTheory`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT
open DefectTQFT.SurgeryHQFT ShortProofs.SurgeryHQFT
open TensorCat.BraidedGCrossed (overPUnit isGModular_overPUnit exists_equiv_simpleClass_overPUnit)
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

noncomputable section

universe v

namespace ComplementaryLemmas.SurgeryRT

section

universe w u

variable {k : Type w} [Field k] [IsAlgClosed k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [RightRigidCategory A] [PivotalCategoryB A] {D : k}
  (h : IsModular k (pivotalTwist A pivotalIso pivotalIso_naturality))

include h

/-- The square roots of the dimension are the ranks. -/
theorem isNeutralRank_overPUnit
    (hD : D ^ 2 = premodularDim k (pivotalTwist A pivotalIso pivotalIso_naturality)) :
    IsNeutralRank (overPUnit k A) D := by
  have := (isGModular_overPUnit h).2.1
  refine (isNeutralRank_iff_sum_sq this _ _).2 fun n I hI => ?_
  obtain ⟨e, he⟩ := exists_equiv_simpleClass_overPUnit hI
  let _ : Fintype (TensorCat.SimpleClass A) := Fintype.ofEquiv _ e
  rw [hD, h.1.premodularDim_eq_sum]
  refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
  rw [← ribbonScalarDim_pivotalTwist, ribbonScalarDim_eq_of_iso k _ (he i).some]

/-- The Gauss sum of degree `1` is the Gauss sum. -/
theorem neutralGaussSum_overPUnit {n : ℕ} {I : Fin n → A}
    (hI : (overPUnit k A).grading.IsRepresentativeSimples k 1 I) :
    neutralGaussSum (overPUnit k A) I hI.mem false =
      gaussSum k (pivotalTwist A pivotalIso pivotalIso_naturality) (-1) := by
  have hM := isGModular_overPUnit h
  have := hM.2.1
  obtain ⟨e, he⟩ := exists_equiv_simpleClass_overPUnit hI
  let _ : Fintype (TensorCat.SimpleClass A) := Fintype.ofEquiv _ e
  obtain ⟨ν, hν⟩ := exists_twistScalar hI
  rw [neutralGaussSum_eq_sum_twistScalar hM.1 hM.2.2.1 hI ν hν, h.1.gaussSum_eq_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hi : twistScalar k (pivotalTwist A pivotalIso pivotalIso_naturality) (e i).out = ν i := by
    rw [← twistScalar_eq_of_iso k _ (he i).some]
    refine Eq.trans (congrArg (endScalar k) ?_) (endScalar_smul_id k
      (id_ne_zero_of_bijective_algebraMap (hI.end_scalar i)) (ν i : k))
    rw [← hν i, BraidedGCrossed.ofBraided_unitIso_hom_app]
    exact ((Category.comp_id _).trans
      (FurtherTheory.CrossedRibbon.crossedTwist_ofBraided _ _ 1 (I i) (hI.mem i))).symm
  rw [hi, ← ribbonScalarDim_pivotalTwist, ribbonScalarDim_eq_of_iso k _ (he i).some]
  simp

end

/-- The point is a `K(G, 1)` for the trivial group `G`. -/
theorem isEilenbergMacLaneOneB_punit : IsEilenbergMacLaneOneB PUnit.{1} PUnit.{1} := by
  refine ⟨inferInstance, fun x => ⟨⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _,
    fun _ => rfl⟩, fun _ _ => rfl⟩⟩, fun n _ => ⟨fun a b => ?_⟩⟩⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))

variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type (v + 1)} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [RigidCategory A] [PivotalCategoryB A] {D : k}

/-- The Reshetikhin–Turaev theory is the surgery theory. -/
theorem isSurgeryExtendedHQFT_rtExtended
    (Z : RTTheory k (pivotalTwist A pivotalIso pivotalIso_naturality) D)
    (hfin : ∀ T : DecoratedSurface A, T.marks = ∅ → Module.Finite k (Z.obj T)) :
    DefectTQFT.IsSurgeryExtendedHQFT (overPUnit k A) D pointConcat
      (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin) := by
  have hmod := Z.isModular
  have hD := Z.sq_eq_premodularDim
  have hS := isGModular_overPUnit hmod
  have := hS.2.1
  refine FurtherTheory.GraphHQFT.isSurgeryExtendedHQFT_of_byInputs
    ⟨isEilenbergMacLaneOneB_punit, hS, isNeutralRank_overPUnit hmod hD,
      fun P => bridgedVector Z.isGraphTQFT.1 hfin P, fun M => ?_, ?_, ?_, ?_⟩
  · exact bridgedSpan_eq_top hmod hD Z hfin M
  · intro P W Q f g e F he hF _ hg
    exact bridgedVector_glued Z.isGraphTQFT.1 hfin hg he F hF.surjective
  · intro P P' Q D₀ D₁ F F' hi hj hc hw
    exact bridgedVector_union Z.isGraphTQFT.1 hfin D₀ D₁ F F' hi hj hc hw
  · intro P h hc Q N R hR
    obtain ⟨e, he⟩ := exists_equiv_simpleClass_overPUnit (hR 1)
    exact (unitIso_bridgedVector Z hfin rfl hmod hD P h hc Q N R (fun a => (hR a).mem) e he).trans
      (by rw [ExtendedFilling.presentedValue, neutralGaussSum_overPUnit hmod (hR 1)])

/-- **For the trivial group the surgery theory is the Reshetikhin–Turaev theory.**  The theory `Z`
of a modular category `A` comes from the universal construction: all coloured ribbon graphs in
manifolds with boundary `M` span the space of the surface `M`, and a vector that pairs to zero with
all of them vanishes.  The surgery theories of `A` are those isomorphic to the restriction of `Z` to
surfaces without marked points and cobordisms without graphs. -/
theorem isSurgeryExtendedHQFT_iff_isIsomorphic_rtTheory
    (Z : RTTheory k (pivotalTwist A pivotalIso pivotalIso_naturality) D)
    {E : ExtendedHQFT PUnit.{1} PUnit.unit k} :
    DefectTQFT.IsSurgeryExtendedHQFT (overPUnit k A) D pointConcat E ↔
      (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 fun T _ =>
        RT.finite_obj Z.isModular Z.sq_eq_premodularDim Z T).IsIsomorphic E :=
  ⟨Supplements.isIsomorphic_of_isSurgeryExtendedHQFT (isSurgeryExtendedHQFT_rtExtended Z _),
    SurgeryQuotient.isSurgeryExtendedHQFT_of_isIsomorphic (isSurgeryExtendedHQFT_rtExtended Z _)⟩

end ComplementaryLemmas.SurgeryRT

end
