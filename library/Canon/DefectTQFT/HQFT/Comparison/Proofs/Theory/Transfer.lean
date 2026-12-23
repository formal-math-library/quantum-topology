/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Reduction
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Theory.ToKernel

/-!
# Related vectors in the theory of marks and fillings suffice

Related vectors are carried along isomorphisms of theories, and every state sum theory is
isomorphic to the theory of marks and fillings.  So the comparison follows from related vectors in
that one theory, whose vectors are the projections of vectors on the colourings of marks.

## Main results

* `FurtherProofs.HQFTComparison.comparison_of_kernel`: the comparison from related vectors in
  the theory of marks and fillings.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

section Map

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C} {D : k}
  {φ : FundamentalGroup.Concat X x ≃* G} {H H' : HQFT.{0} X x 2 k}

/-- Related vectors come back along an isomorphism of theories. -/
theorem HasRelatedVectors.comap (f : HQFT.Hom H H') (hf : ∀ M, Function.Bijective (f.app M))
    (h : HasRelatedVectors S D φ H') : HasRelatedVectors S D φ H := by
  obtain ⟨R, hexists, hspan, hglue, hunion, hsplit, hempty, hclosed⟩ := h
  have hact : ∀ {M N : XManifold.{0} X x 2} (e : M.XHomeomorph N) (y : H.space M),
      f.app N (H.act e y) = H'.act e (f.app M y) := fun e y => LinearMap.congr_fun (f.app_act e) y
  have htensor : ∀ {M N L : XManifold.{0} X x 2} (D₁ : M.DisjointUnion N L) (y : H.space L),
      H'.tensorIso D₁ (f.app L y) = TensorProduct.map (f.app M) (f.app N) (H.tensorIso D₁ y) :=
    fun D₁ y => LinearMap.congr_fun (f.app_tensor D₁) y
  have hunit : ∀ (M : XManifold.{0} X x 2) (hM : IsEmpty M.M) (y : H.space M),
      H'.unitIso M hM (f.app M y) = H.unitIso M hM y := fun M hM y =>
    LinearMap.congr_fun (f.app_unit M hM) y
  refine ⟨fun P y => R P (f.app _ y), fun P => ?_, fun M => ?_,
    fun P W Q φ₀ g e F he hb hmap y hy => ?_,
    fun P P' Q D₀ D₁ F F' hi hj hc y y' hy hy' => ?_,
    fun P P' Q D₀ D₁ F F' hP hP' hi hj hc y hy => ?_,
    fun P hP hW y hy => (hunit _ hP y).symm.trans (hempty P hP hW _ hy),
    fun P hP hW => ⟨(hclosed P hP hW).1, fun Q N Rep hR y hy =>
      (hunit _ hP y).symm.trans ((hclosed P hP hW).2 Q N Rep hR _ hy)⟩⟩
  · obtain ⟨y, hy⟩ := hexists P
    obtain ⟨z, rfl⟩ := (hf _).2 y
    exact ⟨z, hy⟩
  · refine Submodule.map_injective_of_injective (hf M).1 (le_antisymm
      (Submodule.map_mono le_top) ?_)
    rw [Submodule.map_span]
    refine le_top.trans ((hspan M).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨P, z, e, hz, rfl⟩
    obtain ⟨y, rfl⟩ := (hf _).2 z
    exact Submodule.subset_span ⟨_, ⟨P, y, e, hz, rfl⟩, hact e y⟩
  · have hτ : ∀ z, f.app W.xBase₁ (H.τ W z) = H'.τ W (f.app W.xBase₀ z) := fun z =>
      LinearMap.congr_fun (f.app_τ W) z
    change R Q (f.app _ (H.act e (H.τ W (H.act φ₀ y))))
    rw [hact, hτ, hact]
    exact hglue P W Q φ₀ g e F he hb hmap _ hy
  · change R Q (f.app _ ((H.tensorIso D₁).symm (y ⊗ₜ y')))
    rw [show f.app _ ((H.tensorIso D₁).symm (y ⊗ₜ y')) =
      (H'.tensorIso D₁).symm (f.app _ y ⊗ₜ f.app _ y') from
        (H'.tensorIso D₁).injective (by
          rw [htensor, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
            TensorProduct.map_tmul])]
    exact hunion P P' Q D₀ D₁ F F' hi hj hc _ _ hy hy'
  · obtain ⟨z, z', hz, hz', hzz⟩ := hsplit P P' Q D₀ D₁ F F' hP hP' hi hj hc _ hy
    obtain ⟨a, rfl⟩ := (hf _).2 z
    obtain ⟨b, rfl⟩ := (hf _).2 z'
    refine ⟨a, b, hz, hz', (TensorProduct.map_bijective (hf _) (hf _)).1 ?_⟩
    rw [TensorProduct.map_tmul, ← hzz, htensor]

end Map

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

open DefectTQFT.SurgeryHQFT in
/-- **The comparison from related vectors in the theory of marks and fillings.** -/
theorem comparison_of_kernel (x : X) (T : PointedEilenbergMacLaneOne G X x)
    (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    (hkernel :
      letI := Grading.GCentre.rightRigid γ
      letI := Grading.GCentre.pivotal γ
      haveI := hγ.isIdempotentComplete
      ∀ (L : TransportLaws.{0} T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS))
        (U : UnionLaws.{0} T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS)),
        HasRelatedVectors
          (Grading.Crossing.structure' hγ.anchor fun g A =>
            Grading.Crossing.ofAnchor (hγ.anchor g) A)
          (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) T.fundamentalGroupEquiv
          (L.kernel U).theory) :
    ∃ (Z : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ IsGCentreConstruction γ Z ∧ Z.IsGModular ∧
      IsNeutralRank Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) ∧
      (∃ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H) ∧
      (∃ H' : HQFT.{0} X x 2 k,
        IsSurgeryHQFT Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
          T.fundamentalGroupEquiv H') ∧
      ∀ H H' : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        IsSurgeryHQFT Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
          T.fundamentalGroupEquiv H' →
        ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  have := T.isEilenbergMacLaneOne.1
  have hdim' : ∀ (m : ℕ) (I : Fin m → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0 := fun m I hI =>
    sum_sphericalTrace_sq_eq (hS 1) hI ▸ hdim
  let L := transportLaws_ofFamily.{0} T.fundamentalGroupEquiv hγ n S hS hdim'
  let U := unionLaws.{0} T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS)
  have := hγ.isIdempotentComplete
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  refine comparison_of_hasRelatedVectors x T γ hγ n S hS hdim ?_
  intro H hH
  obtain ⟨f, hf⟩ := hH.exists_hom_kernel (hγ := hγ) (hS := hS) L U
  exact (hkernel L U).comap f hf

end FurtherProofs.HQFTComparison

end
