import Canon.Lemmas.StandardForms.GaloisSignature.SuperSignature
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.WittGroup.RelativeCenters
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup
import Canon.FurtherTheorems.HigherCentralCharges.Statements

/-!
# The dimension signature on the super Witt group: proof

The homomorphisms on the super Witt group that belong to the single automorphisms of the algebraic
numbers are the coordinates of one homomorphism into the functions on the Galois group.

## Main results

* `FurtherTheorems.HigherCentralCharges.isSlightlyDegenerate_iff_exists_isBraidedFusionOver`: slightly
  degenerate categories and embeddings of super vector spaces.
* `FurtherTheorems.HigherCentralCharges.existsUnique_superWittGroup_monoidHom_dimensionSignature_proved`
-/

universe v u u₁

namespace FurtherTheorems.HigherCentralCharges

open CategoryTheory MonoidalCategory TensorCat StandardForms.GaloisSignature

attribute [local instance 1100] SubsemiringClass.instCharZero

/-- A braided fusion category is slightly degenerate exactly when a braided functor embeds the
super vector spaces onto its Müger centre. -/
theorem isSlightlyDegenerate_iff_exists_isBraidedFusionOver {C : Type u} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] :
    IsSlightlyDegenerate ℂ C ↔
      ∃ (e : (SuperVec ℂ).1 ⥤ C) (_ : e.Braided), IsBraidedFusionOver ℂ e := by
  constructor
  · intro h
    obtain ⟨G, iG, ⟨_, _, _, _, _⟩, hG⟩ :=
      (h : IsBraidedEquivalent ℂ (mugerCenter C).FullSubcategory (SuperVec ℂ).1).symm
    have := iG
    refine ⟨G ⋙ (mugerCenter C).ι, inferInstance, SuperVec.isFusion ℂ, ‹_›, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_⟩
    ext X
    refine ⟨fun ⟨V, ⟨i⟩⟩ => (mugerCenter C).prop_of_iso i (G.obj V).property, fun hX => ?_⟩
    exact ⟨G.objPreimage ⟨X, hX⟩, ⟨(mugerCenter C).ι.mapIso (G.objObjPreimageIso ⟨X, hX⟩)⟩⟩
  · rintro ⟨e, _, h⟩
    have := h.additive
    have := h.linear
    have := h.full
    have := h.faithful
    exact (isBraidedEquivalent_mugerCenter_of_essImage ℂ e h.essImage_eq).symm

/-- The signature of super vector spaces at `σ` is the sign of `σ √2`. -/
theorem dimensionSignature_superVec [RightRigidCategory (SuperVec ℂ).1]
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    dimensionSignature σ (SuperVec ℂ).1 = algebraicSignature σ ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [dimensionSignature, globalDim_superVec, Complex.re_ofNat]

section

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- The dimension signature is the only homomorphism on the super Witt group with its values.

Route: Ng, Rowell, Wang and Zhang (Theorem `thm:cat-dim-sgn`) use two formulas of Drinfeld, Gelaki,
Nikshych and Ostrik.  For `dim Z(A, sVec) = (dim A)² / 2` (their Theorems 2.5 and 3.10) we use
`StandardForms.GaloisSignature.two_mul_globalDim_relativeCenter`; for
`dim (A ⊠_sVec B) = dim A dim B / 2` (their Proposition 4.26) we use
`StandardForms.GaloisSignature.two_mul_globalDim_of_isSuperTensorProduct`, which counts simple local
modules instead of de-equivariantising.  They enter through
`StandardForms.GaloisSignature.exists_superWittGroup_monoidHom`, the homomorphism at one
automorphism; the homomorphism asked for has these as its coordinates, and it is unique because the
classes generate the group. -/
theorem existsUnique_superWittGroup_monoidHom_dimensionSignature_proved :
    Nonempty (RightRigidCategory (SuperVec ℂ).1) ∧ ∀ [RightRigidCategory (SuperVec ℂ).1],
    globalDim ℂ (SuperVec ℂ).1 = 2 ∧
    (∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [IsFusion ℂ C], IsSlightlyDegenerate ℂ C ↔
        ∃ (e : (SuperVec ℂ).1 ⥤ C) (_ : e.Braided), IsBraidedFusionOver ℂ e) ∧
    (∃! I : SuperWittGroup.{0, 0} ℂ →* (Gal(algebraicClosure ℚ ℂ/ℚ) → ℤˣ),
      ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] (e : (SuperVec ℂ).1 ⥤ C)
        [e.Braided] [e.Additive] [e.Linear ℂ] [e.Full] [e.Faithful]
        (he : e.essImage = mugerCenter C) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)),
        I (superWittClass ℂ e he) σ =
            dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 ∧
          I (superWittClass ℂ e he) σ =
            dimensionSignature σ C * algebraicSignature σ (Real.sqrt 2 : ℝ)) ∧
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] (e : (SuperVec ℂ).1 ⥤ C)
      [e.Braided] [e.Additive] [e.Linear ℂ] [e.Full] [e.Faithful]
      (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D] (f : (SuperVec ℂ).1 ⥤ D)
      [f.Braided] [f.Additive] [f.Linear ℂ] [f.Full] [f.Faithful]
      (σ : Gal(algebraicClosure ℚ ℂ/ℚ)),
      (IsSuperWittEquivalent ℂ e f →
        dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 =
          dimensionSignature σ D * dimensionSignature σ (SuperVec ℂ).1) ∧
      ∀ (P : Type u₁) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
        [BraidedCategory P] [RightRigidCategory P], IsSuperTensorProduct ℂ e f P →
        dimensionSignature σ P * dimensionSignature σ (SuperVec ℂ).1 =
          dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 *
            (dimensionSignature σ D * dimensionSignature σ (SuperVec ℂ).1) := by
  refine ⟨(SuperVec.isFusion ℂ).rigid.map fun h => h.toRightRigidCategory,
    fun {_} => ⟨globalDim_superVec,
      fun C _ _ _ _ _ _ => isSlightlyDegenerate_iff_exists_isBraidedFusionOver, ?_,
      fun C _ _ _ _ _ _ _ e _ _ _ _ _ D _ _ _ _ _ _ _ f _ _ _ _ _ σ =>
        ⟨fun h => ?_, fun P _ _ _ _ _ _ h => ?_⟩⟩⟩
  · choose φ hφ using fun σ => exists_superWittGroup_monoidHom σ
    refine ⟨MonoidHom.pi φ, fun C _ _ _ _ _ _ hC e _ _ _ _ _ he σ => ?_, fun I hI => ?_⟩
    · have h := hφ σ ⟨C, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, e, inferInstance, hC, inferInstance, inferInstance, inferInstance,
        inferInstance, he⟩
      exact ⟨h, h.trans (by rw [dimensionSignature_superVec])⟩
    · refine PresentedGroup.ext fun D => funext fun σ => ?_
      let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory ℂ D.Obj
      exact (hI D.Obj D.emb (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D) σ).1.trans
        (hφ σ D).symm
  · rw [dimensionSignature_eq_of_isSuperWittEquivalent σ e f h]
  · rw [dimensionSignature_mul_of_isSuperTensorProduct σ e f h, mul_mul_mul_comm,
      Int.units_mul_self, mul_one]

end

end FurtherTheorems.HigherCentralCharges
