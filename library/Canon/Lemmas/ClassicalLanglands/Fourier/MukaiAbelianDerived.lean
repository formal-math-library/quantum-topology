import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.Lemmas.ClassicalLanglands.Fourier.AbelianSetup
import Canon.Lemmas.ClassicalLanglands.Fourier.MukaiFamilyDerived
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The transform with kernel a bundle on a product of abelian varieties, on derived categories

For abelian varieties `A`, `B` over a field, a line bundle on `A × B` and an affine cover of `A`,
pulled back to `A × B`, the transform of complexes of quasi-coherent modules keeps
quasi-isomorphisms, and induces an equivalence of derived categories as soon as some family of
derived categories has the integral functor of the bundle as an equivalence.

## Main results

* `ClassicalLanglands.mapsQuasiIsos_mukaiTransform_preimage`
* `ClassicalLanglands.isEquivalence_descend_mukaiTransform_abelianVariety`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ w₂ u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Simplicial SSet
open AlgebraicGeometry.Scheme (quasicompactSeparated KFlatTuple operatorBase familyValue
  IsDerivedQCohFamily IsFamilyIntegral IsPlacedSheaf)
open AlgebraicGeometry.Scheme.Modules (qcProp)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalLanglands

variable {k : Type u} [Field k] {A B : Over (Spec (CommRingCat.of k))}
  {M : (A ⊗ B).left.Modules} [M.IsQuasicoherent]
  [QuasiCompact (snd A B).left] [QuasiSeparated (snd A B).left]
  {κ : Type} [LinearOrder κ] [Fintype κ] (U : κ → A.left.Opens)
  [∀ s : Finset κ, QuasiCompact (s.inf fun i => (fst A B).left ⁻¹ᵁ U i).ι]

omit [LinearOrder κ] [Fintype κ] [QuasiCompact (snd A B).left] [QuasiSeparated (snd A B).left]
  [∀ s : Finset κ, QuasiCompact (s.inf fun i => (fst A B).left ⁻¹ᵁ U i).ι] in
/-- The pulled back cover has affine meets over the second factor. -/
theorem isAffineOpen_finsetInf_preimage_fst_inf [A.left.IsSeparated]
    (haff : ∀ i, IsAffineOpen (U i)) (s : Finset κ) (hs : s.Nonempty) (W : B.left.Opens)
    (hW : IsAffineOpen W) :
    IsAffineOpen ((s.inf fun i => (fst A B).left ⁻¹ᵁ U i) ⊓ (snd A B).left ⁻¹ᵁ W) := by
  rw [← Scheme.Modules.preimage_finsetInf]
  exact isAffineOpen_preimage_fst_inf_preimage_snd
    (Scheme.Modules.isAffineOpen_finsetInf haff hs) hW

/-- Over a field the transform with a line bundle, for a cover of the first factor, keeps
quasi-isomorphisms. -/
theorem mapsQuasiIsos_mukaiTransform_preimage [A.left.IsSeparated]
    (haff : ∀ i, IsAffineOpen (U i)) (hM : M.IsInvertible) :
    CochainComplex.MapsQuasiIsos
      (mukaiTransform (fst A B) M (snd A B).left fun i => (fst A B).left ⁻¹ᵁ U i) :=
  mapsQuasiIsos_mukaiTransform flat_fst_left hM
    (isAffineOpen_finsetInf_preimage_fst_inf U haff)

variable [GrpObj A] [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))}
  [HasDerivedCategory.{w₁} (qcProp A.left).FullSubcategory]
  [HasDerivedCategory.{w₂} (qcProp B.left).FullSubcategory]
  [CochainComplex.MapsQuasiIsos
    (mukaiTransform (fst A B) M (snd A B).left fun i => (fst A B).left ⁻¹ᵁ U i)]

/-- **If the integral functor of a line bundle on a product of abelian varieties is an
equivalence, so is the transform on derived categories of quasi-coherent modules.** -/
theorem isEquivalence_descend_mukaiTransform_abelianVariety (hcov : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) (hM : M.IsInvertible)
    (h : IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q)
    {hA : quasicompactSeparated _ A} {hB : quasicompactSeparated _ B}
    {hAB : quasicompactSeparated _ (A ⊗ B)}
    {Φ : (familyValue q ⟨A, hA⟩ : SSet.{u + 1}) ⟶ familyValue q ⟨B, hB⟩}
    {c : (familyValue q ⟨A ⊗ B, hAB⟩ : SSet.{u + 1}) _⦋0⦌}
    (hc : IsPlacedSheaf q L (X := ⟨A ⊗ B, hAB⟩) M 0 c)
    (hΦ : IsFamilyIntegral q
      (ObjectProperty.homMk (fst A B) : (⟨A ⊗ B, hAB⟩ :
        (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) ⟶ ⟨A, hA⟩)
      (ObjectProperty.homMk (snd A B) : (⟨A ⊗ B, hAB⟩ :
        (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) ⟶ ⟨B, hB⟩) c Φ)
    (he : InfinityCat.IsEquivalence Φ) :
    (CochainComplex.descend
      (mukaiTransform (fst A B) M (snd A B).left
        fun i => (fst A B).left ⁻¹ᵁ U i)).IsEquivalence := by
  have := hAB.1
  have := hAB.2
  have : A.left.IsSeparated := ⟨by rw [← terminal.comp_from A.hom]; infer_instance⟩
  have : B.left.IsSeparated := ⟨by rw [← terminal.comp_from B.hom]; infer_instance⟩
  have : (A ⊗ B).left.IsSeparated :=
    ⟨by rw [← terminal.comp_from (A ⊗ B).hom]; infer_instance⟩
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : CompactSpace (A ⊗ B).left := QuasiCompact.compactSpace_of_compactSpace (A ⊗ B).hom
  have : QuasiCompact (fst A B).left :=
    inferInstanceAs (QuasiCompact (pullback.fst A.hom B.hom))
  have : QuasiSeparated (fst A B).left :=
    inferInstanceAs (QuasiSeparated (pullback.fst A.hom B.hom))
  let X : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory := ⟨A, hA⟩
  let Y : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory := ⟨B, hB⟩
  let Z : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory := ⟨A ⊗ B, hAB⟩
  let p₁ : Z ⟶ X := ObjectProperty.homMk (fst A B)
  let p₂ : Z ⟶ Y := ObjectProperty.homMk (snd A B)
  have : CochainComplex.MapsQuasiIsos
      (mukaiTransform p₁.hom M p₂.hom.left fun i => (fst A B).left ⁻¹ᵁ U i) :=
    ‹CochainComplex.MapsQuasiIsos
      (mukaiTransform (fst A B) M (snd A B).left fun i => (fst A B).left ⁻¹ᵁ U i)›
  exact isEquivalence_descend_mukaiTransform_of_family h
    (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (Z := ⟨A ⊗ B, hAB⟩)
    (p := p₁) (f := p₂)
    flat_fst_left hM (isAffineOpen_finsetInf_preimage_fst_inf U haff)
    (by rw [← Scheme.Hom.preimage_iSup, hcov]; rfl) hc hΦ he

end ClassicalLanglands

end
