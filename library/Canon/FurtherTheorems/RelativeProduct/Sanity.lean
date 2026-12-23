import Canon.Lemmas.FurtherTheorems.RelativeProduct.Dimension
import Canon.Lemmas.FurtherTheorems.RelativeProduct.TensorAdjoint
import Canon.Lemmas.ModularExtension.Relative.Torsor
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.FurtherTheorems.RelativeProduct
import Canon.ModularExtension.RelativeProduct.Sanity
import Canon.Lemmas.FurtherTheorems.RelativeProduct.SuperVectorSpaces


/-!
# Tests for the relative product over a symmetric category

* Extensions of any two braided fusion categories over `E` have a relative product. Its two
  embeddings agree on `E`, and their images centralize each other.
* The product is a fusion category with trivial Müger centre. Its dimension is the product of the
  dimensions divided by the square of the dimension of `E`, and the central charges add.
* With an extension of `E` itself the product is again a minimal extension of `C`, exactly one up to
  equivalence; it is associative, and commutative over `E`.
* For `E = sVec` it is the relative product over `sVec` of the library, so on the sixteen classes of
  extensions of `sVec` it is the law of `ℤ/16`.
* Over `Rep(ℤ/2)`, embedded as the charges, the toric code is its own square.
* The toric code acts on the extensions of a category that is larger than `sVec`.
* Non-examples: the three fermion category is not the square of the toric code, and `sVec` is not a
  product of extensions of `sVec`.
-/

namespace FurtherTheorems.RelativeProductSanity

universe v w u₀ u u' u₁ u₂

open CategoryTheory MonoidalCategory TensorCat RelativeProduct StandardForms.GaloisSignature

section General

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]
  {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided]

open Limits in
/-- Existence. An extension of `C` and an extension of `D` have a relative product over `E`. -/
theorem exists_of_extensions (hη : IsBraidedFusionOver ℂ η) (hθ : IsBraidedFusionOver ℂ θ)
    (E₁ : MinimalExtension C) (E₂ : MinimalExtension D) :
    ∃ (Z : Type (max 1 u u' v)) (_ : Category.{v} Z) (_ : Preadditive Z) (_ : Linear ℂ Z)
      (_ : MonoidalCategory Z) (_ : BraidedCategory Z) (j : C ⥤ Z) (_ : j.Braided) (l : D ⥤ Z)
      (_ : l.Braided), IsRelativeProduct η θ E₁.ι E₂.ι j l := by
  obtain ⟨_, _, _, _, _, _, h⟩ := id hη
  obtain ⟨_, _, _, _, _, _, h'⟩ := id hθ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, -⟩ := exists_isDeligneProduct
    E₁.isMinimalExtension.hasTrivialMugerCenter E₂.isMinimalExtension.hasTrivialMugerCenter
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  have : MonoidalPreadditive P := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ P := IsMultitensor.monoidalLinear
  have := IsMultitensor.hasCoequalizers ℂ P
  have := IsMultitensor.preservesColimits_tensorLeft ℂ (C := P)
  have := IsMultitensor.preservesColimits_tensorRight ℂ (C := P)
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have hb' : IsProdBraided (revRev T) := hb
  let A := glue (η ⋙ E₁.ι) (θ ⋙ E₂.ι) T
  have hd (c : C) : Centralize ((E₁.ι ⋙ fstFunctor T).obj c) A :=
    canonicalAlgebra.centralize_fst (RevBraided.toRev (η ⋙ E₁.ι)) (θ ⋙ E₂.ι) hb' fun b =>
      Centralize.map E₁.ι (((mugerCenter_iff C).1 (h ▸ η.obj_mem_essImage b)) c).symm
  have hd' (d : D) : Centralize ((E₂.ι ⋙ sndFunctor T).obj d) A :=
    canonicalAlgebra.centralize_snd (RevBraided.toRev (η ⋙ E₁.ι)) (θ ⋙ E₂.ι) hb' fun b =>
      Centralize.map E₂.ι (((mugerCenter_iff D).1 (h' ▸ θ.obj_mem_essImage b)) d).symm
  let _ := Functor.constUnitMonoidalB C (D := E₂.carrier)
  let _ := Functor.constUnitMonoidalB D (D := E₁.carrier)
  obtain ⟨s, _⟩ := exists_prod'_const_iso E₁.ι T
  obtain ⟨s', _⟩ := exists_const_prod'_iso E₂.ι T
  have : NatTrans.IsMonoidal s.symm.hom := inferInstanceAs (NatTrans.IsMonoidal s.inv)
  have : NatTrans.IsMonoidal s'.symm.hom := inferInstanceAs (NatTrans.IsMonoidal s'.inv)
  let j := LocalMod.freeFunctor (E₁.ι ⋙ fstFunctor T) hd
  let l := LocalMod.freeFunctor (E₂.ι ⋙ sndFunctor T) hd'
  have : NatTrans.IsMonoidal j.rightUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal j.rightUnitor.inv)
  have : NatTrans.IsMonoidal l.rightUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal l.rightUnitor.inv)
  obtain ⟨u, _, hu⟩ := ((IsFreeOn.free hd).of_iso_right j.rightUnitor.symm).of_iso_left s.symm
  obtain ⟨w, _, hw⟩ := ((IsFreeOn.free hd').of_iso_right l.rightUnitor.symm).of_iso_left s'.symm
  exact ⟨LocalMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j,
    inferInstance, l, inferInstance, hη, hθ, E₁.isMinimalExtension, E₂.isMinimalExtension, P,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance, hT, hb, A,
    inferInstance, inferInstance, isCondensable_glue _ _ T hb, isGluingAlgebra_glue _ _ T, 𝟭 _,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨u ≫ (Functor.associator j (𝟭 _) (LocalMod.forget A)).hom, inferInstance, fun c => by
      simpa using hu c⟩,
    w ≫ (Functor.associator l (𝟭 _) (LocalMod.forget A)).hom, inferInstance, fun d => by
      simpa using hw d⟩

variable (E₁ : MinimalExtension C) (E₂ : MinimalExtension D)
  {Z : Type u₁} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z} [l.Braided]

/-- Property. The two embeddings agree on `E`, so that they give one of the product of `C` and `D`
over `E`. -/
theorem exists_iso_on_base (h : IsRelativeProduct η θ E₁.ι E₂.ι j l) :
    ∃ e : η ⋙ j ≅ θ ⋙ l, NatTrans.IsMonoidal e.hom := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _,
    hT, hb, A, _, _, hA, hg, H, _, _, _, _, ⟨u, _, hu⟩, w, _, hw⟩ := h
  have hP : IsFusion ℂ P := hT.isFusion
  let _ := Functor.constUnitMonoidalB C (D := E₂.carrier)
  let _ := Functor.constUnitMonoidalB D (D := E₁.carrier)
  obtain ⟨i, _⟩ := exists_prod'_const_iso E₁.ι T
  obtain ⟨i', _⟩ := exists_const_prod'_iso E₂.ι T
  have h1 : IsFreeOn (Functor.prod' E₁.ι ((Functor.const C).obj (𝟙_ _)) ⋙ T) A (j ⋙ H) :=
    ⟨u ≫ (Functor.associator j H (LocalMod.forget A)).inv, inferInstance,
      fun d => isIso_comp_id_act (hu d)⟩
  have h2 : IsFreeOn (Functor.prod' ((Functor.const D).obj (𝟙_ _)) E₂.ι ⋙ T) A (l ⋙ H) :=
    ⟨w ≫ (Functor.associator l H (LocalMod.forget A)).inv, inferInstance,
      fun d => isIso_comp_id_act (hw d)⟩
  obtain ⟨v, hv, hv'⟩ :=
    ((h1.of_iso_left i).comp η).of_iso_left (Functor.associator η E₁.ι (fstFunctor T))
  have h3 : IsFreeOn ((θ ⋙ E₂.ι) ⋙ sndFunctor T) A (η ⋙ j ⋙ H) :=
    exists_isMonoidal_sndFunctor (η ⋙ E₁.ι) (θ ⋙ E₂.ι) T hT hb hg _ v hv hv'
  obtain ⟨e, he⟩ := h3.exists_iso
    (((h2.of_iso_left i').comp θ).of_iso_left (Functor.associator θ E₂.ι (sndFunctor T)))
  let e' : η ⋙ j ≅ θ ⋙ l := NatIso.ofComponents (fun x => H.preimageIso (e.app x)) fun f =>
    H.map_injective (by simpa using e.hom.naturality f)
  have key (x : E) : H.map (e'.hom.app x) = e.hom.app x := by simp [e']
  refine ⟨e', ⟨H.map_injective ?_, fun x y => H.map_injective ?_⟩⟩
  · have h4 := he.unit
    rw [← cancel_epi (Functor.LaxMonoidal.ε H)]
    simpa [key] using h4
  · have h4 := he.tensor x y
    rw [← cancel_epi (Functor.LaxMonoidal.μ H _ _)]
    simpa [key, ← Functor.LaxMonoidal.μ_natural_assoc] using h4

/-- Property. The images of `C` and `D` in the relative product centralize each other. -/
theorem centralize (h : IsRelativeProduct η θ E₁.ι E₂.ι j l) (c : C) (d : D) :
    Centralize (j.obj c) (l.obj d) := by
  obtain ⟨-, -, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _, -, hb, A, _, _, -, -, H, _, _, _, _,
    ⟨u, _, hu⟩, w, _, hw⟩ := h
  have := hw d
  have hd := ((PrTensorLemmas.centralize_sectL_sectR hb _ _).tensor_right
    (centralize_of_isIso (hu c))).of_iso_right (asIso (w.app d ▷ A ≫ ((l ⋙ H).obj d).act))
  exact Centralize.of_map H
    ((centralize_free _ hd).of_iso_left (@asIso _ _ _ _ _ (isIso_freeDesc (hu c))))

/-- Property. The relative product is a fusion category again, with trivial Müger centre. -/
theorem hasTrivialMugerCenter (h : IsRelativeProduct η θ E₁.ι E₂.ι j l) :
    IsFusion ℂ Z ∧ HasTrivialMugerCenter Z := by
  obtain ⟨-, -, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, -, H, _, _, _, _,
    -⟩ := h
  have : IsFusion ℂ P := hT.isFusion
  let _ : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  have hP : HasTrivialMugerCenter P := hasTrivialMugerCenter_of_isDeligneProduct hT hb
    E₁.isMinimalExtension.hasTrivialMugerCenter E₂.isMinimalExtension.hasTrivialMugerCenter
  have : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_isNondegenerate ℂ hP hA
  have h1 : IsBraidedEquivalent ℂ Z (LocalMod A) :=
    ⟨H, inferInstance, IsTensorFunctor.of_isEquivalence H, ‹_›⟩
  exact ⟨h1.symm.isTensorEquivalent.isFusion, h1.hasTrivialMugerCenter_iff.2
    (LocalMod.hasTrivialMugerCenter ℂ hP hA)⟩

/-- Property. The dimension of the relative product of two extensions is the product of their
dimensions, divided by the square of the dimension of `E`. -/
theorem FPdimCat_mul_sq [IsFusion ℂ E] [IsFusion ℂ Z]
    (h : IsRelativeProduct η θ E₁.ι E₂.ι j l) :
    FPdimCat ℂ Z * FPdimCat ℂ E ^ 2 = FPdimCat ℂ E₁.carrier * FPdimCat ℂ E₂.carrier :=
  h.FPdimCat_mul_sq

end General

section Phase

variable {E : Type u₀} [Category.{0} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E]
  {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]
  {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided]
  (E₁ : MinimalExtension C) (E₂ : MinimalExtension D)
  {Z : Type u₁} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion ℂ Z] {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z} [l.Braided]

/-- Property. The phase of the Gauss sum of the relative product of two extensions, the exponential
of its central charge, is the product of their phases. -/
theorem gaussPhase_eq_mul (h : IsRelativeProduct η θ E₁.ι E₂.ι j l) :
    gaussPhase Z = gaussPhase E₁.carrier * gaussPhase E₂.carrier := by
  obtain ⟨-, -, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, -, H, _, _, _, _,
    -⟩ := h
  have : IsFusion ℂ P := hT.isFusion
  let _ : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  have hP : HasTrivialMugerCenter P := hasTrivialMugerCenter_of_isDeligneProduct hT hb
    E₁.isMinimalExtension.hasTrivialMugerCenter E₂.isMinimalExtension.hasTrivialMugerCenter
  have : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_isNondegenerate ℂ hP hA
  have h1 : IsBraidedEquivalent ℂ Z (LocalMod A) :=
    ⟨H, inferInstance, IsTensorFunctor.of_isEquivalence H, ‹_›⟩
  rw [h1.gaussPhase_eq, gaussPhase_localMod hP hA, hT.gaussPhase_eq_mul hb]

end Phase

section Extensions

variable {E : Type w} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {η : E ⥤ C} [η.Braided]

/-- Property. A minimal extension of `C` and one of its Müger centre `E` have exactly one relative
product up to equivalence of extensions. -/
theorem exists_iff_isEquivalentExtension (hη : IsBraidedFusionOver ℂ η) (E₁ : MinimalExtension C)
    (E₂ : MinimalExtension E) :
    ∃ E₃ : MinimalExtension C, ∀ Z : MinimalExtension C,
      IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι Z.ι (η ⋙ Z.ι) ↔ IsEquivalentExtension Z.ι E₃.ι := by
  obtain ⟨E₃, h⟩ := exists_isRelativeProduct hη E₁ E₂
  refine ⟨E₃, fun Z => ⟨fun h' => MinimalExtension.isEquivalentExtension_product h' h (.refl _)
    (.refl _), fun e => ?_⟩⟩
  obtain ⟨_, _, _, _, _, _, hη⟩ := hη
  obtain ⟨F, _, _, _, _, _, _, _, _, _, _, _, _, _, t⟩ := h.exists_isCentralTriple
  obtain ⟨_, _, t⟩ := t.exists_rev e
  exact .of_isCentralTriple hη.symm E₁.isMinimalExtension E₂.isMinimalExtension
    Z.isMinimalExtension t

/-- Property. The relative product of an extension of `C` and one of `E` is an extension of `C`. -/
theorem isMinimalExtension (E₁ : MinimalExtension C) (E₂ : MinimalExtension E) {Z : Type u₁}
    [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z]
    {j : C ⥤ Z} [j.Braided] {l : E ⥤ Z} [l.Braided]
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι j l) : IsMinimalExtension j :=
  MinimalExtension.isMinimalExtension_of_isRelativeProduct h

/-- The identity functor before the second embedding changes nothing. -/
theorem id_comp_iff {E₁ E₂ : MinimalExtension E} {Z : Type u₁} [Category.{v} Z] [Preadditive Z]
    [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] {j : E ⥤ Z} [j.Braided] :
    IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι j (𝟭 E ⋙ j) ↔
      IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι j j := by
  have : NatTrans.IsMonoidal j.leftUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal j.leftUnitor.inv)
  exact ⟨fun h => h.of_iso j.leftUnitor, fun h => h.of_iso j.leftUnitor.symm⟩

/-- Property. Over `E` itself the relative product is commutative. -/
theorem symm_iff [IsFusion ℂ E] (E₁ E₂ E₃ : MinimalExtension E) :
    IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι E₃.ι E₃.ι ↔
      IsRelativeProduct (𝟭 E) (𝟭 E) E₂.ι E₁.ι E₃.ι E₃.ι :=
  ⟨fun h => id_comp_iff.1 (h.symm E₃.isMinimalExtension),
    fun h => id_comp_iff.1 (h.symm E₃.isMinimalExtension)⟩

/-- Property. The relative product is associative: acting by two extensions of `E` one after the
other is acting by their product. -/
theorem assoc {E₁ E₁₂ Z Z' : MinimalExtension C} {E₂ E₃ E₂₃ : MinimalExtension E}
    (h₁ : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₁₂.ι (η ⋙ E₁₂.ι))
    (h₂ : IsRelativeProduct η (𝟭 E) E₁₂.ι E₃.ι Z.ι (η ⋙ Z.ι))
    (h₃ : IsRelativeProduct (𝟭 E) (𝟭 E) E₂.ι E₃.ι E₂₃.ι E₂₃.ι)
    (h₄ : IsRelativeProduct η (𝟭 E) E₁.ι E₂₃.ι Z'.ι (η ⋙ Z'.ι)) :
    IsEquivalentExtension Z.ι Z'.ι :=
  MinimalExtension.isEquivalentExtension_assoc h₁ h₂ (id_comp_iff.2 h₃) h₄

end Extensions

section SVec

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type 1} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₂} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- For `E = sVec` the relative product is the condensation of the diagonal fermion. -/
theorem iff_isDiagonalCondensation {η : SVec.1 ⥤ B} [η.Braided] (hη : IsBraidedFusionOver ℂ η)
    {ι : B ⥤ M} [ι.Braided] (hι : IsMinimalExtension ι) {κ : SVec.1 ⥤ N} [κ.Braided]
    (hκ : IsMinimalExtension κ) {j : B ⥤ Z} [j.Braided] :
    IsRelativeProduct η (𝟭 SVec.1) ι κ j (η ⋙ j) ↔
      IsDiagonalCondensation ι κ j (η.obj SVec.fermion) :=
  isRelativeProduct_iff_isDiagonalCondensation hη hι hκ

/-- For `E = sVec` it is the relative product over `sVec` of the library. -/
theorem iff_isRelativeProductOverSVec {η : SVec.1 ⥤ B} [η.Braided] (hη : IsBraidedFusionOver ℂ η)
    {ι : B ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
    (hι : IsMinimalExtension ι) {κ : SVec.1 ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full]
    [κ.Faithful] (hκ : IsMinimalExtension κ) {j : B ⥤ Z} [j.Braided] :
    IsRelativeProduct η (𝟭 SVec.1) ι κ j (η ⋙ j) ↔ IsRelativeProductOverSVec ι κ j := by
  refine (iff_isDiagonalCondensation hη hι hκ).trans ?_
  obtain ⟨_, _, _, _, _, _, hη⟩ := hη
  have := hι.isFusion
  have := hκ.isFusion
  exact (TensorCat.RelativeProductSanity.iff_of_embedding η hη.symm).symm

/-- Between modular extensions of `sVec` it is the relative product over `sVec` of the library. -/
theorem iff_of_extensions {E₁ E₂ E₃ : ModularExtension SVec.1} :
    IsRelativeProduct (𝟭 SVec.1) (𝟭 SVec.1) E₁.ι E₂.ι E₃.ι E₃.ι ↔
      IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι :=
  (id_comp_iff (E₁ := ⟨_, E₁.ι, E₁.isMinimalExtension⟩)
    (E₂ := ⟨_, E₂.ι, E₂.isMinimalExtension⟩)).symm.trans
    (iff_isRelativeProductOverSVec (isBraidedFusionOver_id SVec.1) E₁.isMinimalExtension
      E₂.isMinimalExtension)

/-- Values. On the sixteen standard extensions of `sVec`, indexed by the sixteenth roots of unity,
the relative product multiplies the roots. -/
theorem std_iff (ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}) :
    IsRelativeProduct (𝟭 SVec.1) (𝟭 SVec.1) (Sixteen.std ξ₁).ι (Sixteen.std ξ₂).ι
      (Sixteen.std ξ₃).ι (Sixteen.std ξ₃).ι ↔ ξ₃.1 = ξ₁.1 * ξ₂.1 :=
  iff_of_extensions.trans (TensorCat.RelativeProductSanity.std_iff ξ₁ ξ₂ ξ₃)

/-- Non-example. The square of the toric code over `sVec` is the toric code and not the three
fermion category. -/
theorem toric_sVec :
    IsRelativeProduct (𝟭 SVec.1) (𝟭 SVec.1) toricSVecExtension.ι toricSVecExtension.ι
        toricSVecExtension.ι toricSVecExtension.ι ∧
      ¬ IsRelativeProduct (𝟭 SVec.1) (𝟭 SVec.1) toricSVecExtension.ι toricSVecExtension.ι
        threeFermionSVecExtension.ι threeFermionSVecExtension.ι :=
  ⟨iff_of_extensions.2 isProductOverSVec_toric_toric,
    fun h => not_isProductOverSVec_toric_toric_threeFermion (iff_of_extensions.1 h)⟩

/-- Non-example. Super vector spaces are not a relative product of two extensions of them: a
relative product of non-degenerate categories is again non-degenerate. -/
theorem not_id_of_extensions (E₁ E₂ : ModularExtension SVec.1) :
    ¬ IsRelativeProduct (𝟭 SVec.1) (𝟭 SVec.1) E₁.ι E₂.ι (𝟭 SVec.1) (𝟭 SVec.1) := fun h =>
  TensorCat.RelativeProductSanity.not_of_hasTrivialMugerCenter
    (isMinimalExtension ⟨_, E₁.ι, E₁.isMinimalExtension⟩ ⟨_, E₂.ι, E₂.isMinimalExtension⟩
      h).hasTrivialMugerCenter TensorCat.RelativeProductSanity.isRelativeProductOverSVec_id_sVec

open VecG groupCohomology in
/-- Example, an action. Over `sVec` the toric code acts on the extensions of a larger category with
Müger centre `sVec`, the product of `sVec` and the toric code; it fixes the square of the toric
code. -/
theorem toricSq : IsRelativeProduct (ofSVec (sVecToSVecToric ℂ)) (𝟭 SVec.1)
    toricSqSVecToricExtension.ι toricSVecExtension.ι toricSqSVecToricExtension.ι
    (ofSVec (sVecToSVecToric ℂ) ⋙ toricSqSVecToricExtension.ι) := by
  obtain ⟨_, _, _, _, hη⟩ := ofSVec_sVecToSVecToric_embedding
  exact (iff_isRelativeProductOverSVec ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hη.symm⟩ toricSqSVecToricExtension.isMinimalExtension
    toricSVecExtension.isMinimalExtension).2 isProductOverSVec_toricSq_toric.1

end SVec

section Charge

open VecG groupCohomology Limits MonObj

/-- The symmetric fusion category `Rep(ℤ/2)`: vector spaces graded by `ℤ/2`, with the braiding
without signs. -/
noncomputable abbrev RepTwo : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))

/-- The braiding of `Rep(ℤ/2)` is symmetric. -/
noncomputable local instance : SymmetricCategory RepTwo where
  symmetry X Y := (VecG.centralize_iff X Y).2 fun _ _ => mul_one 1

/-- The embedding of `Rep(ℤ/2)` in the toric code as the charges `a ↦ (a, 0)`. -/
noncomputable def chargeHom :
    AbelianCocycleHom (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) (toricCocycle ℂ) where
  toMonoidHom := AddMonoidHom.toMultiplicative ((AddMonoidHom.id (ZMod 2)).prod 0)
  map_cocycle _ _ _ := rfl
  map_braid a _ := (congrArg (zsign ℂ) (mul_zero a.toAdd)).trans (zsign_zero ℂ)

/-- The section `(a, b) ↦ ((a, b), (0, b))` of the square of the toric code. -/
noncomputable def chargeSection : AbelianCocycleHom (toricCocycle ℂ)
    (mulAbelianCocycles₃.prod (toricCocycle ℂ) (toricCocycle ℂ)) where
  toMonoidHom := (MonoidHom.id _).prod (AddMonoidHom.toMultiplicative
    ((0 : ZMod 2 × ZMod 2 →+ ZMod 2).prod (AddMonoidHom.snd (ZMod 2) (ZMod 2))))
  map_cocycle _ _ _ := mul_one 1
  map_braid a b := by
    have h : ∀ p q : ZMod 2 × ZMod 2, p.1 * q.2 + 0 * q.2 = p.1 * q.2 := by decide
    exact (zsign_add ℂ _ _).symm.trans (congrArg (zsign ℂ) (h a.toAdd b.toAdd))

/-- The simple objects of `Rep(ℤ/2)` are the unit object and the sign. -/
theorem nonempty_iso_of_simple_repTwo (X : RepTwo) (hX : Simple X) :
    Nonempty (X ≅ 𝟙_ RepTwo) ∨
      Nonempty (X ≅ single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) := by
  obtain ⟨g, ⟨i⟩, -⟩ := existsUnique_iso_single_of_simple _ X hX
  have h : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  obtain rfl | rfl := h g
  · obtain ⟨j⟩ := nonempty_unit_iso_single (k := ℂ)
      (ω := mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
    exact .inl ⟨i ≪≫ j.symm⟩
  · exact .inr ⟨i⟩

/-- The toric code is a minimal extension of `Rep(ℤ/2)`, embedded as the charges. -/
theorem isMinimalExtension_charge :
    IsMinimalExtension (pushforward (k := ℂ) chargeHom.toCocycleHom) := by
  have hM : HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) :=
    toricSVecExtension.isMinimalExtension.hasTrivialMugerCenter
  have : (pushforward (k := ℂ) chargeHom.toCocycleHom).Full :=
    pushforward_full _ fun a b h => congrArg Prod.fst h
  refine (isMinimalExtension_iff_FPdimCat_eq (𝟭 RepTwo) (mugerCenter_eq_essImage_id RepTwo) _
    hM).2 ?_
  rw [VecG.FPdimCat_eq, VecG.FPdimCat_eq]
  norm_num

/-- Example, over a category other than `sVec`. The toric code, with `Rep(ℤ/2)` embedded as the
charges, is its own relative product over `Rep(ℤ/2)`. -/
theorem toric_repTwo : IsRelativeProduct (𝟭 RepTwo) (𝟭 RepTwo) (pushforward chargeHom.toCocycleHom)
    (pushforward chargeHom.toCocycleHom) (pushforward chargeHom.toCocycleHom)
    (pushforward chargeHom.toCocycleHom) := by
  classical
  let ζ := toricCocycle ℂ
  let x : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) :=
    (Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 0))
  have hω : ∀ a b c, (mulAbelianCocycles₃.prod ζ ζ).1.1 a b c = 1 := fun a b c => mul_one 1
  have hx : x * x = 1 := by decide
  have hx1 : x ≠ 1 := by decide
  have hpair (g : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2)) :
      (mulAbelianCocycles₃.prod ζ ζ).1.2 g x * (mulAbelianCocycles₃.prod ζ ζ).1.2 x g =
        zsign ℂ (g.1.toAdd.2 + g.2.toAdd.2) := by
    rw [mulAbelianCocycles₃.prod_braid, mulAbelianCocycles₃.prod_braid, _root_.mul_mul_mul_comm,
      toricCocycle_pairing, toricCocycle_pairing, ← zsign_add]
    congr 1
    have h : ∀ p q : ZMod 2 × ZMod 2,
        p.1 * 0 + 1 * p.2 + (q.1 * 0 + 1 * q.2) = p.2 + q.2 := by decide
    exact h g.1.toAdd g.2.toAdd
  have hc : (mulAbelianCocycles₃.prod ζ ζ).1.2 x x = 1 := by
    rw [mulAbelianCocycles₃.prod_braid]
    have h : ζ.1.2 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) = 1 :=
      (congrArg (zsign ℂ) (mul_zero (1 : ZMod 2))).trans (zsign_zero ℂ)
    exact (congrArg₂ _ h h).trans (mul_one 1)
  let P := VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
  let A : P := lineAlg _ x
  let _ : MonObj A := lineAlgMonObj hω x hx
  have : IsCommMonObj A := isCommMonObj_lineAlg hω x hx hc
  have hA : IsCondensable ℂ A := isCondensable_lineAlg hω x hx hc hx1 two_ne_zero
  have hη : η[A] = lineAlgOne x := rfl
  have hμ : μ[A] = lineAlgMul x hx := rfl
  have : HasCoequalizers P := hasCoequalizers _
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    fun X => preservesColimits_tensorLeft X
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    fun X => preservesColimits_tensorRight X
  let ψ := chargeSection
  have hcen : ∀ d : VecG ℂ (mulAbelianCocycles₃.toCocycle ζ),
      Centralize ((pushforward ψ.toCocycleHom).obj d) A := by
    intro d
    rw [VecG.centralize_iff]
    rintro i (_ | _)
    · exact (mulAbelianCocycles₃.prod ζ ζ).2.pairing_one_right _
    · refine (hpair _).trans ((congrArg (zsign ℂ) ?_).trans (zsign_zero ℂ))
      exact CharTwo.add_self_eq_zero (d.deg i).toAdd.2
  let H : VecG ℂ (mulAbelianCocycles₃.toCocycle ζ) ⥤ LocalMod A :=
    LocalMod.freeFunctor (pushforward ψ.toCocycleHom) hcen
  have hinj : Function.Injective ψ.toMonoidHom := fun a b h => congrArg Prod.fst h
  have hs : ∀ g : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2),
      (g * x).2.toAdd.1 = 0 ↔ ¬ g.2.toAdd.1 = 0 := by
    intro g
    have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
    exact h g.2.toAdd.1
  have hsψ : ∀ h, (ψ.toMonoidHom h).2.toAdd.1 = 0 := fun _ => rfl
  have hF := LocalMod.freeFunctor_full_and_faithful (pushforward ψ.toCocycleHom) hcen
    (fun X Y g => existsUnique_pushforward_map_comp_unit ψ.toCocycleHom hω hη hinj
      (fun h ⟨h', hh'⟩ => (hs _).1 (hh' ▸ hsψ h') (hsψ h)) X Y g)
  have hE := LocalMod.freeFunctor_essSurj (pushforward ψ.toCocycleHom) hcen
    (fun N => exists_isIso_pushforward_whiskerRight_comp_act_of_transversal ψ.toCocycleHom hω hx
      hη hμ (fun g => g.2.toAdd.1 = 0) hs (fun g hg hp => ⟨g.1, by
        have h2 := (zsign_eq_one_iff ℂ two_ne_zero).1 ((hpair g).symm.trans hp)
        have h3 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact Prod.ext rfl (Multiplicative.toAdd.injective (Prod.ext hg.symm (h3 _ _ h2)))⟩) N)
  have : H.IsEquivalence := { faithful := hF.2, full := hF.1, essSurj := hE }
  let _ := Functor.constUnitMonoidalB RepTwo (D := VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))
  have hψ : ∀ b, ψ.toMonoidHom (chargeHom.toMonoidHom b) = (chargeHom.toMonoidHom b, 1) :=
    fun _ => rfl
  have hmon := isMonoidal_extPushUnitNatIso chargeHom chargeHom ψ hψ
  have hT : IsDeligneProduct ℂ (external ζ ζ) := isDeligneProduct_external _ _
  have hb : IsProdBraided (external ζ ζ) := isProdBraided_external _ _
  let s : RepTwo := single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))
  let F : RepTwo ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle ζ) := pushforward chargeHom.toCocycleHom
  have hfull : F.Full := pushforward_full _ fun a b h => congrArg Prod.fst h
  have hfaith : F.Faithful := inferInstance
  let e₁ : F.obj s ≅ single ℂ (mulAbelianCocycles₃.toCocycle ζ) (Multiplicative.ofAdd (1, 0)) :=
    Iso.refl _
  let e : (external ζ ζ).obj (F.obj s, F.obj s) ≅
      single ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) x :=
    (external ζ ζ).mapIso (Iso.prod e₁ e₁) ≪≫ extSingleIso ζ ζ _ _
  obtain ⟨b₀, ⟨hb₀⟩, ⟨e₀⟩⟩ := exists_binaryBicone_lineAlg x e
  obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) x x
  obtain ⟨t'⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
    (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
  obtain ⟨e', he'⟩ := exists_iso_unit_eq_inl_of_isCondensable (k := ℂ) b₀ hb₀ e₀
    ((e ⊗ᵢ e) ≪≫ t ≪≫ eqToIso (by rw [hx]; rfl)) hA
  obtain ⟨t₀⟩ := nonempty_unit_iso_single (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
  have hs1 : IsEmpty (s ≅ 𝟙_ RepTwo) :=
    ⟨fun i => absurd (single_iso_iff.1 ⟨i ≪≫ t₀⟩) (by decide)⟩
  have hglue := (isGluingAlgebra_iff_of_involution (𝟭 RepTwo ⋙ F) F (external ζ ζ) hs1
    nonempty_iso_of_simple_repTwo inferInstance (t' ≪≫ t₀.symm) hT hb hA).2 ⟨b₀, e', ⟨hb₀⟩, he'⟩
  obtain ⟨i, _⟩ := exists_prod'_const_iso F (external ζ ζ)
  have h : IsCondensation
      (Functor.prod' F ((Functor.const RepTwo).obj (𝟙_ _)) ⋙ external ζ ζ) A F :=
    ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
      ((extPushUnitNatIso chargeHom chargeHom ψ hψ).hom ≫ Functor.whiskerLeft F
        (LocalMod.freeUnit (pushforward ψ.toCocycleHom) hcen)) ≫
          (Functor.associator F H (LocalMod.forget A)).inv,
      inferInstance, fun c => isIso_comp_id_act (isIso_comp_whiskerRight_comp A _ _ _
        (LocalMod.isIso_freeUnit_app_whiskerRight_act (pushforward ψ.toCocycleHom) hcen
          (F.obj c)))⟩
  exact (isRelativeProduct_of_isCondensation (isBraidedFusionOver_id RepTwo)
    isMinimalExtension_charge isMinimalExtension_charge hT hb hA hglue
    (h.of_iso i)).of_iso F.leftUnitor

end Charge

end FurtherTheorems.RelativeProductSanity
