import Canon.AlgebraicGeometry.Perverse.IntermediateExtension

open CategoryTheory Limits ZeroObject Triangulated

namespace IntermediateExtensionSanity

/-- The image of an isomorphism `f : X ⟶ Y` is isomorphic to `Y` (by `image.ι f`). -/
theorem nonempty_image_iso {E : Type*} [Category* E] {X Y : E} (f : X ⟶ Y) [HasImage f]
    [IsIso f] : Nonempty (image f ≅ Y) := by
  have : IsSplitEpi (image.ι f) := IsSplitEpi.mk' ⟨inv f ≫ factorThruImage f, by simp⟩
  have := isIso_of_mono_of_isSplitEpi (image.ι f)
  exact ⟨asIso (image.ι f)⟩

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU] [IsTriangulated D]
  (R : Recollement DF D DU) {tU : TStructure DU} {tF : TStructure DF}
  (g : R.GluedTStructure tU tF)
  [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]

/-- Characterisation (1.4.22.1): `ᵖj_!B ⟶ ᵖj_{!*}B` is an epimorphism, `ᵖj_{!*}B ⟶ ᵖj_*B` a
monomorphism, and their composite is the comparison morphism `ᵖj_!B ⟶ ᵖj_*B` (the heart having
equalizers, as an abelian category does). -/
theorem exists_epi_mono_factorisation [HasEqualizers g.t.heart.FullSubcategory]
    (B : tU.heart.FullSubcategory) :
    ∃ (e : (R.jLowerShriek.pHeart tU g.t).obj B ⟶ (R.pIntermediateExtension g).obj B)
      (m : (R.pIntermediateExtension g).obj B ⟶ (R.jLowerStar.pHeart tU g.t).obj B),
      Epi e ∧ Mono m ∧ e ≫ m = (R.pHeartCanonicalMap g).app B :=
  ⟨factorThruImage ((R.pHeartCanonicalMap g).app B), image.ι ((R.pHeartCanonicalMap g).app B),
    (inferInstance : Epi (factorThruImage ((R.pHeartCanonicalMap g).app B))),
    (inferInstance : Mono (image.ι ((R.pHeartCanonicalMap g).app B))), image.fac _⟩

/-- Characterisation (1.4.22.1): the factorisation `ᵖj_! ⟶ ᵖj_{!*} ⟶ ᵖj_*` composes to the
comparison morphism `ᵖj_! ⟶ ᵖj_*`. -/
theorem toPointwiseImage_comp_pointwiseImageι :
    NatTrans.toPointwiseImage (R.pHeartCanonicalMap g) ≫
      NatTrans.pointwiseImageι (R.pHeartCanonicalMap g) = R.pHeartCanonicalMap g :=
  NatTrans.ext <| funext fun B => by simp

/-- Degenerate case: `ᵖj_{!*}B` is zero exactly when `ᵖj_!B ⟶ ᵖj_*B` is zero. -/
theorem isZero_iff_pHeartCanonicalMap_app_eq_zero (B : tU.heart.FullSubcategory) :
    IsZero ((R.pIntermediateExtension g).obj B) ↔ (R.pHeartCanonicalMap g).app B = 0 := by
  have : g.t.heart.ContainsZero :=
    ⟨⟨0, isZero_zero D, (g.t.mem_heart_iff 0).2 ⟨inferInstance, inferInstance⟩⟩⟩
  constructor
  · intro hZ
    rw [← image.fac ((R.pHeartCanonicalMap g).app B),
      hZ.eq_of_tgt (factorThruImage ((R.pHeartCanonicalMap g).app B)) 0]
    exact zero_comp
  · intro h
    exact IsZero.of_iso (isZero_zero _) (imageZero' h)

/-- Test (`U = X`): if the canonical morphism (1.4.6.2) `j_!B ⟶ j_*B` is invertible, as it is
when `F` is empty, then `ᵖj_{!*}B ≅ ᵖj_!B` and `ᵖj_{!*}B ≅ ᵖj_*B`. -/
theorem nonempty_iso_of_isIso_canonicalMap (B : tU.heart.FullSubcategory)
    [IsIso (R.canonicalMap.app (tU.heart.ι.obj B))] :
    Nonempty ((R.pIntermediateExtension g).obj B ≅ (R.jLowerShriek.pHeart tU g.t).obj B) ∧
      Nonempty ((R.pIntermediateExtension g).obj B ≅ (R.jLowerStar.pHeart tU g.t).obj B) := by
  have : IsIso ((R.pHeartCanonicalMap g).app B) := by
    change IsIso ((g.t.homology 0).map (R.canonicalMap.app (tU.heart.ι.obj B)))
    infer_instance
  obtain ⟨e⟩ := nonempty_image_iso ((R.pHeartCanonicalMap g).app B)
  exact ⟨⟨e ≪≫ (asIso ((R.pHeartCanonicalMap g).app B)).symm⟩, ⟨e⟩⟩

end IntermediateExtensionSanity
