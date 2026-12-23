import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Coherence

/-!
# Coherence of Connes fusion

The bimodule-level form of the coherence of Connes fusion: the fusion of two intertwiners is
functorial, and the associator and unitors, as isomorphisms of bimodules, are natural and satisfy
the pentagon, the triangle and the compatibilities of units with fusion.

## Main results

* `FieldTheoryResults.ConformalNets.fuseHom_comp`: interchange of composition and fusion.
* `FieldTheoryResults.ConformalNets.fuseAssoc_natural`: naturality of the associator.
* `FieldTheoryResults.ConformalNets.fuse_pentagon`, `FieldTheoryResults.ConformalNets.fuse_triangle`: coherence.
-/

universe u

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm

noncomputable section

namespace FieldTheoryResults.ConformalNets

open FieldTheoryResults.ConnesFusion (pairVector ext_triple ext_quadruple exists_rep_eq)

variable {H K L G E : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra G} {O : VonNeumannAlgebra E}
  {S : StandardForm N} {T : StandardForm P} {R : StandardForm Q}
  {X X' X'' : Bimodule M N} {Y Y' Y'' : Bimodule N P} {Z Z' : Bimodule P Q} {W : Bimodule Q O}

/-- The composite of two intertwiners, on vectors. -/
theorem comp_toCLM {A B C : Bimodule M N} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toCLM = g.toCLM ∘L f.toCLM := rfl

/-- The identity intertwiner, on vectors. -/
theorem id_toCLM (A : Bimodule M N) : (𝟙 A : A ⟶ A).toCLM = ContinuousLinearMap.id ℂ _ := rfl

/-- A bounded vector pushed forward along an intertwiner. -/
def pushVec (S : StandardForm N) (f : X ⟶ X') : S.boundedVectors X →ₗ[ℂ] S.boundedVectors X' :=
  S.boundedVectorsComp f.toCLM f.comp_right

/-- The value of `pushVec`. -/
@[simp] theorem coe_pushVec (f : X ⟶ X') (ξ : S.boundedVectors X) :
    (pushVec S f ξ : S.space →L[ℂ] X'.space) = f.toCLM ∘L ξ.1 := rfl

/-- The fusion of two intertwiners, `ξ ⊠ η ↦ f ξ ⊠ g η`. -/
def fuseHom (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') : F.toBimodule ⟶ F'.toBimodule :=
  (F.exists_whiskerRight (VonNeumannAlgebra.ConnesFusion.fusion S X' Y) f).choose ≫
    ((VonNeumannAlgebra.ConnesFusion.fusion S X' Y).exists_whiskerLeft F' g).choose

/-- The fusion of two intertwiners on elementary tensors. -/
@[simp] theorem fuseHom_tmul (F : RelativeTensorProduct S X Y)
    (F' : RelativeTensorProduct S X' Y') (f : X ⟶ X') (g : Y ⟶ Y') (ξ η) :
    (fuseHom F F' f g).toCLM (F.tmul ξ η) = F'.tmul (pushVec S f ξ) (g.toCLM η) := by
  rw [fuseHom, comp_toCLM, ContinuousLinearMap.comp_apply,
    (F.exists_whiskerRight (VonNeumannAlgebra.ConnesFusion.fusion S X' Y) f).choose_spec.1,
    ((VonNeumannAlgebra.ConnesFusion.fusion S X' Y).exists_whiskerLeft F' g).choose_spec.1]
  rfl

/-- An intertwiner out of a fusion is determined by its values on elementary tensors. -/
theorem hom_ext_tmul (F : RelativeTensorProduct S X Y) {A : Bimodule M P}
    {f g : F.toBimodule ⟶ A} (h : ∀ ξ η, f.toCLM (F.tmul ξ η) = g.toCLM (F.tmul ξ η)) : f = g :=
  Bimodule.Hom.ext (F.ext_tmul h)

/-- Fusion sends identities to the identity. -/
theorem fuseHom_id (F : RelativeTensorProduct S X Y) : fuseHom F F (𝟙 X) (𝟙 Y) = 𝟙 _ :=
  hom_ext_tmul F fun ξ η => by
    rw [fuseHom_tmul]
    exact congrArg (fun t => F.tmul t η)
      (Subtype.ext (ContinuousLinearMap.id_comp (ξ : S.space →L[ℂ] X.space)))

/-- **Interchange**: fusion respects composition. -/
theorem fuseHom_comp (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y')
    (F'' : RelativeTensorProduct S X'' Y'') (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') :
    fuseHom F F' f g ≫ fuseHom F' F'' f' g' = fuseHom F F'' (f ≫ f') (g ≫ g') :=
  hom_ext_tmul F fun ξ η => by
    rw [comp_toCLM, ContinuousLinearMap.comp_apply, fuseHom_tmul, fuseHom_tmul, fuseHom_tmul]
    rfl

/-- The fusion of two isomorphisms. -/
@[simps]
def fuseIso (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y')
    (f : X ≅ X') (g : Y ≅ Y') : F.toBimodule ≅ F'.toBimodule where
  hom := fuseHom F F' f.hom g.hom
  inv := fuseHom F' F f.inv g.inv
  hom_inv_id := by rw [fuseHom_comp, f.hom_inv_id, g.hom_inv_id, fuseHom_id]
  inv_hom_id := by rw [fuseHom_comp, f.inv_hom_id, g.inv_hom_id, fuseHom_id]

/-- The fusion of two intertwiners on the bounded vector `ξ ⊠ η`. -/
theorem pushVec_fuseHom (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (ξ : S.boundedVectors X) (η : T.boundedVectors Y) :
    pushVec T (fuseHom F F' f g) (pairVector F ξ η) =
      pairVector F' (pushVec S f ξ) (pushVec T g η) :=
  Subtype.ext (ContinuousLinearMap.ext fun v => fuseHom_tmul F F' f g ξ (η.1 v))

/-- An intertwiner out of an iterated fusion is determined by its values on `(ξ ⊠ η) ⊠ ζ`. -/
theorem hom_ext_tmul_tmul (XY : RelativeTensorProduct S X Y)
    (F : RelativeTensorProduct T XY.toBimodule Z) {A : Bimodule M Q} {f g : F.toBimodule ⟶ A}
    (h : ∀ (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (ζ : Z.space),
      f.toCLM (F.tmul (pairVector XY ξ η) ζ) = g.toCLM (F.tmul (pairVector XY ξ η) ζ)) : f = g :=
  Bimodule.Hom.ext (ext_triple F h)

/-- The associator of Connes fusion. -/
def fuseAssoc (XY : RelativeTensorProduct S X Y) (XY_Z : RelativeTensorProduct T XY.toBimodule Z)
    (YZ : RelativeTensorProduct T Y Z) (X_YZ : RelativeTensorProduct S X YZ.toBimodule) :
    XY_Z.toBimodule ≅ X_YZ.toBimodule :=
  (XY.exists_associator XY_Z YZ X_YZ).choose

section

variable (XY : RelativeTensorProduct S X Y) (XY_Z : RelativeTensorProduct T XY.toBimodule Z)
  (YZ : RelativeTensorProduct T Y Z) (X_YZ : RelativeTensorProduct S X YZ.toBimodule)

/-- The associator on elementary tensors. -/
@[simp] theorem fuseAssoc_tmul (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (ζ : Z.space) :
    (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM (XY_Z.tmul (pairVector XY ξ η) ζ) =
      X_YZ.tmul ξ (YZ.tmul η ζ) :=
  (XY.exists_associator XY_Z YZ X_YZ).choose_spec.2 ξ η _ ζ fun _ => rfl

/-- The associator is a unitary. -/
theorem norm_fuseAssoc (v : XY_Z.toBimodule.space) :
    ‖(fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM v‖ = ‖v‖ :=
  (XY.exists_associator XY_Z YZ X_YZ).choose_spec.1 v

/-- The associator is the only intertwiner with its values on `(ξ ⊠ η) ⊠ ζ`. -/
theorem eq_fuseAssoc_hom {f : XY_Z.toBimodule ⟶ X_YZ.toBimodule}
    (h : ∀ (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (ζ : Z.space),
      f.toCLM (XY_Z.tmul (pairVector XY ξ η) ζ) = X_YZ.tmul ξ (YZ.tmul η ζ)) :
    f = (fuseAssoc XY XY_Z YZ X_YZ).hom :=
  hom_ext_tmul_tmul XY XY_Z fun ξ η ζ => (h ξ η ζ).trans (fuseAssoc_tmul XY XY_Z YZ X_YZ ξ η ζ).symm

/-- The associator on the bounded vector `(ξ ⊠ η) ⊠ ζ`. -/
theorem pushVec_fuseAssoc (ξ : S.boundedVectors X) (η : T.boundedVectors Y)
    (ζ : R.boundedVectors Z) :
    pushVec R (fuseAssoc XY XY_Z YZ X_YZ).hom (pairVector XY_Z (pairVector XY ξ η) ζ) =
      pairVector X_YZ ξ (pairVector YZ η ζ) :=
  Subtype.ext (ContinuousLinearMap.ext fun v => fuseAssoc_tmul XY XY_Z YZ X_YZ ξ η (ζ.1 v))

/-- **Naturality of the associator.** -/
theorem fuseAssoc_natural (XY' : RelativeTensorProduct S X' Y')
    (XY_Z' : RelativeTensorProduct T XY'.toBimodule Z') (YZ' : RelativeTensorProduct T Y' Z')
    (X_YZ' : RelativeTensorProduct S X' YZ'.toBimodule)
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    fuseHom XY_Z XY_Z' (fuseHom XY XY' f g) h ≫ (fuseAssoc XY' XY_Z' YZ' X_YZ').hom =
      (fuseAssoc XY XY_Z YZ X_YZ).hom ≫ fuseHom X_YZ X_YZ' f (fuseHom YZ YZ' g h) :=
  hom_ext_tmul_tmul XY XY_Z fun ξ η ζ => by
    rw [comp_toCLM, comp_toCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fuseHom_tmul, pushVec_fuseHom, fuseAssoc_tmul, fuseAssoc_tmul, fuseHom_tmul, fuseHom_tmul]

/-- **Pentagon.** -/
theorem fuse_pentagon (XYZ_W : RelativeTensorProduct R XY_Z.toBimodule W)
    (ZW : RelativeTensorProduct R Z W) (XY_ZW : RelativeTensorProduct T XY.toBimodule ZW.toBimodule)
    (Y_ZW : RelativeTensorProduct T Y ZW.toBimodule)
    (X_Y_ZW : RelativeTensorProduct S X Y_ZW.toBimodule)
    (XYZ'_W : RelativeTensorProduct R X_YZ.toBimodule W)
    (YZ_W : RelativeTensorProduct R YZ.toBimodule W)
    (X_YZW : RelativeTensorProduct S X YZ_W.toBimodule) :
    fuseHom XYZ_W XYZ'_W (fuseAssoc XY XY_Z YZ X_YZ).hom (𝟙 W) ≫
        (fuseAssoc X_YZ XYZ'_W YZ_W X_YZW).hom ≫
          fuseHom X_YZW X_Y_ZW (𝟙 X) (fuseAssoc YZ YZ_W ZW Y_ZW).hom =
      (fuseAssoc XY_Z XYZ_W ZW XY_ZW).hom ≫ (fuseAssoc XY XY_ZW Y_ZW X_Y_ZW).hom := by
  refine Bimodule.Hom.ext (ext_quadruple XY_Z XYZ_W fun ξ η ζ ω => ?_)
  simp only [comp_toCLM, ContinuousLinearMap.comp_apply]
  rw [fuseHom_tmul, pushVec_fuseAssoc, fuseAssoc_tmul, fuseHom_tmul, fuseAssoc_tmul,
    id_toCLM, ContinuousLinearMap.id_apply, fuseAssoc_tmul, fuseAssoc_tmul]
  exact congrArg (fun t => X_Y_ZW.tmul t _) (Subtype.ext (ContinuousLinearMap.id_comp ξ.1))

end

/-- The left unitor `L²(N) ⊠ Y ≅ Y`. -/
def fuseLeftUnit (F : RelativeTensorProduct S S.toBimodule Y) : F.toBimodule ≅ Y :=
  (F.exists_leftUnitor).choose

/-- The left unitor on elementary tensors. -/
theorem fuseLeftUnit_tmul (F : RelativeTensorProduct S S.toBimodule Y)
    (ξ : S.boundedVectors S.toBimodule) (x : N.toStarSubalgebra) (η : Y.space)
    (hx : S.rep x = ξ.1) : (fuseLeftUnit F).hom.toCLM (F.tmul ξ η) = Y.left x η :=
  (F.exists_leftUnitor).choose_spec.2 ξ x η hx

/-- The right unitor `X ⊠ L²(N) ≅ X`. -/
def fuseRightUnit (F : RelativeTensorProduct S X S.toBimodule) : F.toBimodule ≅ X :=
  (F.exists_rightUnitor).choose

/-- The right unitor on elementary tensors. -/
@[simp] theorem fuseRightUnit_tmul (F : RelativeTensorProduct S X S.toBimodule)
    (ξ : S.boundedVectors X) (v : S.space) :
    (fuseRightUnit F).hom.toCLM (F.tmul ξ v) = ξ.1 v :=
  (F.exists_rightUnitor).choose_spec.2 ξ v

/-- The left unitor is a unitary. -/
theorem norm_fuseLeftUnit (F : RelativeTensorProduct S S.toBimodule Y) (v : F.toBimodule.space) :
    ‖(fuseLeftUnit F).hom.toCLM v‖ = ‖v‖ :=
  (F.exists_leftUnitor).choose_spec.1 v

/-- The right unitor is a unitary. -/
theorem norm_fuseRightUnit (F : RelativeTensorProduct S X S.toBimodule)
    (v : F.toBimodule.space) : ‖(fuseRightUnit F).hom.toCLM v‖ = ‖v‖ :=
  (F.exists_rightUnitor).choose_spec.1 v

/-- **Naturality of the left unitor.** -/
theorem fuseLeftUnit_natural (F : RelativeTensorProduct S S.toBimodule Y)
    (F' : RelativeTensorProduct S S.toBimodule Y') (g : Y ⟶ Y') :
    fuseHom F F' (𝟙 _) g ≫ (fuseLeftUnit F').hom = (fuseLeftUnit F).hom ≫ g :=
  hom_ext_tmul F fun ξ η => by
    obtain ⟨x, hx⟩ := exists_rep_eq ξ
    rw [comp_toCLM, comp_toCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fuseHom_tmul, fuseLeftUnit_tmul F ξ x η hx,
      fuseLeftUnit_tmul F' (pushVec S (𝟙 _) ξ) x _ (hx.trans (ContinuousLinearMap.id_comp _).symm)]
    exact (DFunLike.congr_fun (g.comp_left x) η).symm

/-- **Naturality of the right unitor.** -/
theorem fuseRightUnit_natural (F : RelativeTensorProduct S X S.toBimodule)
    (F' : RelativeTensorProduct S X' S.toBimodule) (f : X ⟶ X') :
    fuseHom F F' f (𝟙 _) ≫ (fuseRightUnit F').hom = (fuseRightUnit F).hom ≫ f :=
  hom_ext_tmul F fun ξ η => by
    rw [comp_toCLM, comp_toCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fuseHom_tmul]
    exact (fuseRightUnit_tmul F' _ _).trans
      (congrArg f.toCLM (fuseRightUnit_tmul F ξ η).symm)

/-- **Triangle.** -/
theorem fuse_triangle (XS : RelativeTensorProduct S X S.toBimodule)
    (XS_Y : RelativeTensorProduct S XS.toBimodule Y) (SY : RelativeTensorProduct S S.toBimodule Y)
    (X_SY : RelativeTensorProduct S X SY.toBimodule) (XY : RelativeTensorProduct S X Y) :
    (fuseAssoc XS XS_Y SY X_SY).hom ≫ fuseHom X_SY XY (𝟙 X) (fuseLeftUnit SY).hom =
      fuseHom XS_Y XY (fuseRightUnit XS).hom (𝟙 Y) := by
  refine hom_ext_tmul_tmul XS XS_Y fun ξ η ζ => ?_
  obtain ⟨x, hx⟩ := exists_rep_eq η
  rw [comp_toCLM, ContinuousLinearMap.comp_apply, fuseAssoc_tmul, fuseHom_tmul, fuseHom_tmul,
    fuseLeftUnit_tmul SY η x ζ hx, id_toCLM, ContinuousLinearMap.id_apply]
  refine (XY.tmul_balanced _ _ x ζ ?_).symm
  ext v
  show (fuseRightUnit XS).hom.toCLM (XS.tmul ξ (η.1 v)) = ξ.1 (S.rep x v)
  exact (fuseRightUnit_tmul XS ξ _).trans (congrArg ξ.1 (DFunLike.congr_fun hx.symm v))

/-- The left unitor of a fusion is the fusion of the left unitor of the first factor. -/
theorem fuseLeftUnit_fuse {U : StandardForm M} (UX : RelativeTensorProduct U U.toBimodule X)
    (UX_Y : RelativeTensorProduct S UX.toBimodule Y) (XY : RelativeTensorProduct S X Y)
    (U_XY : RelativeTensorProduct U U.toBimodule XY.toBimodule) :
    (fuseAssoc UX UX_Y XY U_XY).hom ≫ (fuseLeftUnit U_XY).hom =
      fuseHom UX_Y XY (fuseLeftUnit UX).hom (𝟙 Y) := by
  refine hom_ext_tmul_tmul UX UX_Y fun ξ η ζ => ?_
  obtain ⟨x, hx⟩ := exists_rep_eq ξ
  rw [comp_toCLM, ContinuousLinearMap.comp_apply, fuseAssoc_tmul, fuseHom_tmul,
    fuseLeftUnit_tmul U_XY ξ x _ hx]
  refine XY.left_tmul x η _ ζ ?_
  ext v
  exact fuseLeftUnit_tmul UX ξ x (η.1 v) hx

/-- The right unitor of a fusion is the fusion of the right unitor of the second factor. -/
theorem fuseRightUnit_fuse (XY : RelativeTensorProduct S X Y)
    (XY_T : RelativeTensorProduct T XY.toBimodule T.toBimodule)
    (YT : RelativeTensorProduct T Y T.toBimodule) (X_YT : RelativeTensorProduct S X YT.toBimodule) :
    (fuseAssoc XY XY_T YT X_YT).hom ≫ fuseHom X_YT XY (𝟙 X) (fuseRightUnit YT).hom =
      (fuseRightUnit XY_T).hom := by
  refine hom_ext_tmul_tmul XY XY_T fun ξ η ζ => ?_
  rw [comp_toCLM, ContinuousLinearMap.comp_apply, fuseAssoc_tmul, fuseHom_tmul]
  refine (congrArg (XY.tmul _) (fuseRightUnit_tmul YT η ζ)).trans ?_
  refine Eq.trans ?_ (fuseRightUnit_tmul XY_T _ ζ).symm
  exact congrArg (fun t => XY.tmul t _) (Subtype.ext (ContinuousLinearMap.id_comp ξ.1))

/-- On `L²(N) ⊠ L²(N)` the two unitors agree. -/
theorem fuseLeftUnit_eq_fuseRightUnit (F : RelativeTensorProduct S S.toBimodule S.toBimodule) :
    (fuseLeftUnit F).hom = (fuseRightUnit F).hom :=
  hom_ext_tmul F fun ξ η => by
    obtain ⟨x, hx⟩ := exists_rep_eq ξ
    rw [fuseLeftUnit_tmul F ξ x η hx]
    exact (DFunLike.congr_fun hx η).trans (fuseRightUnit_tmul F ξ η).symm

end FieldTheoryResults.ConformalNets
