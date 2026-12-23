import Canon.AlgebraicGeometry.FormalLieVariety.AssociatedGraded

/-!
# Tests for the associated graded algebra of a closed embedding

The graded pieces are the quotients of sheaves, and their product is the one of `O_Y` on
representatives.
-/

section

universe u

open CategoryTheory Limits Opposite MonoidalCategory ComparisonTheorems.GeometricCanonicalBasis

namespace AlgebraicGeometry.Scheme

/-- `μ_{j,k}` multiplies sections: `ℐ_I ⊗ ℐ_J → ℐ_K → O_Y` is `a ⊗ b ↦ ab`. -/
theorem IdealSheafData.idealMul_ι {Y : Scheme.{u}} (I J K : Y.IdealSheafData) (h : I * J ≤ K) :
    I.idealMul J K h ≫ K.idealPresheafι =
      (I.idealPresheafι ⊗ₘ J.idealPresheafι) ≫ (λ_ _).hom := by
  exact (Category.assoc _ _ _).trans ((whisker_eq _ (PreservesKernel.iso_inv_ι
    (SheafOfModules.forget Y.ringCatSheaf)
    (SheafOfModules.unitToPushforwardObjUnit K.subschemeι.toRingCatSheafHom))).trans
      (kernel.lift_ι (C := _root_.PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
        _ _ _))

/-- The inclusion `ℐ_I ⊆ ℐ_J` (`I ≤ J`) commutes with the inclusions into `O_Y`. -/
theorem IdealSheafData.idealPresheafMap_ι {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (h : I ≤ J) : IdealSheafData.idealPresheafMap h ≫ J.idealPresheafι = I.idealPresheafι := by
  exact (Functor.map_comp _ _ _).symm.trans (congrArg (SheafOfModules.forget Y.ringCatSheaf).map
    (kernel.lift_ι (SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom)
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)) _))

/-- `μ` is compatible with shrinking the first factor: `ℐ_{I'} ⊗ ℐ_J → ℐ_I ⊗ ℐ_J → ℐ_K` is
`ℐ_{I'} ⊗ ℐ_J → ℐ_{K'} ⊆ ℐ_K`. -/
theorem IdealSheafData.idealPresheafMap_whiskerRight_idealMul {Y : Scheme.{u}}
    {I' I J K' K : Y.IdealSheafData} (hI : I' ≤ I) (hK : K' ≤ K) (h : I * J ≤ K)
    (h' : I' * J ≤ K') :
    (IdealSheafData.idealPresheafMap hI ▷ J.idealPresheaf) ≫ I.idealMul J K h =
      I'.idealMul J K' h' ≫ IdealSheafData.idealPresheafMap hK := by
  have : Mono K.idealPresheafι := Functor.map_mono (SheafOfModules.forget _) _
  rw [← cancel_mono K.idealPresheafι]
  simp only [Category.assoc, IdealSheafData.idealMul_ι, IdealSheafData.idealPresheafMap_ι,
    whiskerRight_comp_tensorHom_assoc]

/-- The pairing on graded pieces kills `ℐ^{j+1} ⊗ ℐ^k`, so it is a pairing of `ℐ^j/ℐ^{j+1}`. -/
theorem Hom.idealPresheafMap_whiskerRight_gradedPairing {X Y : Scheme.{u}} (i : X ⟶ Y)
    (j k : ℕ) (h : i.ker ^ (j + 1) ≤ i.ker ^ j) :
    (IdealSheafData.idealPresheafMap h ▷ (i.ker ^ k).idealPresheaf) ≫ i.gradedPairing j k = 0 := by
  have hK : i.ker ^ (j + k + 1) ≤ i.ker ^ (j + k) := IdealSheafData.le_def.mpr fun U => by
    simp only [IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_pow_right (j + k).le_succ
  have h' : i.ker ^ (j + 1) * i.ker ^ k ≤ i.ker ^ (j + k + 1) := by
    rw [← pow_add, show j + 1 + k = j + k + 1 by omega]
  unfold Hom.gradedPairing Hom.gradedMul Hom.gradedQuotientPresheaf
  rw [← Category.assoc, IdealSheafData.idealPresheafMap_whiskerRight_idealMul h hK _ h',
    Category.assoc]
  rw [cokernel.condition, comp_zero]

/-- `μ` is compatible with shrinking the second factor: `ℐ_I ⊗ ℐ_{J'} → ℐ_I ⊗ ℐ_J → ℐ_K` is
`ℐ_I ⊗ ℐ_{J'} → ℐ_{K'} ⊆ ℐ_K`. -/
theorem IdealSheafData.idealPresheafMap_whiskerLeft_idealMul {Y : Scheme.{u}}
    {I J' J K' K : Y.IdealSheafData} (hJ : J' ≤ J) (hK : K' ≤ K) (h : I * J ≤ K)
    (h' : I * J' ≤ K') :
    (I.idealPresheaf ◁ IdealSheafData.idealPresheafMap hJ) ≫ I.idealMul J K h =
      I.idealMul J' K' h' ≫ IdealSheafData.idealPresheafMap hK := by
  have : Mono K.idealPresheafι := Functor.map_mono (SheafOfModules.forget _) _
  rw [← cancel_mono K.idealPresheafι]
  simp only [Category.assoc, IdealSheafData.idealMul_ι, IdealSheafData.idealPresheafMap_ι,
    whiskerLeft_comp_tensorHom_assoc]

/-- The pairing on graded pieces kills `ℐ^j ⊗ ℐ^{k+1}`, so it is a pairing of `ℐ^k/ℐ^{k+1}` in the
second factor too. -/
theorem Hom.whiskerLeft_idealPresheafMap_gradedPairing {X Y : Scheme.{u}} (i : X ⟶ Y)
    (j k : ℕ) (h : i.ker ^ (k + 1) ≤ i.ker ^ k) :
    ((i.ker ^ j).idealPresheaf ◁ IdealSheafData.idealPresheafMap h) ≫ i.gradedPairing j k = 0 := by
  have hK : i.ker ^ (j + k + 1) ≤ i.ker ^ (j + k) := IdealSheafData.le_def.mpr fun U => by
    simp only [IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_pow_right (j + k).le_succ
  have h' : i.ker ^ j * i.ker ^ (k + 1) ≤ i.ker ^ (j + k + 1) := by
    rw [← pow_add, show j + (k + 1) = j + k + 1 by omega]
  unfold Hom.gradedPairing Hom.gradedMul Hom.gradedQuotientPresheaf
  rw [← Category.assoc, IdealSheafData.idealPresheafMap_whiskerLeft_idealMul h hK _ h',
    Category.assoc]
  rw [cokernel.condition, comp_zero]

/-- The product of the presheaves `U ↦ ℐ^k(U)/ℐ^{k+1}(U)` is the pairing on representatives:
`[a] ⊗ [b] ↦ [ab]`. -/
theorem Hom.tensorHom_π_gradedQuotientPresheafMul {X Y : Scheme.{u}} (i : X ⟶ Y) (j k : ℕ) :
    ((cokernel.π _ : (i.ker ^ j).idealPresheaf ⟶ i.gradedQuotientPresheaf j) ⊗ₘ
      (cokernel.π _ : (i.ker ^ k).idealPresheaf ⟶ i.gradedQuotientPresheaf k)) ≫
        i.gradedQuotientPresheafMul j k = i.gradedPairing j k := by
  exact (eq_whisker (tensorHom_def _ _) _).trans ((Category.assoc _ _ _).trans
    ((congrArg _ ((PreservesCokernel.π_iso_hom_assoc (tensorLeft _) _ _).trans
      (cokernel.π_desc _ _ _))).trans
        ((PreservesCokernel.π_iso_hom_assoc (tensorRight _) _ _).trans (cokernel.π_desc _ _ _))))

/-- `ℐ^k/ℐ^{k+1}` is the quotient of sheaves of `O_Y`-modules: the cokernel of `ℐ^{k+1} → ℐ^k`. -/
theorem Hom.nonempty_gradedQuotient_iso_cokernel {X Y : Scheme.{u}} (i : X ⟶ Y) (k : ℕ)
    (h : i.ker ^ (k + 1) ≤ i.ker ^ k) :
    Nonempty (i.gradedQuotient k ≅ cokernel (IdealSheafData.idealModuleMap h)) := by
  let L := moduleSheafification (R := Y.presheaf) Y.ringCatSheaf.property
  let ε := asIso (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit
  exact ⟨PreservesCokernel.iso L (IdealSheafData.idealPresheafMap h) ≪≫
    cokernel.mapIso (L.map (IdealSheafData.idealPresheafMap h)) (IdealSheafData.idealModuleMap h)
      (ε.app _) (ε.app _) (ε.hom.naturality (IdealSheafData.idealModuleMap h))⟩

attribute [local instance] isMonoidal_inverseImage_W_toPresheaf

/-- The product of the sheaves `ℐ^k/ℐ^{k+1}` is the one of `O_Y` on representatives. -/
theorem Hom.tensorHom_π_gradedQuotientMul {X Y : Scheme.{u}} (i : X ⟶ Y) (j k : ℕ) :
    let L := moduleSheafification (R := Y.presheaf) Y.ringCatSheaf.property
    (sheafOfModulesMonoidalCategory (R := Y.presheaf) Y.ringCatSheaf.property).tensorHom
        (L.map (cokernel.π _ : (i.ker ^ j).idealPresheaf ⟶ i.gradedQuotientPresheaf j))
        (L.map (cokernel.π _ : (i.ker ^ k).idealPresheaf ⟶ i.gradedQuotientPresheaf k)) ≫
          i.gradedQuotientMul j k =
      (Localization.Monoidal.μ L _ (moduleSheafificationUnitIso _) _ _).hom ≫
        L.map (i.gradedPairing j k) := by
  intro L
  let ε := moduleSheafificationUnitIso (R := Y.presheaf) Y.ringCatSheaf.property
  let W := (Opens.grothendieckTopology Y).W.inverseImage
    (PresheafOfModules.toPresheaf.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
  have h := Functor.LaxMonoidal.μ_natural (Localization.Monoidal.toMonoidalCategory L W ε)
    (cokernel.π _ : (i.ker ^ j).idealPresheaf ⟶ i.gradedQuotientPresheaf j)
    (cokernel.π _ : (i.ker ^ k).idealPresheaf ⟶ i.gradedQuotientPresheaf k)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.map _) h).trans ?_)
  rw [← Hom.tensorHom_π_gradedQuotientPresheafMul]
  exact (Category.assoc _ _ _).trans (congrArg _ (L.map_comp _ _).symm)

/-- The product on `gr_*(X)` kills `gr_{j+1}`-level sections in the first factor, so it pairs
`gr_j(X) ⊗ gr_k(X) → gr_{j+k}(X)`. -/
theorem idealPresheafMap_whiskerRight_gradedPairingOfSection {S : Scheme.{u}}
    {Y : (Over S)ᵒᵖ ⥤ Type u} (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (hs : ∀ n, ((r n).homEquiv (s n)).1 = e.app _ (𝟙 _))
    (j k : ℕ) (h : (s (j + k)).left.ker ^ (j + 1) ≤ (s (j + k)).left.ker ^ j) :
    (IdealSheafData.idealPresheafMap h ▷ ((s (j + k)).left.ker ^ k).idealPresheaf) ≫
      gradedPairingOfSection e r s hs j k = 0 :=
  Hom.idealPresheafMap_whiskerRight_gradedPairing _ j k h

end AlgebraicGeometry.Scheme

end
