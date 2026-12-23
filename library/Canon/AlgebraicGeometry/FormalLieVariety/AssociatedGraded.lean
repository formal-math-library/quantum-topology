import Canon.AlgebraicGeometry.FormalLieVariety.Infinitesimal
import Canon.FurtherNotions.GeometricCanonicalBasis.DerivedTensor

/-!
# The associated graded algebra of a closed embedding

For a closed embedding `i : X → Y` of schemes with ideal `ℐ`, the quotients `ℐ^k/ℐ^{k+1}` are sheaves
of `O_Y`-modules, and together they form a graded `O_Y/ℐ`-algebra.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.gradedQuotient`: the sheaf `ℐ^k/ℐ^{k+1}`.
* `AlgebraicGeometry.Scheme.Hom.gradedQuotientMul`: the product of the algebra.

See more: Goerss, *Quasi-coherent sheaves on the moduli stack of formal groups*, 1.3.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory ComparisonTheorems.GeometricCanonicalBasis

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

/-- The multiplication `μ_{j,k} : ℐ^j ⊗ ℐ^k → ℐ^{j+k}` of the associated graded `O_Y/ℐ`-algebra
`⊕ ℐ^k/ℐ^{k+1}` of a closed embedding `i : X → Y` with ideal `ℐ = ker i`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def Hom.gradedMul (i : X ⟶ Y) (j k : ℕ) :
    (i.ker ^ j).idealPresheaf ⊗ (i.ker ^ k).idealPresheaf ⟶ (i.ker ^ (j + k)).idealPresheaf :=
  IdealSheafData.idealMul _ _ _ (pow_add i.ker j k).ge

/-- The presheaf of `O_Y`-modules `U ↦ ℐ^k(U)/ℐ^{k+1}(U)` of `i : X → Y`, `ℐ = ker i`. The quotient
`ℐ^k/ℐ^{k+1}` of sheaves is the sheaf associated with it, `gradedQuotient`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def Hom.gradedQuotientPresheaf (i : X ⟶ Y) (k : ℕ) :
    _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  cokernel (IdealSheafData.idealPresheafMap (I := i.ker ^ (k + 1)) (J := i.ker ^ k)
    (IdealSheafData.le_def.mpr fun U => by
      simp only [IdealSheafData.ideal_pow, Pi.pow_apply]
      exact Ideal.pow_le_pow_right k.le_succ))

/-- The pairing `ℐ^j ⊗ ℐ^k → ℐ^{j+k}/ℐ^{j+k+1}` of presheaves induced by `μ_{j,k}`, for
`i : X → Y`; it kills `ℐ^{j+1} ⊗ ℐ^k` and `ℐ^j ⊗ ℐ^{k+1}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def Hom.gradedPairing (i : X ⟶ Y) (j k : ℕ) :
    (i.ker ^ j).idealPresheaf ⊗ (i.ker ^ k).idealPresheaf ⟶ i.gradedQuotientPresheaf (j + k) :=
  i.gradedMul j k ≫ cokernel.π _

/-- The product `(ℐ^j/ℐ^{j+1}) ⊗ (ℐ^k/ℐ^{k+1}) → ℐ^{j+k}/ℐ^{j+k+1}` of the associated graded
`O_Y/ℐ`-algebra `⊕ ℐ^k/ℐ^{k+1}` of `i : X → Y`, `ℐ = ker i`: `gradedPairing` descended through
the cokernel in each factor (`⊗` of presheaves of modules preserves cokernels).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def Hom.gradedQuotientPresheafMul (i : X ⟶ Y) (j k : ℕ) :
    i.gradedQuotientPresheaf j ⊗ i.gradedQuotientPresheaf k ⟶ i.gradedQuotientPresheaf (j + k) :=
  have hle : ∀ n m, n ≤ m → i.ker ^ m ≤ i.ker ^ n := fun n m h =>
    IdealSheafData.le_def.mpr fun U => by
      simp only [IdealSheafData.ideal_pow, Pi.pow_apply]
      exact Ideal.pow_le_pow_right h
  have hmono : ∀ I : Y.IdealSheafData, Mono I.idealPresheafι := fun _ =>
    Functor.map_mono (SheafOfModules.forget _) _
  have hmap : ∀ {I J : Y.IdealSheafData} (h : I ≤ J),
      IdealSheafData.idealPresheafMap h ≫ J.idealPresheafι = I.idealPresheafι := fun {I J} h =>
    (Functor.map_comp _ _ _).symm.trans (congrArg (SheafOfModules.forget Y.ringCatSheaf).map
      (kernel.lift_ι (SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom)
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)) _))
  have hmul : ∀ (I J K : Y.IdealSheafData) (h : I * J ≤ K),
      I.idealMul J K h ≫ K.idealPresheafι = (I.idealPresheafι ⊗ₘ J.idealPresheafι) ≫ (λ_ _).hom :=
    fun I J K h => (Category.assoc _ _ _).trans ((whisker_eq _ (PreservesKernel.iso_inv_ι
      (SheafOfModules.forget Y.ringCatSheaf)
      (SheafOfModules.unitToPushforwardObjUnit K.subschemeι.toRingCatSheafHom))).trans
        (kernel.lift_ι (C := _root_.PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
          _ _ _))
  have hleft : IdealSheafData.idealPresheafMap (hle j (j + 1) j.le_succ) ▷
      (i.ker ^ k).idealPresheaf ≫ i.gradedPairing j k = 0 := by
    have e : IdealSheafData.idealPresheafMap (hle j (j + 1) j.le_succ) ▷
        (i.ker ^ k).idealPresheaf ≫ i.gradedMul j k =
        IdealSheafData.idealMul _ _ (i.ker ^ (j + k + 1))
          (by rw [← pow_add, show j + 1 + k = j + k + 1 by omega]) ≫
        IdealSheafData.idealPresheafMap (hle (j + k) (j + k + 1) (j + k).le_succ) := by
      have := hmono (i.ker ^ (j + k))
      rw [← cancel_mono (i.ker ^ (j + k)).idealPresheafι]
      simp only [Hom.gradedMul, Category.assoc, hmul, hmap, whiskerRight_comp_tensorHom_assoc]
    unfold Hom.gradedPairing Hom.gradedQuotientPresheaf
    rw [← Category.assoc, e, Category.assoc, cokernel.condition, comp_zero]
  have hright : (i.ker ^ j).idealPresheaf ◁
      IdealSheafData.idealPresheafMap (hle k (k + 1) k.le_succ) ≫ i.gradedPairing j k = 0 := by
    have e : (i.ker ^ j).idealPresheaf ◁ IdealSheafData.idealPresheafMap
        (hle k (k + 1) k.le_succ) ≫ i.gradedMul j k =
        IdealSheafData.idealMul _ _ (i.ker ^ (j + k + 1))
          (by rw [← pow_add, show j + (k + 1) = j + k + 1 by omega]) ≫
        IdealSheafData.idealPresheafMap (hle (j + k) (j + k + 1) (j + k).le_succ) := by
      have := hmono (i.ker ^ (j + k))
      rw [← cancel_mono (i.ker ^ (j + k)).idealPresheafι]
      simp only [Hom.gradedMul, Category.assoc, hmul, hmap, whiskerLeft_comp_tensorHom_assoc]
    unfold Hom.gradedPairing Hom.gradedQuotientPresheaf
    rw [← Category.assoc, e, Category.assoc, cokernel.condition, comp_zero]
  let pl : i.gradedQuotientPresheaf j ⊗ (i.ker ^ k).idealPresheaf ⟶
      i.gradedQuotientPresheaf (j + k) :=
    (PreservesCokernel.iso (tensorRight (i.ker ^ k).idealPresheaf) _).hom ≫
      cokernel.desc _ (i.gradedPairing j k) hleft
  have hpl : i.gradedQuotientPresheaf j ◁
      IdealSheafData.idealPresheafMap (hle k (k + 1) k.le_succ) ≫ pl = 0 := by
    have : Epi (cokernel.π (IdealSheafData.idealPresheafMap (hle j (j + 1) j.le_succ)) ▷
        (i.ker ^ (k + 1)).idealPresheaf) :=
      (tensorRight (i.ker ^ (k + 1)).idealPresheaf).map_epi _
    refine (cancel_epi (cokernel.π (IdealSheafData.idealPresheafMap (hle j (j + 1) j.le_succ)) ▷
        (i.ker ^ (k + 1)).idealPresheaf)).mp ?_
    have hπ : cokernel.π (IdealSheafData.idealPresheafMap (hle j (j + 1) j.le_succ)) ▷
        (i.ker ^ k).idealPresheaf ≫ pl = i.gradedPairing j k :=
      (PreservesCokernel.π_iso_hom_assoc (tensorRight _) _ _).trans (cokernel.π_desc _ _ _)
    exact ((whisker_exchange_assoc _ _ _).symm.trans ((congrArg _ hπ).trans hright)).trans
      comp_zero.symm
  (PreservesCokernel.iso (tensorLeft (i.gradedQuotientPresheaf j)) _).hom ≫ cokernel.desc _ pl hpl

/-- The `k`-th graded piece `ℐ^k/ℐ^{k+1}` on `Y` of the associated graded `O_Y/ℐ`-algebra of
`i : X → Y`, `ℐ = ker i`: the sheaf associated with `U ↦ ℐ^k(U)/ℐ^{k+1}(U)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def Hom.gradedQuotient (i : X ⟶ Y) (k : ℕ) : Y.Modules :=
  (moduleSheafification (R := Y.presheaf) Y.ringCatSheaf.property).obj (i.gradedQuotientPresheaf k)

attribute [local instance] isMonoidal_inverseImage_W_toPresheaf

/-- The product `(ℐ^j/ℐ^{j+1}) ⊗ (ℐ^k/ℐ^{k+1}) → ℐ^{j+k}/ℐ^{j+k+1}` of the associated graded
`O_Y/ℐ`-algebra `⊕ ℐ^k/ℐ^{k+1}` of `i : X → Y`, `ℐ = ker i`, from the tensor product of sheaves of
`O_Y`-modules: the morphism of sheaves associated with `[a] ⊗ [b] ↦ [ab]`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 24, prose.
Catalogue: ht-con-associated-graded-ring-of-an-ideal-sheaf-version. -/
noncomputable def Hom.gradedQuotientMul (i : X ⟶ Y) (j k : ℕ) :
    (sheafOfModulesMonoidalCategory (R := Y.presheaf) Y.ringCatSheaf.property).tensorObj
      (i.gradedQuotient j) (i.gradedQuotient k) ⟶ i.gradedQuotient (j + k) :=
  (Localization.Monoidal.μ (moduleSheafification (R := Y.presheaf) Y.ringCatSheaf.property) _
      (moduleSheafificationUnitIso (R := Y.presheaf) Y.ringCatSheaf.property) _ _).hom ≫
    (moduleSheafification (R := Y.presheaf) Y.ringCatSheaf.property).map
      (i.gradedQuotientPresheafMul j k)

/-- The pairing `ℐ^j ⊗ ℐ^k → ℐ^{j+k}/ℐ^{j+k+1}` of presheaves for the ideal `ℐ` of
`S → X_{j+k}` (`Hom.gradedPairing`), of a sheaf `X` over `S` with section `e`, each `X_n`
represented by `T n` with `s n ↔ e`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.28(3).
Catalogue: ht-con-associated-graded-ring-of-an-fpqc-sheaf-with-a-section. -/
noncomputable def gradedPairingOfSection {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (_hs : ∀ n, ((r n).homEquiv (s n)).1 = e.app _ (𝟙 _))
    (j k : ℕ) :
    ((s (j + k)).left.ker ^ j).idealPresheaf ⊗ ((s (j + k)).left.ker ^ k).idealPresheaf ⟶
      (s (j + k)).left.gradedQuotientPresheaf (j + k) :=
  (s (j + k)).left.gradedPairing j k

/-- The product `gr_j(X) ⊗ gr_k(X) → gr_{j+k}(X)` of the associated graded ring of a sheaf `X`
over `S` with section `e`, each `X_n` represented by `T n` with `s n ↔ e`, on the graded
quotients `ℐ^k/ℐ^{k+1}` of `S → X_{j+k}` (`Hom.gradedQuotientMul`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.28(3).
Catalogue: ht-con-associated-graded-ring-of-an-fpqc-sheaf-with-a-section. -/
noncomputable def gradedQuotientMulOfSection {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (_hs : ∀ n, ((r n).homEquiv (s n)).1 = e.app _ (𝟙 _))
    (j k : ℕ) :
    (sheafOfModulesMonoidalCategory (R := (T (j + k)).left.presheaf)
        (T (j + k)).left.ringCatSheaf.property).tensorObj
      ((s (j + k)).left.gradedQuotient j) ((s (j + k)).left.gradedQuotient k) ⟶
        (s (j + k)).left.gradedQuotient (j + k) :=
  (s (j + k)).left.gradedQuotientMul j k

end AlgebraicGeometry.Scheme
