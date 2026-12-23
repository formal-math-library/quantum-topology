import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOverLinear
import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled
import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.Functor
import Canon.Models.SVecRepZ2

noncomputable section

namespace CenterOverLinearSanity

open CategoryTheory MonoidalCategory PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `sVec` as a braided fusion category over itself through the identity (every object is
transparent, `sVec` being symmetric), as the library's `BraidedCategoryOver`.
See more: Lan, Kong, Wen, Modular extensions, Definition 3.10, pdf p. 12; `ι_0`, pdf p. 3.
Catalogue: qt-def-super-witt-group. -/
def sVecBraidedOver : BraidedCategoryOver ℂ SVecFD SVecFD where
  toFunctor := 𝟭 SVecFD
  obj_mem_mugerCenter := fun X Y => SymmetricCategory.symmetry X Y

/-- `sVec` as a fusion category over itself in the sense of DGNO (Remark 4.17): the central
functor `X ↦ (X, c̃(X, -))`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
def sVecCentral : FusionCategoryOverSymmetric ℂ SVecFD SVecFD :=
  sVecBraidedOver.toFusionCategoryOverSymmetric

/-- The central functor of `sVecCentral` is full: a morphism of `Z(sVec)` between objects
`(X, c̃(X, -))` is any morphism of `sVec`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
instance sVecCentral_full : sVecCentral.toFunctor.Full :=
  ⟨fun {_ _} g => ⟨g.f, Center.ext _ _ rfl⟩⟩

/-- The central functor of `sVecCentral` is faithful.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
instance sVecCentral_faithful : sVecCentral.toFunctor.Faithful :=
  ⟨fun {_ _} _ _ h => congrArg Center.Hom.f h⟩

/-- `sVec` as a fusion category over itself (Definition 5.10), through the bridge from DGNO's
notion.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
abbrev sVecOver : FusionCatOver ℂ SVecFD :=
  FusionCatOver.ofOverSymmetric (FusionCat.mk SVecFD) sVecCentral

attribute [local instance] FusionCatOver.ofOverSymmetric_additive
  FusionCatOver.ofOverSymmetric_linear

/-- The braiding of the fermion with itself in `sVec` is `-1`.
See more: Lan, Kong, Wen, Modular extensions, sVec with its `Z_2`-graded braiding, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem braiding_odd : (β_ SVecFD.odd SVecFD.odd).hom = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) :=
  SVecFD.braiding_odd

/-- The bridge carries the central functor of DGNO: in `Z(sVec)` the half-braiding of `T(f)` at
`f` is `-1` (the reversed braiding `c_{f,f}⁻¹`), not a trivial half-braiding.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem sVecOver_halfBraiding_odd :
    ((sVecOver.T.toFunctor.obj SVecFD.odd).2.β SVecFD.odd).hom =
      -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  change (β_ SVecFD.odd SVecFD.odd).inv = _
  exact Iso.inv_ext (by
    rw [braiding_odd, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg])

/-- The composite `sVec → Z(sVec) → sVec` of the bridge is additive (`ofOverSymmetric_additive`
at `sVec`): it sends `c_{f,f} = -1` to `-1`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem composite_map_braiding_odd :
    haveI := FusionCatOver.ofOverSymmetric_additive (FusionCat.mk SVecFD) sVecCentral
    (sVecOver.T.toFunctor ⋙ Center.forget _).map (β_ SVecFD.odd SVecFD.odd).hom =
      -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  have := FusionCatOver.ofOverSymmetric_additive (FusionCat.mk SVecFD) sVecCentral
  rw [braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id]
  rfl

/-- The composite `sVec → Z(sVec) → sVec` of the bridge is `ℂ`-linear (`ofOverSymmetric_linear`
at `sVec`): it sends `2 • c_{f,f}` to `-2`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem composite_map_smul_braiding_odd :
    (sVecOver.T.toFunctor ⋙ Center.forget _).map ((2 : ℂ) • (β_ SVecFD.odd SVecFD.odd).hom) =
      (-2 : ℂ) • 𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  have := FusionCatOver.ofOverSymmetric_linear (FusionCat.mk SVecFD) sVecCentral
  rw [Functor.map_smul, braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id,
    smul_neg, ← neg_smul]
  rfl

/-- `T : sVec ⥤ Z(sVec)` is additive (`FusionCatOver.T_additive` at `sVec`): in `Z(sVec)`,
`T(c_{f,f}) = -1`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem T_map_braiding_odd :
    haveI := sVecOver.T_additive
    sVecOver.T.toFunctor.map (β_ SVecFD.odd SVecFD.odd).hom = -𝟙 _ := by
  have := sVecOver.T_additive
  rw [braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id]

/-- `T : sVec ⥤ Z(sVec)` is `ℂ`-linear (`FusionCatOver.T_linear` at `sVec`): in `Z(sVec)`,
`T(2 • c_{f,f}) = -2`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem T_map_smul_braiding_odd :
    haveI := sVecOver.T_additive
    sVecOver.T.toFunctor.map ((2 : ℂ) • (β_ SVecFD.odd SVecFD.odd).hom) = (-2 : ℂ) • 𝟙 _ := by
  have := sVecOver.T_additive
  have := sVecOver.T_linear
  rw [Functor.map_smul, braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id,
    smul_neg, ← neg_smul]

/-- The embedding `η : sVec ⥤ Z_{/sVec}(sVec)` is additive (`centerOverη_additive` at `sVec`):
`η(c_{f,f}) = -1` in `Z_{/sVec}(sVec)`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem η_map_braiding_odd :
    haveI := sVecOver.centerOverη_additive
    sVecOver.centerOverη.map (β_ SVecFD.odd SVecFD.odd).hom = -𝟙 _ := by
  have := sVecOver.centerOverη_additive
  rw [braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id]

/-- The embedding `η : sVec ⥤ Z_{/sVec}(sVec)` is `ℂ`-linear (`centerOverη_linear` at `sVec`):
`η(2 • c_{f,f}) = -2` in `Z_{/sVec}(sVec)`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem η_map_smul_braiding_odd :
    haveI := sVecOver.centerOverη_additive
    sVecOver.centerOverη.map ((2 : ℂ) • (β_ SVecFD.odd SVecFD.odd).hom) = (-2 : ℂ) • 𝟙 _ := by
  have := sVecOver.centerOverη_additive
  have := sVecOver.centerOverη_linear
  rw [Functor.map_smul, braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id,
    smul_neg, ← neg_smul]

/-- The embedding of `sVec` into `Z_{/sVec}(sVec)` as a `BraidedCategoryOver`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
abbrev ηOver : BraidedCategoryOver ℂ SVecFD sVecOver.CenterOver :=
  sVecOver.centerOverBraidedOver

/-- `centerOverBraidedOver` at `sVec`, its functor: it sends `c_{f,f}` to `-1` and
`2 • c_{f,f}` to `-2` in `Z_{/sVec}(sVec)` (a functor constant at `𝟙` fails the first).
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem ηOver_map_braiding_odd :
    ηOver.toFunctor.map (β_ SVecFD.odd SVecFD.odd).hom = -𝟙 _ ∧
      ηOver.toFunctor.map ((2 : ℂ) • (β_ SVecFD.odd SVecFD.odd).hom) = (-2 : ℂ) • 𝟙 _ := by
  constructor
  · rw [braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id]
  · rw [Functor.map_smul, braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id,
    smul_neg, ← neg_smul]

/-- `centerOverBraidedOver` at `sVec`, its field into the Müger centre: `η(f)` is transparent in
`Z_{/sVec}(sVec)`, although the braiding of `Z_{/sVec}(sVec)` at `(η f, η f)` is `-1` (the Müger
centre is not the objects with trivial self-braiding).
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem ηOver_odd_transparent :
    BraidedCategory.mugerCenter _ (ηOver.toFunctor.obj SVecFD.odd) ∧
      (β_ (ηOver.toFunctor.obj SVecFD.odd) (ηOver.toFunctor.obj SVecFD.odd)).hom.hom.f =
        -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  refine ⟨ηOver.obj_mem_mugerCenter SVecFD.odd, ?_⟩
  change (β_ SVecFD.odd SVecFD.odd).inv = _
  exact Iso.inv_ext (by
    rw [braiding_odd, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg])

/-- `toOverSymmetric` at `sVec`: the composite `sVec → sVec` of the recovered DGNO fusion
category over `sVec` sends `c_{f,f}` to `-1` and `2 • c_{f,f}` to `-2`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem toOverSymmetric_map_braiding_odd :
    (sVecOver.toOverSymmetric.toFunctor ⋙ Center.forget _).map (β_ SVecFD.odd SVecFD.odd).hom =
        -𝟙 (SVecFD.odd ⊗ SVecFD.odd) ∧
      (sVecOver.toOverSymmetric.toFunctor ⋙ Center.forget _).map
          ((2 : ℂ) • (β_ SVecFD.odd SVecFD.odd).hom) =
        (-2 : ℂ) • 𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  constructor
  · rw [braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id]
    rfl
  · rw [Functor.map_smul, braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id,
    smul_neg, ← neg_smul]
    rfl

/-- `sVec ⊠ Rep(ℤ/2)` (`Vec_{ℤ/2 × ℤ/2}` with the super sign on the first coordinate) as a fusion
category over `sVec` through the bridge: a carrier that is not `sVec`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
abbrev sVecRepBridge : FusionCatOver ℂ SVecFD :=
  FusionCatOver.ofOverSymmetric (FusionCat.mk SVecRepZ2.Cat) SVecRepZ2.central

/-- The chain at a carrier that is not `E`: `centerOverBraidedOver` applies to `sVec ⊠ Rep(ℤ/2)`
over `sVec` (its hypotheses, additivity and `ℂ`-linearity of `E → Z(A) → A`, are met by
`ofOverSymmetric_additive`, `ofOverSymmetric_linear`), and its functor sends `c_{f,f}` to `-1` and
`2 • c_{f,f}` to `-2` in `Z_{/sVec}(sVec ⊠ Rep(ℤ/2))`, with `η(f)` transparent there.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem sVecRep_ηOver_map_braiding_odd :
    sVecRepBridge.centerOverBraidedOver.toFunctor.map (β_ SVecFD.odd SVecFD.odd).hom = -𝟙 _ ∧
      sVecRepBridge.centerOverBraidedOver.toFunctor.map
          ((2 : ℂ) • (β_ SVecFD.odd SVecFD.odd).hom) = (-2 : ℂ) • 𝟙 _ ∧
      BraidedCategory.mugerCenter _
        (sVecRepBridge.centerOverBraidedOver.toFunctor.obj SVecFD.odd) := by
  refine ⟨?_, ?_, sVecRepBridge.centerOverBraidedOver.obj_mem_mugerCenter SVecFD.odd⟩
  · rw [braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id]
  · rw [Functor.map_smul, braiding_odd, Functor.map_neg, CategoryTheory.Functor.map_id,
      smul_neg, ← neg_smul]

end CenterOverLinearSanity

namespace CenterAbelianSanity

open CategoryTheory MonoidalCategory PointedFusion Limits
open scoped PointedFusion.HMat PointedFusion.GMat CategoryTheory.Center

attribute [local instance] MonoidalCategory.preservesFiniteLimits_tensorLeft_of_rigid
  MonoidalCategory.preservesFiniteLimits_tensorRight_of_rigid
  MonoidalCategory.preservesFiniteColimits_tensorLeft_of_rigid
  MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid

/-- `T(f) = (f, c̃(f, -))` in `Z(sVec)`, the fermion with the reversed braiding as half-braiding.
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8; `ι_0`, pdf p. 3.
Catalogue: qt-def-super-witt-group. -/
abbrev Tf : Center SVecFD :=
  ⟨SVecFD.odd, ((FusionCatOver.self ℂ SVecFD).T.toFunctor.obj SVecFD.odd).2⟩

/-- `T(𝟙)` in `Z(sVec)`.
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8; `ι_0`, pdf p. 3.
Catalogue: qt-def-super-witt-group. -/
abbrev T1 : Center SVecFD :=
  ⟨𝟙_ SVecFD, ((FusionCatOver.self ℂ SVecFD).T.toFunctor.obj (𝟙_ SVecFD)).2⟩

/-- The half-braiding of `T(f)` at `f` is `-1`.
See more: Lan, Kong, Wen, Modular extensions, sVec with its `Z_2`-graded braiding, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem Tf_β_odd : (Tf.2.β SVecFD.odd).hom = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  change (β_ SVecFD.odd SVecFD.odd).inv = _
  exact Iso.inv_ext (by
    rw [SVecFD.braiding_odd, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
      neg_neg])

/-- `Z(sVec)` is abelian (`Center.abelian`, through the four exactness lemmas of a rigid
category, applied at `sVec`).
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center `Z(C)` of a fusion category,
  a braided fusion category, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
noncomputable example : Abelian (Center SVecFD) := Center.abelian ..

/-- The kernel of the zero endomorphism of `T(f)` in `Z(sVec)` carries the half-braiding of
`T(f)`: at `f` it is `-1` on `ker ⊗ f` (a kernel given a trivial half-braiding would give `+1`).
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem kernel_zero_β_odd :
    ((Center.kernelObj (0 : Tf ⟶ Tf)).2.β SVecFD.odd).hom ≫
        SVecFD.odd ◁ kernel.ι (0 : Tf ⟶ Tf).f =
      -(kernel.ι (0 : Tf ⟶ Tf).f ▷ SVecFD.odd) :=
  (Center.kernelβHom_comp (0 : Tf ⟶ Tf) SVecFD.odd).trans (by
    rw [Tf_β_odd, Preadditive.comp_neg, Category.comp_id])

/-- The cokernel of the zero endomorphism of `T(f)` in `Z(sVec)` carries the half-braiding of
`T(f)`: at `f` it is `-1` on `coker ⊗ f`.
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem cokernel_zero_β_odd :
    cokernel.π (0 : Tf ⟶ Tf).f ▷ SVecFD.odd ≫
        ((Center.cokernelObj (0 : Tf ⟶ Tf)).2.β SVecFD.odd).hom =
      -(SVecFD.odd ◁ cokernel.π (0 : Tf ⟶ Tf).f) := by
  change _ ≫ Center.cokernelβHom _ _ = _
  rw [Center.cokernel_π_comp_βHom, Tf_β_odd, Preadditive.neg_comp, Category.id_comp]

/-- `T(f) ⊞ T(𝟙)` in `Z(sVec)`: on the first summand its half-braiding at `f` is `-1`, on the
second it is the one of `T(𝟙)`: the biproduct is not given one braiding for both summands.
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem biprod_β_odd :
    biprod.inl ▷ SVecFD.odd ≫ ((Center.biprodObj Tf T1).2.β SVecFD.odd).hom =
        -(SVecFD.odd ◁ biprod.inl) ∧
      biprod.inr ▷ SVecFD.odd ≫ ((Center.biprodObj Tf T1).2.β SVecFD.odd).hom =
        (T1.2.β SVecFD.odd).hom ≫ SVecFD.odd ◁ biprod.inr := by
  constructor
  · change _ ≫ Center.biprodβHom _ _ _ = _
    rw [Center.inl_biprodβHom, Tf_β_odd, Preadditive.neg_comp, Category.id_comp]
  · exact Center.inr_biprodβHom Tf T1 SVecFD.odd

/-- In `Z(sVec)` the kernel and the cokernel of the identity of `T(f)` are zero objects
(`Center.kernelObj`, `Center.cokernelObj` at a concrete iso; a kernel that kept the source, or
a cokernel that kept the target, fails).
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem kernel_cokernel_id_isZero :
    IsZero (Center.kernelObj (𝟙 Tf)) ∧ IsZero (Center.cokernelObj (𝟙 Tf)) := by
  have hz : ∀ X : Center SVecFD, IsZero X.1 → IsZero X := fun X h =>
    (IsZero.iff_id_eq_zero _).2 (Center.ext _ _ ((IsZero.iff_id_eq_zero _).1 h))
  exact ⟨hz _ (isZero_kernel_of_mono (𝟙 Tf.1)), hz _ (isZero_cokernel_of_epi (𝟙 Tf.1))⟩

/-- The zero object of `Z(sVec)` (`Center.zeroObj`, `Center.isZero_zeroObj` at `sVec`).
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem zeroObj_isZero : IsZero (Center.zeroObj : Center SVecFD) :=
  Center.isZero_zeroObj

/-- `Z(sVec)` has binary biproducts, being abelian.
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
local instance : HasBinaryBiproducts (Center SVecFD) :=
  haveI : HasBinaryProducts (Center SVecFD) :=
    letI : Abelian (Center SVecFD) := Center.abelian ..
    inferInstance
  HasBinaryBiproducts.of_hasBinaryProducts

/-- The inclusion `T(f) → T(f) ⊞ T(𝟙)` of `Z(sVec)` is a mono of `Z(sVec)`, so a mono of `sVec`
(`Center.mono_f` at `sVec`); the projection is an epi of `sVec` (`Center.epi_f`).
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem inl_mono_fst_epi :
    Mono (biprod.inl : Tf ⟶ Tf ⊞ T1).f ∧ Epi (biprod.fst : Tf ⊞ T1 ⟶ Tf).f :=
  ⟨Center.mono_f _, Center.epi_f _⟩

/-- In `Z(sVec)`, the normal mono structure of `T(f) → T(f) ⊞ T(𝟙)` (`Center.normalMono`): the
mono is killed by the projection onto its cokernel in `Z(sVec)` (the structure's own field).
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem normalMono_inl_w :
    (biprod.inl : Tf ⟶ Tf ⊞ T1) ≫ (Center.normalMono (biprod.inl : Tf ⟶ Tf ⊞ T1)).g = 0 :=
  (Center.normalMono _).w

/-- In `Z(sVec)` the normal mono structure of the identity of `T(f)` has a zero cokernel and the
normal epi structure a zero kernel.
See more: Lan, Kong, Wen, Modular extensions, the Drinfeld center, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem normal_id_isZero :
    IsZero (Center.normalMono (𝟙 Tf)).Z ∧ IsZero (Center.normalEpi (𝟙 Tf)).W :=
  ⟨kernel_cokernel_id_isZero.2, kernel_cokernel_id_isZero.1⟩

end CenterAbelianSanity
