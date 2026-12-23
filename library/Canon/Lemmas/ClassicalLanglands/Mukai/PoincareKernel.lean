import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.IsoInvariance
import Canon.Lemmas.ClassicalLanglands.Mukai.KernelPushforward
import Canon.Lemmas.ClassicalLanglands.Mukai.PoincareAffineOpen
import Canon.Lemmas.ClassicalLanglands.Mukai.PoincareCohomology

/-!
# The Čech complexes of the Poincaré bundle over the affine opens of the dual

For the dual `(B, P)` of an abelian variety `A` of dimension `g`, `B` of dimension `g`, and an
affine open `W` of `B`, the Čech complex of `P` over `W` has cohomology in degree `g` only: none
if `W` does not contain the origin and the functions at the origin otherwise. These are the
hypotheses of `nonempty_derivedPushforward_iso_point` for the kernel `P`.

## Main results

* the statements with suffix `_of_trivialLocus`, for a family in `Pic⁰` trivial exactly along the
  origin
* `AlgebraicGeometry.isZero_homology_cechOver_poincare`
* `AlgebraicGeometry.isZero_homology_cechOver_poincare_of_notMem`
* `AlgebraicGeometry.isZero_and_nonempty_homology_cechOver_poincare`
* `AlgebraicGeometry.topologicalKrullDim_dual_le`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits

noncomputable section

namespace AlgebraicGeometry

open Scheme Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {B : Over (Spec (CommRingCat.of k))}

/-- An affine open as a family over the spectrum of its ring. -/
def affineOpenPoint {W : B.left.Opens} (hW : IsAffineOpen W) :
    Over.mk (Spec.map (affineOpenStructureMap B.hom W)) ⟶ B :=
  Over.homMk hW.fromSpec (fromSpec_comp_eq_specMap B.hom hW)

instance {W : B.left.Opens} (hW : IsAffineOpen W) : Mono (affineOpenPoint hW) :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono hW.fromSpec))

variable {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  (P : RigidifiedLineBundle η[A] B) {κ : Type} [LinearOrder κ] [Fintype κ]
  {U : κ → (A ⊗ B).left.Opens}
  (hUf : ∀ i, ∀ W : B.left.Opens, IsAffineOpen W →
    IsAffineOpen (U i ⊓ (snd A B).left ⁻¹ᵁ W))

omit [GrpObj B] in
include hUf in
/-- The Čech complex of the bundle over an affine open is that of the family it induces. -/
theorem exists_cechModuleComplex_iso_cechOver {W : B.left.Opens} (hW : IsAffineOpen W)
    (hU : ⨆ i, U i = ⊤) :
    ∃ U' : κ → (A ⊗ Over.mk (Spec.map (affineOpenStructureMap B.hom W))).left.Opens,
      ⨆ i, U' i = ⊤ ∧ (∀ i, IsAffineOpen (U' i)) ∧
      ∀ q : ℕ, Nonempty ((cechModuleComplex
        (snd A (Over.mk (Spec.map (affineOpenStructureMap B.hom W)))).left U'
          (P.pullback (affineOpenPoint hW)).bundle.1).homology q ≅
        (cechOver (snd A B).left U P.bundle.1 hW).homology q) := by
  let T := Over.mk (Spec.map (affineOpenStructureMap B.hom W))
  let p := (snd A B).left
  let f : (A ⊗ T).left ⟶ Spec Γ(B.left, W) := (snd A T).left
  let g := (A ◁ affineOpenPoint hW).left
  have hsq : IsPullback g f p hW.fromSpec :=
    ((FourierMukai.isPullback_snd_whiskerLeft A (affineOpenPoint hW)).flip).map (Over.forget _)
  have hsq' : IsPullback (p ⁻¹ᵁ W).ι (overAffine p hW) p hW.fromSpec :=
    (isPullback_morphismRestrict p W).flip.of_iso (Iso.refl _) (Iso.refl _) hW.isoSpec (Iso.refl _)
      (by simp) (by simp [overAffine]) (by simp)
      (by simp)
  let e := hsq'.isoIsPullback _ _ hsq
  have haff (i : κ) : IsAffineOpen (g ⁻¹ᵁ U i) := by
    simpa using isAffineOpen_preimage_inf_of_isPullback hsq.flip (U i) (hUf i) ⊤
      (isAffineOpen_top _)
  refine ⟨fun i ↦ g ⁻¹ᵁ U i, by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top],
    haff, fun q ↦ ?_⟩
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom T.hom))
  have := isSeparated_of_spec f
  have := (P.pullback (affineOpenPoint hW)).bundle.2.isQuasicoherent
  obtain ⟨c⟩ := nonempty_cechModuleComplex_iso_of_iso (f := f) (f' := overAffine p hW)
    (U := fun i ↦ g ⁻¹ᵁ U i) (U' := fun i ↦ (p ⁻¹ᵁ W).ι ⁻¹ᵁ U i) e
    (hsq'.isoIsPullback_hom_snd _ _ hsq) (M := (P.pullback (affineOpenPoint hW)).bundle.1) haff
    (fun i ↦ by rw [← Scheme.Hom.comp_preimage, hsq'.isoIsPullback_hom_fst _ _ hsq])
    ((pullbackComp e.hom g).app P.bundle.1 ≪≫
      (pullbackCongr (hsq'.isoIsPullback_hom_fst _ _ hsq)).app _ ≪≫
        ((restrictFunctorIsoPullback (p ⁻¹ᵁ W).ι).app P.bundle.1).symm)
  exact ⟨(HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso c ≪≫
    (FinsetComplex.complex (cechModuleSystem (overAffine p hW)
      (fun i ↦ (p ⁻¹ᵁ W).ι ⁻¹ᵁ U i) (P.bundle.1.restrict (p ⁻¹ᵁ W).ι))).extendHomologyIso
        ComplexShape.embeddingUpNat rfl⟩

variable [IsAlgClosed k] [IsAbelianVariety B] (hpic : HasPicZeroFibres P.bundle.1)
  (htriv : ∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ B),
    Nonempty ((P.pullback f).bundle.1 ≅ SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) → f = 1)
  (hone : Nonempty ((P.pullback (1 : 𝟙_ _ ⟶ B)).bundle.1 ≅
    SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf))
  {g : ℕ} (hg : topologicalKrullDim A.left = g)
  (hB : topologicalKrullDim B.left = g) (hU : ⨆ i, U i = ⊤)

/-- The evaluation at the origin on an affine open containing it. -/
def originRetraction {W : B.left.Opens} (hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W) :
    Γ(B.left, W) ⟶ CommRingCat.of k :=
  (η[B]).left.appLE W ⊤ hWe ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom

omit [IsAlgClosed k] [IsAbelianVariety B] in
/-- The point of the evaluation at the origin is the origin. -/
lemma originRetraction_comp_fromSpec {W : B.left.Opens} (hW : IsAffineOpen W)
    (hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W) :
    Spec.map (originRetraction hWe) ≫ hW.fromSpec = (η[B]).left := by
  rw [originRetraction, Spec.map_comp, Category.assoc,
    hW.SpecMap_appLE_fromSpec (η[B]).left (isAffineOpen_top (Spec (CommRingCat.of k))) hWe]
  change Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫
    (isAffineOpen_top (Spec (CommRingCat.of k))).fromSpec ≫ _ = _
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id]
  exact Category.id_comp _

omit [IsAlgClosed k] [IsAbelianVariety B] in
/-- The evaluation at the origin is a retraction. -/
lemma originRetraction_comp {W : B.left.Opens} (hW : IsAffineOpen W)
    (hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W) :
    affineOpenStructureMap B.hom W ≫ originRetraction hWe = 𝟙 _ := Spec.map_injective (by
  rw [Spec.map_comp, Spec.map_id, ← fromSpec_comp_eq_specMap B.hom hW, ← Category.assoc,
    originRetraction_comp_fromSpec hW hWe]
  exact Over.w η[B])

include hpic htriv hg hU hUf in
/-- Over an affine open without the origin the bundle has no cohomology. -/
theorem isZero_homology_cechOver_poincare_of_notMem_of_trivialLocus {W : B.left.Opens}
    (hW : IsAffineOpen W) (z : Spec (CommRingCat.of k)) (hz : (η[B]).left z ∉ W) (q : ℕ) :
    IsZero ((cechOver (snd A B).left U P.bundle.1 hW).homology q) := by
  obtain ⟨U', hU', haff, hiso⟩ := exists_cechModuleComplex_iso_cechOver P hUf hW hU
  have h := exactAt_cechModuleComplex_of_forall_ne_one hpic
    htriv (finiteType_affineOpenStructureMap B.hom hW)
    (affineOpenPoint hW) hg hU' haff (fun y hy ↦ hz ?_) (q : ℤ)
  · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 h |>.of_iso
      (hiso q).some.symm
  · have he : y.left ≫ hW.fromSpec = (η[B]).left :=
      (congrArg Over.Hom.left (hy.trans (MonObj.one_eq_one B).symm))
    rw [← he]
    exact hW.range_fromSpec.le ⟨y.left z, rfl⟩

include hpic htriv hone hg hB hU hUf in
/-- Over an affine open with the origin the cohomology is that of the skyscraper at the origin
in degree `g`. -/
theorem isZero_and_nonempty_homology_cechOver_poincare_of_trivialLocus {W : B.left.Opens}
    (hW : IsAffineOpen W) (hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W) :
    (∀ q : ℕ, q ≠ g → IsZero ((cechOver (snd A B).left U P.bundle.1 hW).homology q)) ∧
      Nonempty ((cechOver (snd A B).left U P.bundle.1 hW).homology g ≅
        ModuleCat.of Γ(B.left, W) (Γ(B.left, W) ⧸
          RingHom.ker ((η[B]).left.appLE W ⊤ hWe).hom)) := by
  obtain ⟨U', hU', haff, hiso⟩ := exists_cechModuleComplex_iso_cechOver P hUf hW hU
  have hψ := originRetraction_comp hW hWe
  have hsurj : Function.Surjective (originRetraction hWe).hom := fun a ↦ ⟨_, congr($(hψ) a)⟩
  have hmax := RingHom.ker_isMaximal_of_surjective _ hsurj
  have hker : RingHom.ker (originRetraction hWe).hom =
      RingHom.ker ((η[B]).left.appLE W ⊤ hWe).hom :=
    RingHom.ker_comp_of_injective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  have := IsAbelianVariety.smooth B
  have := IsAbelianVariety.isIntegral B
  have := isRegularLocalRing_localization_atPrime B.hom hW
    (RingHom.ker (originRetraction hWe).hom)
  obtain ⟨hlow, ⟨t⟩⟩ := exactAt_and_homology_cechModuleComplex_poincare hpic
    htriv (finiteType_affineOpenStructureMap B.hom hW)
    (affineOpenPoint hW) hg hU' haff
    ((nonempty_pointBundle_iso_unit_iff 1).2 hone) hψ
    (Over.OverMorphism.ext ((originRetraction_comp_fromSpec hW hWe).trans
      (congrArg Over.Hom.left (MonObj.one_eq_one B))))
    ((ringKrullDim_localization_atPrime_eq B.hom hW _).trans hB)
  refine ⟨fun q hq ↦ (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (hlow q (by exact_mod_cast hq)) |>.of_iso (hiso q).some.symm, ?_⟩
  exact ⟨(hiso g).some.symm ≪≫ t ≪≫
    (Submodule.quotEquivOfEq _ _ hker).toModuleIso⟩

include hpic htriv hone hg hB hU hUf in
/-- The bundle has cohomology in degree `g` only. -/
theorem isZero_homology_cechOver_poincare_of_trivialLocus {W : B.left.Opens}
    (hW : IsAffineOpen W) (q : ℕ) (hq : q ≠ g) :
    IsZero ((cechOver (snd A B).left U P.bundle.1 hW).homology q) := by
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  by_cases hz : (η[B]).left z ∈ W
  · refine (isZero_and_nonempty_homology_cechOver_poincare_of_trivialLocus P hUf hpic htriv hone hg
      hB hU hW ?_).1 q hq
    intro z' _
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [Subsingleton.elim z' z]
    exact hz
  · exact isZero_homology_cechOver_poincare_of_notMem_of_trivialLocus P hUf hpic htriv hg hU hW z
      hz q

omit [LinearOrder κ] [Fintype κ] in
include hpic htriv hone hg in
/-- The dual has dimension at most that of the abelian variety. -/
theorem topologicalKrullDim_dual_le_of_trivialLocus : topologicalKrullDim B.left ≤ g := by
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : B.left.Opens))
    (x := (η[B]).left z) trivial
  have hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W := fun z' _ ↦ by
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [Subsingleton.elim z' z]
    exact hzW
  have hψ := originRetraction_comp hW hWe
  have hsurj : Function.Surjective (originRetraction hWe).hom := fun a ↦ ⟨_, congr($(hψ) a)⟩
  have hmax := RingHom.ker_isMaximal_of_surjective _ hsurj
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  have := IsAbelianVariety.smooth B
  have := IsAbelianVariety.isIntegral B
  have := isRegularLocalRing_localization_atPrime B.hom hW
    (RingHom.ker (originRetraction hWe).hom)
  rw [← ringKrullDim_localization_atPrime_eq B.hom hW (RingHom.ker (originRetraction hWe).hom)]
  exact ringKrullDim_le_of_trivial_point hpic
    htriv (finiteType_affineOpenStructureMap B.hom hW)
    (affineOpenPoint hW) hg
    ((nonempty_pointBundle_iso_unit_iff 1).2 hone) hψ
    (Over.OverMorphism.ext ((originRetraction_comp_fromSpec hW hWe).trans
      (congrArg Over.Hom.left (MonObj.one_eq_one B))))

section Dual

variable (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

include hP hT hg hU hUf in
/-- Over an affine open without the origin the Poincaré bundle has no cohomology. -/
theorem isZero_homology_cechOver_poincare_of_notMem {W : B.left.Opens} (hW : IsAffineOpen W)
    (z : Spec (CommRingCat.of k)) (hz : (η[B]).left z ∉ W) (q : ℕ) :
    IsZero ((cechOver (snd A B).left U P.bundle.1 hW).homology q) :=
  isZero_homology_cechOver_poincare_of_notMem_of_trivialLocus P hUf hP.hasPicZeroFibres
    (fun _ _ ↦ hP.eq_one_of_pullback_iso_unit hT) hg hU hW z hz q

include hP hT hg hB hU hUf in
/-- Over an affine open with the origin the cohomology of the Poincaré bundle is that of the
skyscraper at the origin in degree `g`. -/
theorem isZero_and_nonempty_homology_cechOver_poincare {W : B.left.Opens} (hW : IsAffineOpen W)
    (hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W) :
    (∀ q : ℕ, q ≠ g → IsZero ((cechOver (snd A B).left U P.bundle.1 hW).homology q)) ∧
      Nonempty ((cechOver (snd A B).left U P.bundle.1 hW).homology g ≅
        ModuleCat.of Γ(B.left, W) (Γ(B.left, W) ⧸
          RingHom.ker ((η[B]).left.appLE W ⊤ hWe).hom)) :=
  isZero_and_nonempty_homology_cechOver_poincare_of_trivialLocus P hUf hP.hasPicZeroFibres
    (fun _ _ ↦ hP.eq_one_of_pullback_iso_unit hT) (hP.nonempty_pullback_one_iso_unit hT _)
    hg hB hU hW hWe

include hP hT hg hB hU hUf in
/-- The Poincaré bundle has cohomology in degree `g` only. -/
theorem isZero_homology_cechOver_poincare {W : B.left.Opens} (hW : IsAffineOpen W) (q : ℕ)
    (hq : q ≠ g) : IsZero ((cechOver (snd A B).left U P.bundle.1 hW).homology q) :=
  isZero_homology_cechOver_poincare_of_trivialLocus P hUf hP.hasPicZeroFibres
    (fun _ _ ↦ hP.eq_one_of_pullback_iso_unit hT) (hP.nonempty_pullback_one_iso_unit hT _)
    hg hB hU hW q hq

omit [LinearOrder κ] [Fintype κ] in
include hP hT hg in
/-- The dual has dimension at most that of the abelian variety. -/
theorem topologicalKrullDim_dual_le : topologicalKrullDim B.left ≤ g :=
  topologicalKrullDim_dual_le_of_trivialLocus P hP.hasPicZeroFibres
    (fun _ _ ↦ hP.eq_one_of_pullback_iso_unit hT) (hP.nonempty_pullback_one_iso_unit hT _) hg

end Dual

end AlgebraicGeometry
