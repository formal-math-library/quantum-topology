import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.TransformExists
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.NaturalityPostcomposition
import Canon.DerivedGeometry.IntegralTransforms
import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.KernelPushforward
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PathReplacementPullback

/-!
# Integral kernels are natural in the source factor and the base

For maps `u : X ⟶ X₂` and `w : Y ⟶ Y₂` commuting with `f` and `f₂`, the transform of a kernel,
restricted along `u^*` and `w^*`, is the transform of the pushed forward kernel followed by
pullback between the two path replacements, which is an equivalence.

## Main results

* `IntegralKernel.isEquivalence_qcMonoidalPullback_pathReplacementMap`
* `IntegralKernel.exists_restricted_pushforward`: the naturality.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack

namespace IntegralKernel

/-- Commuting with postcomposition depends on the family only up to natural equivalence. -/
theorem commutesWithPostcomposition_of_equivalent {A M N N' T T' : SSet.{u}}
    {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : N ⟶ A} {s' : N' ⟶ A} {R : N ⟶ N'}
    (hR : IsLinearFunctor p s s' R) (hRc : SSet.PreservesSmallColimits.{w} hR.underlying)
    [Quasicategory (cocontinuousLinearFunctors.{w} p r s' : SSet.{u})]
    {κ : T ⟶ T'} {Φ Φ' : T ⟶ (cocontinuousLinearFunctors.{w} p r s : SSet.{u})}
    {Ψ : T' ⟶ (cocontinuousLinearFunctors.{w} p r s' : SSet.{u})}
    (h : AreNaturallyEquivalent Φ Φ') (hΦ' : CommutesWithPostcomposition R κ Φ' Ψ) :
    CommutesWithPostcomposition R κ Φ Ψ := by
  obtain ⟨Θ, hΘ, hΘΨ⟩ := hΦ'
  let L := cocontinuousPostcomposition.{w} (r := r) hR hRc
  have hL : L ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom M).map R := rfl
  obtain rfl : Θ = Φ' ≫ L :=
    (cancel_mono (cocontinuousLinearFunctors.{w} p r s').ι).1
      (hΘ.trans ((congrArg (Φ' ≫ ·) hL).symm.trans (Category.assoc _ _ _).symm))
  exact ⟨Φ ≫ L, (Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hL),
    (h.comp_right L).trans hΘΨ⟩

variable {k : Type u} [CommRing k]

section Maps

variable {X X' U U' V V' : Prestack k} {f : X ⟶ V} {g : U ⟶ V} {f' : X' ⟶ V'} {g' : U' ⟶ V'}
  (u : X ⟶ X') (v : U ⟶ U') (w : V ⟶ V') (hu : u ≫ f' = f ≫ w) (hv : v ≫ g' = g ≫ w)

/-- The induced map of fibre products moves the first point by `u`. -/
theorem fibreProductMap_fst :
    fibreProductMap u v w hu hv ≫ fibreProduct.fst f' g' = fibreProduct.fst f g ≫ u := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (Limits.pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (Limits.pullback.fst _ _ ≫ ·)
    (Limits.pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)

/-- The induced map of fibre products moves the second point by `v`. -/
theorem fibreProductMap_snd :
    fibreProductMap u v w hu hv ≫ fibreProduct.snd f' g' = fibreProduct.snd f g ≫ v := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (Limits.pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (Limits.pullback.fst _ _ ≫ ·)
    (Limits.pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)

/-- The induced map of fibre products carries the path along `w`. -/
theorem fibreProductMap_path :
    (fibreProductMap u v w hu hv).hom.left ≫ fibreProduct.path f' g' =
      fibreProduct.path f g ≫ VerticalPath.map w.hom.left (Over.w w.hom) :=
  Limits.pullback.lift_snd _ _ _

/-- **The induced map of fibre products** is the only one that moves the first point by `u`, the
second point by `v` and the path between their images by `w`. -/
theorem eq_fibreProductMap_iff {φ : fibreProduct f g ⟶ fibreProduct f' g'} :
    φ = fibreProductMap u v w hu hv ↔ φ ≫ fibreProduct.fst f' g' = fibreProduct.fst f g ≫ u ∧
      φ ≫ fibreProduct.snd f' g' = fibreProduct.snd f g ≫ v ∧
      φ.hom.left ≫ fibreProduct.path f' g' =
        fibreProduct.path f g ≫ VerticalPath.map w.hom.left (Over.w w.hom) :=
  ⟨fun h => h ▸ ⟨fibreProductMap_fst u v w hu hv, fibreProductMap_snd u v w hu hv,
    fibreProductMap_path u v w hu hv⟩, fun h => fibreProduct.hom_ext
      (h.1.trans (fibreProductMap_fst u v w hu hv).symm)
      (h.2.1.trans (fibreProductMap_snd u v w hu hv).symm)
      (h.2.2.trans (fibreProductMap_path u v w hu hv).symm)⟩

end Maps

variable {X X' Y X₂ Y₂ : Prestack k} {f : X ⟶ Y} {f₂ : X₂ ⟶ Y₂} (g : X' ⟶ Y) (u : X ⟶ X₂)
  (w : Y ⟶ Y₂) (h : u ≫ f₂ = f ≫ w)

/-- The map of path replacements along `w`. -/
noncomputable abbrev replacementMap : pathReplacement g ⟶ pathReplacement (g ≫ w) :=
  fibreProductMap w (𝟙 X') w ((Category.comp_id w).trans (Category.id_comp w).symm)
    (Category.id_comp (g ≫ w))

/-- The map of path replacements lies over `w`. -/
theorem replacementMap_proj :
    replacementMap g w ≫
        pathReplacement.proj (g ≫ w) = pathReplacement.proj g ≫ w :=
  fibreProductMap_fst _ _ _ _ _

/-- The maps to the path replacements commute with the induced maps. -/
theorem fibreProductMap_toPathReplacement :
    fibreProductMap u (𝟙 X') w h (Category.id_comp _) ≫
        fibreProduct.toPathReplacement f₂ (g ≫ w) =
      fibreProduct.toPathReplacement f g ≫ replacementMap g w := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, fibreProduct.toPathReplacement_fst, ← Category.assoc,
      fibreProductMap_fst, fibreProductMap_fst, fibreProduct.toPathReplacement_fst_assoc,
      Category.assoc, h]
  · rw [Category.assoc, Category.assoc, fibreProduct.toPathReplacement_snd, fibreProductMap_snd,
      fibreProductMap_snd, fibreProduct.toPathReplacement_snd_assoc]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      fibreProduct.toPathReplacement_path, fibreProductMap_path]
    rw [← Category.assoc, fibreProduct.toPathReplacement_path]

/-- The map of path replacements fixes constant paths. -/
theorem incl_replacementMap :
    pathReplacement.incl g ≫ replacementMap g w = pathReplacement.incl (g ≫ w) := by
  rw [show pathReplacement.incl g = fibreProduct.lift g (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl,
    show pathReplacement.incl (g ≫ w) = fibreProduct.lift (g ≫ w) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProductMap_fst, fibreProduct.lift_fst_assoc, fibreProduct.lift_fst]
  · rw [Category.assoc, fibreProductMap_snd, fibreProduct.lift_snd_assoc, fibreProduct.lift_snd,
      Category.comp_id]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      fibreProductMap_path]
    rw [← Category.assoc, fibreProduct.lift_path, fibreProduct.lift_path]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.comp_id,
      Category.assoc]
    exact congrArg (g.hom.left ≫ ·) (VerticalPath.refl_map _ _)

/-- Pullback between the two path replacements is an equivalence. -/
theorem isEquivalence_qcMonoidalPullback_pathReplacementMap :
    InfinityCat.IsEquivalence (qcMonoidalPullback (replacementMap g w)) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  refine (isEquivalence_qcMonoidalPullback_incl g).of_comp_right ?_
  rw [← qcMonoidalPullback_comp, incl_replacementMap]
  exact isEquivalence_qcMonoidalPullback_incl (g ≫ w)

/-- The restriction of actions keeps the acting family up to pullback along `w`. -/
theorem qcRestriction_toAlgebra (f : X ⟶ Y) :
    qcRestriction f w ≫ toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) =
      toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (f ≫ w)) ≫
        qcMonoidalPullback w :=
  Limits.pullback.lift_fst _ _ _

/-- The restriction of actions keeps the marked edge. -/
theorem qcRestriction_arrow (f : X ⟶ Y) :
    qcRestriction f w ≫ arrow (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) =
      arrow (associativeMonoidal (qcProj X)) (qcMonoidalPullback (f ≫ w)) := by
  rw [arrow, qcRestriction, Limits.pullback.lift_snd_assoc, Category.comp_id]
  rfl

/-- Pullback along a map of perfect stacks has a right adjoint on monoidal infinity-categories,
which preserves small colimits. -/
theorem exists_rightAdjoint_kernelPullback {U V : Prestack k} (e : U ⟶ V) (hU : IsPerfectQC U)
    (hV : IsPerfectQC V)
    [hV₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj V)) : SSet.{u + 1})]
    [hU₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1})] :
    ∃ G : (⟨_, hU₀⟩ : QCat.{u + 1}) ⟶ ⟨_, hV₀⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (kernelPullback e) :
        (⟨_, hV₀⟩ : QCat.{u + 1}) ⟶ ⟨_, hU₀⟩) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  obtain ⟨Gc, adjc, hGc, -⟩ := exists_qcPushforward hq hmod e hU hV
  exact (exists_rightAdjoint_fibreMap_corolla
    (C := qcMonoidal hq V) (D := qcMonoidal hq U) (isSymmetricMonoidalFunctor_qcPullback hq e)
    (qcMonoidalPullback_proj _) (Limits.pullback.lift_fst _ _ _)
    (isPresentablySymmetricMonoidal_qc hq hmod hV.compact.1).1.2 adjc hGc).1

/-- **Integral kernels are natural in the source factor and the base.** -/
theorem exists_restricted_pushforward (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hX' : IsPerfectQC X') (hX₂ : IsPerfectQC X₂) (hY₂ : IsPerfectQC Y₂) {Φ}
    (hΦ : IsKernelTransform f g Φ) {Φ₂} (hΦ₂ : IsKernelTransform f₂ (g ≫ w) Φ₂) :
    ∃ G S R, ∃ Ψ : _ ⟶ (linearQC f₂ (pathReplacement.proj g ≫ w) : SSet.{u + 1}),
      IsPushforward (fibreProductMap u (𝟙 X') w h (Category.id_comp _)) G ∧
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback u) S ∧
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (replacementMap g w)) R ∧
      IsRestrictedFamily (S ≫ qcRestriction f w) (qcRestriction (pathReplacement.proj g) w) Φ Ψ ∧
      CommutesWithPostcomposition R (𝟙 _) (G ≫ Φ₂) Ψ := by
  let d := fibreProductMap (f' := f₂) u (𝟙 X') w h (Category.id_comp (g ≫ w))
  let p := replacementMap g w
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hP := isPerfectQC_pathReplacement_of_perfect hX' hY g
  have hP₂ := isPerfectQC_pathReplacement_of_perfect hX' hY₂ (g ≫ w)
  have hW := isPerfectQC_fibreProduct hX hY hX' f g
  have hW₂ := isPerfectQC_fibreProduct hX₂ hY₂ hX' f₂ (g ≫ w)
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  let hc := fun {U V : Prestack k} (e : U ⟶ V) =>
    preservesSmallColimits_qcMonoidalPullback_of_commRing e
  let hp := fun {U : Prestack k} (hU : IsPerfectQC U) =>
    isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1
  have := quasicategory_nDelta_one.{u + 1}
  have := (hδ (fibreProduct f g)).isCoCartesianFibration.1
  have := (hδ (fibreProduct f₂ (g ≫ w))).isCoCartesianFibration.1
  have := (hδ (pathReplacement g)).isCoCartesianFibration.1
  have := (hδ (pathReplacement (g ≫ w))).isCoCartesianFibration.1
  have : ∀ U : Prestack k,
      Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1}) := fun U =>
    have := (hδ U).isCoCartesianFibration.1
    quasicategory_fibre _ _
  obtain ⟨G₁, ⟨adj₁⟩, hG₁⟩ :=
    exists_rightAdjoint_kernelPullback (fibreProduct.toPathReplacement f₂ (g ≫ w)) hW₂ hP₂
  obtain ⟨G, ⟨adj⟩, hG⟩ := exists_rightAdjoint_kernelPullback d hW hW₂
  -- the transform of the pushed forward kernel
  have h₁₂ := (hm (fibreProduct.toPathReplacement f₂ (g ≫ w))).comp_proj (hm d)
  obtain ⟨Ψ₂, hΨ₂, hG₂⟩ := exists_isIntegralTransform_pushforward
    (A := qcMonoidal hq Y₂) (C := qcMonoidal hq (pathReplacement (g ≫ w)))
    (D := qcMonoidal hq (fibreProduct f₂ (g ≫ w))) (E := qcMonoidal hq (fibreProduct f g))
    hY₂.compact.1 (fun x hx => (hY₂.compact.2 x).1 hx) hW₂.compact.1
    (fun x hx => (hW₂.compact.2 x).1 hx)
    (hp hP₂) (hp hW₂) (hp hW) (hδ X₂) (hm f₂) (hm _) (hm _) (hm _) (hm d) (hc _) (hc _) (hc d)
    adj₁ hG₁ adj hG hΦ₂ h₁₂
  -- restriction of the transform along `u` and `w`
  obtain ⟨S, hS⟩ : ∃ S, IsInducedModuleMap (associativeMonoidal (qcProj X₂))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f₂) (qcMonoidalPullback (f ≫ w))
      (qcMonoidalPullback u) S := by
    obtain ⟨S, hS, hSa⟩ := (hm u).exists_moduleMap (qcMonoidalPullback f₂)
    rw [← h, qcMonoidalPullback_comp]
    exact ⟨S, hS, hSa⟩
  have hgv : qcMonoidalPullback (pathReplacement.proj (g ≫ w)) ≫ qcMonoidalPullback p =
      qcMonoidalPullback (pathReplacement.proj g ≫ w) := by
    rw [← qcMonoidalPullback_comp, replacementMap_proj]
  obtain ⟨R, hR⟩ : ∃ R, IsInducedModuleMap (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (qcMonoidalPullback (pathReplacement.proj (g ≫ w)))
      (qcMonoidalPullback (pathReplacement.proj g ≫ w)) (qcMonoidalPullback p) R := by
    obtain ⟨R, hR, hRa⟩ := (hm p).exists_moduleMap
      (qcMonoidalPullback (pathReplacement.proj (g ≫ w)))
    rw [← hgv]
    exact ⟨R, hR, hRa⟩
  have hS₁ : (S ≫ qcRestriction f w) ≫
        toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) =
      toAlgebra (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂) ≫
        qcMonoidalPullback w := by
    rw [Category.assoc, qcRestriction_toAlgebra, reassoc_of% hS.1]
  have hS₂ : (S ≫ qcRestriction f w) ≫
        arrow (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) =
      arrow (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂) ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (qcMonoidalPullback u) := by
    rw [Category.assoc, qcRestriction_arrow, hS.2]
  have hgw := (qcMonoidalPullback_comp (pathReplacement.proj g) w).symm
  obtain ⟨Res, hRes⟩ := exists_restriction (hδ Y) (hδ Y₂) (hδ X) (hδ X₂) (hδ (pathReplacement g))
    (hm f) (hm f₂) (hm (pathReplacement.proj g)) (hm w) (hm u)
    (hm (pathReplacement.proj g ≫ w)) hS₁ hS₂ (qcRestriction_toAlgebra w _)
    (qcRestriction_arrow w _) hgw (hc u)
  have hΨ : (Φ ≫ Res) ≫ Subcomplex.ι _ ≫
      (ihom _).map (qcRestriction (pathReplacement.proj g) w) =
      Φ ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre (S ≫ qcRestriction f w)).app _ :=
    (Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hRes)
  have hΨt : IsIntegralTransform (associativeMonoidal (qcProj Y₂))
      (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂)
      (qcMonoidalPullback (pathReplacement.proj g ≫ w))
      (qcMonoidalPullback (fibreProduct.fst f₂ (g ≫ w)) ≫ qcMonoidalPullback d)
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g)) (qcMonoidalPullback_proj _)
      (Φ ≫ Res) :=
    isIntegralTransform_of_restricted hS₂ (qcRestriction_arrow w _) (hm f₂) (hm _)
      ⟨(hm _).comp_proj (hm d), fun e he => (hm d).2 _ ((hm _).2 e he)⟩
      (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, h]) hgw
      (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProductMap_fst])
      hΦ hΨ
  -- values across the equivalence of path replacements
  have hsq : qcMonoidalPullback (fibreProduct.toPathReplacement f₂ (g ≫ w)) ≫
        qcMonoidalPullback d =
      qcMonoidalPullback p ≫ qcMonoidalPullback (fibreProduct.toPathReplacement f g) := by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProductMap_toPathReplacement]
  have hve := ((isEquivalence_qcMonoidalPullback_pathReplacementMap g w).isEquivalenceOver
    (hδ _).isCoCartesianFibration (hδ _).isCoCartesianFibration
    (hm p).1).isEquivalence_fibreMap (NDelta.corolla 1)
  obtain ⟨G', ⟨adj'⟩, -⟩ :=
    exists_rightAdjoint_kernelPullback (fibreProduct.toPathReplacement f g) hW hP
  have key : ∀ {x} {hx : x ≫ associativeMonoidal (qcProj (fibreProduct f g)) =
      associativeMonoidal (qcProj (pathReplacement (g ≫ w)))} {c e},
      x = qcMonoidalPullback p ≫ qcMonoidalPullback (fibreProduct.toPathReplacement f g) →
      IsRightAdjointValue x hx c e →
      IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
        (qcMonoidalPullback_proj _) ((qcMonoidalPullback p).app _ c) e := by
    rintro x hx c e rfl hv
    exact isRightAdjointValue_of_comp hve ⟨inferInstance, inferInstance, G'.hom, ⟨adj'⟩⟩ hv
  have hcomm : CommutesWithPostcomposition R (𝟙 _) Ψ₂ (Φ ≫ Res) :=
    IsIntegralTransform.commutesWithPostcomposition (hδ Y₂) (hδ X₂) (hδ _) (hδ _) (hδ _) (hδ _)
      (hm p) (IsMonoidalFunctor.id _) hgv (Category.comp_id _)
      ((Category.comp_id _).trans hsq) (hc p) (fun _ _ hv => key hsq hv) hR
      ((Category.id_comp _).trans (Category.comp_id _).symm) hΨ₂ hΨt
  refine ⟨G.hom, S, R, Φ ≫ Res, ⟨inferInstance, inferInstance, ⟨adj⟩⟩, hS, hR, hΨ, ?_⟩
  have hRl : IsLinearFunctor (associativeMonoidal (qcProj Y₂))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
        (qcMonoidalPullback (pathReplacement.proj (g ≫ w))))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
        (qcMonoidalPullback (pathReplacement.proj g ≫ w))) R := by
    have key : ∀ {g'}, qcMonoidalPullback (pathReplacement.proj (g ≫ w)) ≫ qcMonoidalPullback p =
        g' → ∀ R', IsInducedModuleMap (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj (g ≫ w))) g' (qcMonoidalPullback p) R' →
        IsLinearFunctor (associativeMonoidal (qcProj Y₂))
          (toAlgebra (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
            (qcMonoidalPullback (pathReplacement.proj (g ≫ w))))
          (toAlgebra (associativeMonoidal (qcProj (pathReplacement g))) g') R' := by
      rintro _ rfl R' hR'
      exact ⟨hR'.1, fun _ he => IsMonoidalFunctor.isCoCartesianEdge_moduleMap hR'.1 hR'.2 (hm p)
        (hm _) (hδ Y₂).isCoCartesianFibration (hδ _).isCoCartesianFibration
        (hδ _).isCoCartesianFibration he⟩
    exact key hgv R hR
  have := (isIsofibration_toAlgebra
    (f := qcMonoidalPullback (pathReplacement.proj g ≫ w)) (hδ Y₂).isCoCartesianFibration
    (hδ (pathReplacement g)).isCoCartesianFibration).2.2.1
  have : Quasicategory (cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj Y₂))
      (toAlgebra (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
        (qcMonoidalPullback (pathReplacement.proj g ≫ w))) : SSet.{u + 1}) :=
    quasicategory_linearFunctorsOn fun F =>
      ∃ hF : IsLinearFunctor (associativeMonoidal (qcProj Y₂)) _ _ F,
        SSet.PreservesSmallColimits.{u} hF.underlying
  exact commutesWithPostcomposition_of_equivalent hRl
    (hR.preservesSmallColimits_underlying (hδ Y₂) (hδ _) (hδ _) (hm _) (hm p) hgv hRl (hc p))
    hG₂ hcomm

end IntegralKernel
