/-
The smooth forms and the singular cochains of the open parts of log pairs.
-/
import Canon.Lemmas.DeligneWeight.Comparison.ConstantsProduct
import Canon.Lemmas.DeligneWeight.Forms.Constants
import Canon.Lemmas.DeligneWeight.Forms.FineFunctor
import Canon.Lemmas.DeligneWeight.Total.Cone
import Canon.Lemmas.DeligneWeight.Total.OpenPart
import Canon.Lemmas.DeligneWeight.Total.SingularImage

/-!
# The de Rham theorem for log pairs

The smooth forms off the divisor of a log pair and the singular cochains with complex coefficients
of the open part, both with their canonical truncations, have the same weight spectral sequences.
The isomorphism is natural: it comes from maps of functors on log pairs, through the derived direct
images of the constants, of the forms and of the singular cochains.

## Main definitions

* `FurtherNotions.DeligneWeight.constantsToForms P`: the constants as forms on the open part.
* `FurtherNotions.DeligneWeight.formsToSingular`: the isomorphism of the weight spectral sequences.
-/

open FurtherNotions.WeightFiltration TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DeligneWeight

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {U : Opens M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {V : Opens N} {g : M → N}

/-- The pull-back of a constant function is constant. -/
theorem openForms.pullback_const (hg : ContMDiff I I' ∞ g) (h : ∀ x, g x ∈ V ↔ x ∈ U) (c : ℂ) :
    pullback hg h (const I' V c) = const I U c := by
  refine Subtype.ext <| funext fun k => funext fun x => ?_
  cases k with
  | zero =>
    by_cases hx : x ∈ U
    · rw [const_apply hx]
      change ((const I' V c).1 0 (g x)).compContinuousLinearMap _ = _
      rw [const_apply ((h x).2 hx)]
      rfl
    · exact ((pullback hg h _).2 0 x).2 hx |>.trans (((const I U c).2 0 x).2 hx).symm
  | succ k => exact congrFun (pullback_apply_eq_zero hg h rfl) x

end

open LocalComplex

/-- The derived direct images of a complex that is bounded below are bounded below. -/
theorem LocalComplex.IsBoundedBelow.directImage {U X : Type*} [TopologicalSpace U]
    {F : LocalComplex U} (h : F.IsBoundedBelow) (j : U → X) :
    (F.directImage j).IsBoundedBelow := fun m => by
  obtain ⟨k, hk⟩ := h m
  exact ⟨k, fun V n hn w ⟨N, hN, hw⟩ => ⟨N, hN, fun b x => hk _ _ (by omega) _ (hw b x)⟩⟩

attribute [local instance] Module.Grassmannian.classicalTopology

variable (P : LogPair)

/-- The **constants as forms** on the open part of a log pair. -/
def constantsToForms :
    (constants P.openPart ℂ).Hom ((formsFunctor.product.obj P).restrict P.openPart) :=
  Hom.diagonal fun c => openForms.constHom (𝓡 (2 * componentDim P.variety c))
    (isNormalCrossings_component P.isNormalCrossing c).compl

/-- The forms on the open part of a log pair are a resolution of the constants. -/
theorem isLocalQuasiIso_constantsToForms : (constantsToForms P).IsLocalQuasiIso 0 :=
  Hom.isLocalQuasiIso_diagonal (isOpenEmbedding_sigma_toPoint P.variety)
    (fun x => ⟨_, ⟨x, rfl⟩, rfl⟩) fun c =>
      isLocalQuasiIso_constHom (isNormalCrossings_component P.isNormalCrossing c)

/-- The constants as forms, in the derived direct images from the open parts. -/
def constantsImageToForms : (constantsImage ℂ).pairFunctor.Hom formsFunctor.product.openImage where
  app P := ((constantsToForms P).directImage Subtype.val).truncate
  app_map g w := by
    funext b x
    funext c
    exact (openForms.pullback_const (g.isPairMap c).contMDiff
      (fun x => not_congr ((g.isPairMap c).mem_divisor_iff x)) _).symm

/-- The singular cochains as constant Čech cochains, in the derived direct images. -/
def singularToSingularImage :
    (singularFunctor ℂ).pairFunctor.Hom (singularImage ℂ).pairFunctor where
  app P := singularToImage ℂ P.inclusion
  app_map g a := by
    funext b x
    cases b with
    | zero => rfl
    | succ b => exact (map_zero (singularPullBack ℂ g.inclusion.left.hom).f).symm

theorem isBoundedBelow_formsFunctor : (formsFunctor.product.obj P).IsBoundedBelow :=
  isBoundedBelow_product _ fun _ => openForms.isBoundedBelow_localComplex

theorem isBoundedBelow_openImage : (formsFunctor.product.openImage.obj P).IsBoundedBelow :=
  (IsBoundedBelow.directImage (F := (formsFunctor.product.obj P).restrict P.openPart)
    (fun m => (isBoundedBelow_formsFunctor P m).imp fun _ h _ => h _) Subtype.val).truncate

theorem isBoundedBelow_constantsImage : ((constantsImage ℂ).pairFunctor.obj P).IsBoundedBelow :=
  (IsBoundedBelow.directImage (F := constants P.openPart ℂ)
    (fun _ => ⟨0, fun _ _ hn _ ha => mem_constants_of_neg hn ha _⟩) Subtype.val).truncate

theorem isBoundedBelow_singularImage : ((singularImage ℂ).pairFunctor.obj P).IsBoundedBelow :=
  (IsBoundedBelow.directImage (F := locallySingular P.openPart ℂ)
    (fun _ => ⟨0, fun _ _ hn _ ha => mem_locallySingular_of_neg hn ha _⟩) Subtype.val).truncate

/-- The forms off the divisor are their derived direct images from the open part. -/
theorem isQuasiIso_toOpenImage : (formsFunctor.toOpenImage.app P).cechHom.IsQuasiIso :=
  Hom.isQuasiIso_cechHom (isLocalQuasiIso_toOpenImage_formsFunctor P)
    (isBoundedBelow_product _ fun _ => openForms.isBoundedBelow_localComplex.truncate)
    (isBoundedBelow_openImage P)

/-- The derived direct images of the forms are those of the constants. -/
theorem isQuasiIso_constantsImageToForms : (constantsImageToForms.app P).cechHom.IsQuasiIso := by
  have : MetrizableSpace P.openPart := inferInstanceAs (MetrizableSpace P.inclusion.left)
  obtain ⟨k, hk⟩ := isBoundedBelow_formsFunctor P 0
  refine Hom.isQuasiIso_cechHom
    (Hom.IsLocalQuasiIso.truncate (φ := (constantsToForms P).directImage Subtype.val)
      ((isLocalQuasiIso_constantsToForms P).directImage (k := min k 0) ?_ ?_
        continuous_subtype_val))
    (isBoundedBelow_constantsImage P) (isBoundedBelow_openImage P)
  · exact fun _ _ hn _ ha => mem_constants_of_neg (by omega) ha _
  · exact fun _ _ hn _ ha => hk _ _ (by omega) _ ha

/-- The derived direct images of the singular cochains are those of the constants. -/
theorem isQuasiIso_constantsToImage :
    ((constantsToImage ℂ).pairFunctor.app P).cechHom.IsQuasiIso :=
  Hom.isQuasiIso_cechHom (isLocalQuasiIso_constantsToImage P.locallyContractibleSpace_openPart)
    (isBoundedBelow_constantsImage P) (isBoundedBelow_singularImage P)

/-- The direct images of the singular cochains are their derived direct images. -/
theorem isQuasiIso_singularToSingularImage :
    (singularToSingularImage.app P).cechHom.IsQuasiIso :=
  Hom.isQuasiIso_cechHom (isLocalQuasiIso_singularToImage (j := P.inclusion))
    (IsBoundedBelow.truncate fun _ => ⟨0, fun _ _ hn a ha => by
      rw [show a = 0 from funext fun q => (mem_singular.1 ha).1 q (by omega)]
      exact zero_mem _⟩)
    (isBoundedBelow_singularImage P)

/-- **The de Rham theorem for log pairs**: the smooth forms off the divisor and the singular
cochains of the open part have the same weight spectral sequences, naturally. -/
def formsToSingular :
    PairFunctor.SpectralEquiv formsFunctor.truncate.product (singularFunctor ℂ).pairFunctor :=
  ((PairFunctor.SpectralEquiv.ofHom _ isQuasiIso_toOpenImage).trans
    (PairFunctor.SpectralEquiv.ofHom _ isQuasiIso_constantsImageToForms).symm).trans
  ((PairFunctor.SpectralEquiv.ofHom _ isQuasiIso_constantsToImage).trans
    (PairFunctor.SpectralEquiv.ofHom _ isQuasiIso_singularToSingularImage).symm)

end FurtherNotions.DeligneWeight
