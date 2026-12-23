import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.FrameValue
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Resolution
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.TwistScalar

/-!
# The six resolutions of a twist on the two charts

Six resolutions over an affine open of the modules entering the formula for `D(E ⊗ L)` are
resolutions of the complexes of the trivial twist and of the twist by `L` on the two charts, and
change base with them.

## Main definitions

* `AlgebraicGeometry.DetCohomology.boxResolutions`.

## Main statements

* `AlgebraicGeometry.DetCohomology.boxResolutions_baseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsSeparated f] (C : TwoChartCover f) {S S' : Over (Spec (.of k))} {r : ℕ}
  {E L : (Total f S).Modules} (hE : E.IsLocallyFreeOfRank r) (hL : L.IsInvertible)
  {V : S.left.affineOpens}

/-- Six resolutions, as resolutions of the complexes on the two charts. -/
def boxResolutions (a : TwistResolutions E L r V) :
    Weil.MapResolutions (boxTwisted C V.2 hE hL).trivial (boxTwisted C V.2 hE hL) where
  aE := chartRes C hE.isVectorBundle
    (congrArg (Submodule.restrictScalars _) (spanX₀_boxTrivial C V.2 hE hL).symm)
    (congrArg (Submodule.restrictScalars _) (spanX₁_boxTrivial C V.2 hE hL).symm) a.bundle
  bE := chartRes C (hE.isVectorBundle.tensorObj hL.isVectorBundle)
    (congrArg (Submodule.restrictScalars _) (spanX₀_boxTwisted C V.2 hE hL).symm)
    (congrArg (Submodule.restrictScalars _) (spanX₁_boxTwisted C V.2 hE hL).symm) a.twist
  aL := chartRes C (isVectorBundle_structureModule _)
    (congrArg (Submodule.restrictScalars _) (span_one_chartSections _).symm)
    (congrArg (Submodule.restrictScalars _) (span_one_chartSections _).symm) a.unit
  bL := chartRes C hL.isVectorBundle rfl rfl a.line
  aK := chartRes C (hE.isVectorBundle.det r)
    (congrArg (Submodule.restrictScalars _) (spanZ₀_boxTrivial C V.2 hE hL).symm)
    (congrArg (Submodule.restrictScalars _) (spanZ₁_boxTrivial C V.2 hE hL).symm) a.det
  bK := chartRes C ((hE.isVectorBundle.det r).tensorObj hL.isVectorBundle)
    (congrArg (Submodule.restrictScalars _) (spanZ₀_boxTwisted C V.2 hE hL).symm)
    (congrArg (Submodule.restrictScalars _) (spanZ₁_boxTwisted C V.2 hE hL).symm) a.detTwist

variable {φ : S' ⟶ S} {V' : S'.left.affineOpens} {h : V'.1 ≤ φ.left ⁻¹ᵁ V.1}
  {E' L' : (Total f S').Modules} (hE' : E'.IsLocallyFreeOfRank r) (hL' : L'.IsInvertible)
  {jE : BoxMap φ h E E'}
  {jK : BoxMap φ h (Scheme.Modules.det E r) (Scheme.Modules.det E' r)}
  (hwedge : ∀ (U : X.Opens) (v : Fin r → Γ(E, box f S U V.1)),
    jK.toHom U (wedge (exteriorPower.ιMulti _ r v)) =
      wedge (exteriorPower.ιMulti _ r fun i => jE.toHom U (v i)))
  {jL : BoxMap φ h L L'} {jX : BoxMap φ h (tensorObj E L) (tensorObj E' L')}
  {jZ : BoxMap φ h (tensorObj (Scheme.Modules.det E r) L)
    (tensorObj (Scheme.Modules.det E' r) L')}
  (hX : ∀ (U : X.Opens) v y, jX.toHom U (tmul v y) = tmul (jE.toHom U v) (jL.toHom U y))
  (hZ : ∀ (U : X.Opens) z y, jZ.toHom U (tmul z y) = tmul (jK.toHom U z) (jL.toHom U y))
  {jO : BoxMap φ h (structureModule (Total f S)) (structureModule (Total f S'))}
  (hO : ∀ x, jO.toHom (C.U₀ ⊓ C.U₁) x = boxFun φ h (C.U₀ ⊓ C.U₁) x)

include hO in
/-- Images of six resolutions under maps of sections on boxes are changes of base of the six
resolutions on the charts. -/
theorem boxResolutions_baseChange {a : TwistResolutions E L r V}
    {b : TwistResolutions E' L' r V'} (hbX : b.twist.toFrame = jX.frame a.twist.toFrame)
    (hbO : b.unit.toFrame = jO.frame a.unit.toFrame)
    (hbE : b.bundle.toFrame = jE.frame a.bundle.toFrame)
    (hbL : b.line.toFrame = jL.frame a.line.toFrame)
    (hbZ : b.detTwist.toFrame = jZ.frame a.detTwist.toFrame)
    (hbK : b.det.toFrame = jK.frame a.det.toFrame) :
    letI := baseAlgebra φ h
    letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
    haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
    boxResolutions C hE' hL' b = (boxResolutions C hE hL a).baseChange Weil.Twisted.Hom.trivial
      (boxTwistedHom V.2 V'.2 C hE hL hE' hL' jE jK hwedge jL jX jZ hX hZ) := by
  let := baseAlgebra φ h
  let := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
  have := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
  unfold boxResolutions Weil.Resolutions.baseChange
  congr 1
  · exact Subtype.ext (jE.chartRes_eq C hE.isVectorBundle _ _ hE'.isVectorBundle _ _ hbE _
      (fun _ => rfl) _ _)
  · exact Subtype.ext (jX.chartRes_eq C (hE.isVectorBundle.tensorObj hL.isVectorBundle) _ _
      (hE'.isVectorBundle.tensorObj hL'.isVectorBundle) _ _ hbX _ (fun _ => rfl) _ _)
  · exact Subtype.ext (jO.chartRes_eq C (isVectorBundle_structureModule _) _ _
      (isVectorBundle_structureModule _) _ _ hbO _ (fun x => (hO x).symm) _ _)
  · exact Subtype.ext (jL.chartRes_eq C hL.isVectorBundle _ _ hL'.isVectorBundle _ _ hbL _
      (fun _ => rfl) _ _)
  · exact Subtype.ext (jK.chartRes_eq C (hE.isVectorBundle.det r) _ _
      (hE'.isVectorBundle.det r) _ _ hbK _ (fun _ => rfl) _ _)
  · exact Subtype.ext (jZ.chartRes_eq C ((hE.isVectorBundle.det r).tensorObj hL.isVectorBundle) _ _
      ((hE'.isVectorBundle.det r).tensorObj hL'.isVectorBundle) _ _ hbZ _ (fun _ => rfl) _ _)

end AlgebraicGeometry.DetCohomology
