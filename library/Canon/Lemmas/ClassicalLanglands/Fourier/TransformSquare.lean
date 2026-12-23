import Canon.Lemmas.ClassicalLanglands.Fourier.CechComparison
import Canon.Lemmas.ClassicalLanglands.Fourier.MukaiTransform
import Canon.Lemmas.ClassicalLanglands.Fourier.TopForm
import Canon.Lemmas.ClassicalLanglands.Fourier.UntwistQuasiIso
import Canon.Lemmas.SatakeTheory.RankOne.ComplexTransformations
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The de Rham transform over the transform with the underlying kernel

Let `ρ : Z ⟶ Y` over `X`, with `ρ ≫ f = q ≫ π`, and `P₀ ⟶ ρ_* P` a map from a kernel on `Y` to a
kernel with connection on `Z`. The transform with kernel `P₀` of the underlying complex of a
complex of quasi-coherent `D_X`-modules maps naturally to the direct image along `π` of its de
Rham transform with kernel `P`: pull back along `ρ`, enter the de Rham complex by the top forms,
and take Čech complexes.

## Main definitions

* `ClassicalLanglands.pushedTensorQc`, `ClassicalLanglands.pushedTensor`:
  `p^* M ⊗ P₀ ⟶ ρ_* (p^* M ⊗ P)`, natural in `M`.
* `ClassicalLanglands.ConnectionAlong.transformSquare`: the natural map of transforms.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (qcPushforward)
open SatakeTheory.RankOne (columnSquare)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X Y Z S : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) (ρ : Z ⟶ Y)
  {q : Z ⟶ S} {P₀ : Y.left.Modules} {P : Z.left.Modules} [P₀.IsQuasicoherent] [P.IsQuasicoherent]
  (ι₀ : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
  {B : Scheme.{u}} {f : Y.left ⟶ B} {π : S.left ⟶ B} (w : ρ.left ≫ f = q.left ≫ π)

/-- `pushComparison` over the pulled back functions, natural in the quasi-coherent module. -/
def pushedTensorQc :
    relativeTensorQuasicoherent p P₀ ⋙ restrictQuasicoherent f ⟶
      relativeTensorQuasicoherent (ρ ≫ p) P ⋙ restrictQuasicoherent q.left ⋙
        pulledBackPushforward w where
  app N := restrictPushforward w (pushComparison p ρ ι₀ N.obj)
  naturality M N φ := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => by
      obtain ⟨W⟩ := W
      exact congr(($(pushComparison_naturality p ρ ι₀ φ.hom)).val.app (op W) x)

/-- `pushComparison` over the pulled back functions, natural in the `D_X`-module. -/
def pushedTensor :
    forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P₀ ⋙ restrictQuasicoherent f ⟶
      ConnectionAlong.restrictedTensor (ρ ≫ p) q P ⋙ pulledBackPushforward w where
  app N := (pushedTensorQc p ρ ι₀ w).app ((forgetQuasicoherent X).obj N)
  naturality _ _ φ := (pushedTensorQc p ρ ι₀ w).naturality ((forgetQuasicoherent X).map φ)

namespace ConnectionAlong

variable (C : ConnectionAlong (ρ ≫ p) q P) {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

/-- The complex of the `p^* Mⁱ ⊗ P₀` maps to the direct image of `DR(p^* M ⊗ P)`. -/
def pushedTopInclusion :
    (forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P₀).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ (restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      C.totalDeRham n ⋙
        (pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ) :=
  columnSquare (pushedTensor p ρ ι₀ w) (C.deRhamTopInclusion F hF)

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact q.left] [QuasiSeparated q.left]
  [QuasiCompact π] [QuasiSeparated π] {ι : Type} [LinearOrder ι] [Fintype ι]
  (V : ι → Y.left.Opens) (V' : ι → Z.left.Opens) [∀ s : Finset ι, QuasiCompact (s.inf V).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf V').ι] (hV : ∀ i, V' i ≤ ρ.left ⁻¹ᵁ V i)

/-- **The square of transforms**: the transform with kernel `P₀` of the underlying complex maps to
the direct image of the de Rham transform with kernel `P`. -/
def transformSquare :
    (forgetQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        mukaiTransform p P₀ f V ⟶
      C.cechTransformQc V' F hF ⋙ (qcPushforward π).mapHomologicalComplex (ComplexShape.up ℤ) :=
  SatakeTheory.RankOne.liftSquare (cechComparison w hV (C.pushedTopInclusion p ρ ι₀ w F hF))

end ConnectionAlong

end ClassicalLanglands

end
