import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.BaseChange
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Pullback

/-!
# Multiplicativity for short exact sequences of vector bundles

For a short exact sequence of vector bundles on `X × S`, `X` separated and covered by two affine
opens, the Čech complexes over affine opens of the base are short exact, also after every change
of base, so the determinants of cohomology multiply when resolutions exist near every point.

## Main statements

* `AlgebraicGeometry.DetCohomology.isShortExact_cechMap_of_isVectorBundle`.
* `AlgebraicGeometry.DetCohomology.isShortExact_cechMap_pullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsSeparated f]
  {S S' : Over (Spec (.of k))} {T : ShortComplex (Total f S).Modules} (hT : T.ShortExact)
  (h₁ : T.X₁.IsVectorBundle) (h₂ : T.X₂.IsVectorBundle) (h₃ : T.X₃.IsVectorBundle)
  {U₀ U₁ : X.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)

include hT h₁ h₂ h₃ hcov

/-- The Čech complexes of a short exact sequence of vector bundles are short exact. -/
theorem isShortExact_cechMap_of_isVectorBundle (V : S.left.affineOpens) :
    IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g) :=
  have := h₁.isQuasicoherent
  have := h₂.isQuasicoherent
  have := h₃.isQuasicoherent
  isShortExact_cechMap hT V.2 hcov

/-- After a change of base the Čech complexes of a short exact sequence of vector bundles are
still short exact. -/
theorem isShortExact_cechMap_pullback (φ : S' ⟶ S)
    [(Scheme.Modules.pullback (totalMap f φ)).PreservesZeroMorphisms] (V : S'.left.affineOpens) :
    IsShortExact (cechMap V.1 (T.map (Scheme.Modules.pullback (totalMap f φ))).f)
      (cechMap V.1 (T.map (Scheme.Modules.pullback (totalMap f φ))).g) :=
  have := h₁.isQuasicoherent
  have := h₂.isQuasicoherent
  have := h₃.isQuasicoherent
  have : (T.map (Scheme.Modules.pullback (totalMap f φ))).X₁.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback_obj (totalMap f φ) T.X₁
  have : (T.map (Scheme.Modules.pullback (totalMap f φ))).X₂.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback_obj (totalMap f φ) T.X₂
  have : (T.map (Scheme.Modules.pullback (totalMap f φ))).X₃.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback_obj (totalMap f φ) T.X₃
  isShortExact_cechMap
    (Scheme.Modules.shortExact_map_pullback _ hT fun U => h₃.projective U.2) V.2 hcov

end AlgebraicGeometry.DetCohomology
