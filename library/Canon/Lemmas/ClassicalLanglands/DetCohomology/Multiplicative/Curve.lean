import Canon.ClassicalLanglands.WeilPairing.Natural
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Perfect
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.BaseChange
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.VectorBundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.BaseChangeMap
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.AnyField

/-!
# The determinant of cohomology of vector bundles on a curve

For a smooth projective connected curve `X` over a field and vector bundles on `X × S`, the
determinant of cohomology is a line bundle on `S`, has a unique base change isomorphism along each
map `S' → S`, and has natural multiplicativity isomorphisms.

## Main statements

* `AlgebraicGeometry.DetCohomology.isInvertible_detCohomology_curve`.
* `AlgebraicGeometry.DetCohomology.existsUnique_isDetBaseChange_curve`.
* `AlgebraicGeometry.DetCohomology.exists_isNaturalMultiplicativity`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace ClassicalLanglands ClassicalLanglands.Picard

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

variable {f} {S S' : Over (Spec (.of k))} {E : (Total f S).Modules}

/-- Near every point of the base the direct image of a vector bundle on the curve has a
resolution. -/
theorem exists_resolution_curve (hE : E.IsVectorBundle) (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) := by
  have := CurveBridge.isIntegral f
  obtain ⟨C⟩ := nonempty_twoChartCover f
  exact exists_resolution_nhds C hE x

/-- Pullbacks of resolutions of vector bundles on the curve are resolutions. -/
theorem isQuasiIso_pullback_curve (hE : E.IsVectorBundle) (φ : S' ⟶ S) (V : S.left.affineOpens)
    (a : Resolution E V) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    (a.toFrame.pullback φ h).IsQuasiIso := by
  obtain ⟨C⟩ := nonempty_twoChartCover f
  exact isQuasiIso_pullback_resolution C hE φ V a V' h

/-- The determinant of cohomology of a vector bundle on the curve is a line bundle. -/
theorem isInvertible_detCohomology_curve (hE : E.IsVectorBundle) :
    (detCohomology f S E).IsInvertible :=
  isInvertible_detCohomology (exists_resolution_curve hE)

/-- Along each map of bases there is exactly one base change isomorphism of determinants of
cohomology. -/
theorem existsUnique_isDetBaseChange_curve (hE : E.IsVectorBundle) (φ : S' ⟶ S) :
    ∃! β : (pullback φ.left).obj (detCohomology f S E) ≅
      detCohomology f S' ((pullback (totalMap f φ)).obj E), IsDetBaseChange φ E β.hom := by
  obtain ⟨β, hβ, huniq⟩ := existsUnique_isDetBaseChange (exists_resolution_curve hE) φ
    (isQuasiIso_pullback_curve hE φ)
  have := isIso_of_isDetBaseChange (exists_resolution_curve hE) φ
    (isQuasiIso_pullback_curve hE φ) hβ
  exact ⟨asIso β, hβ, fun γ hγ => Iso.ext (huniq _ hγ)⟩

variable {T : ShortComplex (Total f S).Modules}

/-- The Čech complexes of a short exact sequence of vector bundles on the curve are short
exact. -/
theorem isShortExact_cechMap_curve (hT : T.ShortExact) (h₁ : T.X₁.IsVectorBundle)
    (h₂ : T.X₂.IsVectorBundle) (h₃ : T.X₃.IsVectorBundle) (V : S.left.affineOpens) :
    IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g) := by
  obtain ⟨C⟩ := nonempty_twoChartCover f
  exact isShortExact_cechMap_of_isVectorBundle hT h₁ h₂ h₃ (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩)
    (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩) C.sup_eq_top V

/-- The isomorphism `D(E) ≅ D(E') ⊗ D(E'')` of a short exact sequence of vector bundles on the
curve. -/
def multiplicativityIso (hT : T.ShortExact) (h₁ : T.X₁.IsVectorBundle)
    (h₂ : T.X₂.IsVectorBundle) (h₃ : T.X₃.IsVectorBundle) :
    detCohomology f S T.X₂ ≅
      tensorObj (detCohomology f S T.X₁) (detCohomology f S T.X₃) :=
  have := isIso_productHom (isShortExact_cechMap_curve hT h₁ h₂ h₃) (exists_resolution_curve h₁)
    (exists_resolution_curve h₃)
  (asIso (productHom (isShortExact_cechMap_curve hT h₁ h₂ h₃) (exists_resolution_curve h₁)
    (exists_resolution_curve h₃))).symm

variable (f)

/-- The determinant of cohomology is naturally multiplicative. -/
theorem exists_isNaturalMultiplicativity : ∃ μ, IsNaturalMultiplicativity f μ := by
  refine ⟨fun S T hT h₁ h₂ h₃ => multiplicativityIso hT h₁ h₂ h₃, ?_, ?_⟩
  · intro S T T' h v₁ v₂ v₃ h' v₁' v₂' v₃' e
    have key := CommSq.mk (productHom_natural (isShortExact_cechMap_curve h v₁ v₂ v₃)
      (exists_resolution_curve v₁) (exists_resolution_curve v₃)
      (isShortExact_cechMap_curve h' v₁' v₂' v₃') (exists_resolution_curve v₁')
      (exists_resolution_curve v₃') e)
    refine CommSq.w ?_
    exact CommSq.vert_inv (g := (multiplicativityIso h v₁ v₂ v₃).symm)
      (h := (multiplicativityIso h' v₁' v₂' v₃').symm) key
  · intro S S' φ T h v₁ v₂ v₃ h' v₁' v₂' v₃'
    obtain ⟨b₁, hb₁, -⟩ := existsUnique_isDetBaseChange_curve v₁ φ
    obtain ⟨b₂, hb₂, -⟩ := existsUnique_isDetBaseChange_curve v₂ φ
    obtain ⟨b₃, hb₃, -⟩ := existsUnique_isDetBaseChange_curve v₃ φ
    refine ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, ?_⟩
    have key := CommSq.mk ((Category.assoc _ _ _).trans
      (productHom_baseChange φ (isShortExact_cechMap_curve h v₁ v₂ v₃)
        (isShortExact_cechMap_curve h' v₁' v₂' v₃') (exists_resolution_curve v₁)
        (exists_resolution_curve v₃) (isQuasiIso_pullback_curve v₁ φ)
        (isQuasiIso_pullback_curve v₃ φ) hb₁ hb₂ hb₃).symm)
    refine CommSq.w ?_
    exact CommSq.vert_inv (g := ((pullback φ.left).mapIso (multiplicativityIso h v₁ v₂ v₃)).symm)
      (h := (multiplicativityIso h' v₁' v₂' v₃').symm) key

end AlgebraicGeometry.DetCohomology
