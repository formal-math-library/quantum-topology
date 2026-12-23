import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.SectionIdeal
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.TwistSequence

/-!
# The determinant of cohomology of a line bundle twisted along a section

For a line bundle `M` on `X × S`, `X` a smooth projective curve, and a section `i` of the
projection to `S` with ideal sheaf `I`, the determinants of cohomology of `M ⊗ I` and of `M`
differ by `i^* M`. In particular twisting down along two sections changes the determinant by the
pullbacks along the sections.

## Main statements

* `AlgebraicGeometry.DetCohomology.nonempty_detCohomology_twist_iso`.
* `AlgebraicGeometry.DetCohomology.nonempty_detCohomology_twist_twist_iso`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.Picard

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] {S : Over (Spec (.of k))} {i j : S.left ⟶ Total f S}
  {M : (Total f S).Modules}

/-- A line bundle twisted down along a section of the curve is a line bundle. -/
theorem isVectorBundle_twist (hi : i ≫ pullback.snd f S.hom = 𝟙 _) (hM : M.IsInvertible) :
    (tensorObj M (idealModule i)).IsVectorBundle :=
  hM.isVectorBundle.tensorObj (isInvertible_idealModule_section hi).isVectorBundle

/-- The determinant of cohomology of a line bundle is that of its twist down along a section
times its pullback along the section. -/
theorem nonempty_detCohomology_twist_iso (hi : i ≫ pullback.snd f S.hom = 𝟙 _)
    (hM : M.IsInvertible) :
    Nonempty (tensorObj (detCohomology f S (tensorObj M (idealModule i)))
      ((Scheme.Modules.pullback i).obj M) ≅ detCohomology f S M) := by
  have := isClosedImmersion_section hi
  have hI := isInvertible_idealModule_section hi
  have hN : ((Scheme.Modules.pullback i).obj M).IsInvertible := hM.pullback i
  have h₁ := isVectorBundle_twist hi hM
  have := h₁.isQuasicoherent
  have := hM.isQuasicoherent
  have := hN.isQuasicoherent
  have : (twistSequence i M).X₃.IsQuasicoherent := isQuasicoherent_pushforward_obj i
  obtain ⟨C⟩ := nonempty_twoChartCover f
  have hT : ∀ V : S.left.affineOpens,
      IsShortExact (cechMap V.1 (twistSequence i M).f) (cechMap V.1 (twistSequence i M).g) :=
    fun V => isShortExact_cechMap (shortExact_twistSequence hM hI) V.2
      (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩) (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩) C.sup_eq_top
  have h' := exists_resolution_curve (f := f) h₁
  have h'' := exists_resolution_sectionImage hi hN
  have := isIso_productHom hT h' h''
  obtain ⟨φ⟩ := nonempty_detCohomology_sectionImage_iso hi hN
  let ψ : tensorObj (detCohomology f S (tensorObj M (idealModule i)))
      ((Scheme.Modules.pullback i).obj M) ≅
        tensorObj (detCohomology f S (tensorObj M (idealModule i)))
          (detCohomology f S ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M))) :=
    tensorMapIso (Iso.refl _) φ.symm
  exact ⟨ψ ≪≫ asIso (productHom (T := twistSequence i M) hT h' h'')⟩

/-- Twists down along two sections have determinants of cohomology differing by the pullbacks
along the sections. -/
theorem nonempty_detCohomology_twist_twist_iso (hi : i ≫ pullback.snd f S.hom = 𝟙 _)
    (hj : j ≫ pullback.snd f S.hom = 𝟙 _) (hM : M.IsInvertible) :
    Nonempty (tensorObj (detCohomology f S (tensorObj M (idealModule i)))
        ((Scheme.Modules.pullback i).obj M) ≅
      tensorObj (detCohomology f S (tensorObj M (idealModule j)))
        ((Scheme.Modules.pullback j).obj M)) := by
  obtain ⟨e⟩ := nonempty_detCohomology_twist_iso hi hM
  obtain ⟨e'⟩ := nonempty_detCohomology_twist_iso hj hM
  exact ⟨e ≪≫ e'.symm⟩

end AlgebraicGeometry.DetCohomology
