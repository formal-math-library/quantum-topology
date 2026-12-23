import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartFrame
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.Lines
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.CurveCharts

/-!
# Two charts of a curve with sections of a torus torsor

A torsor of a split torus on a smooth projective connected curve has sections on two affine opens
that cover the curve and meet in an affine open; the sections differ there by a point of the
torus.

## Main results

* `BunUnipotent.exists_twoCharts_of_sections`: the transition of two sections.
* `BunUnipotent.exists_curveTwoCharts`: two affine charts with sections and their transition.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian AlgebraicGeometry.SplitTorus
open ClassicalLanglands ClassicalLanglands.CurveBridge
open scoped MonObj

noncomputable section

namespace BunUnipotent

open Cospan

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

/-- Two affine opens covering a scheme give an open pair of charts. -/
theorem isOpenPair_chartι {U₀ U₁ : C.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (hcov : U₀ ⊔ U₁ = ⊤) : IsOpenPair (chartι h₀) (chartι h₁) where
  left := h₀.isOpenImmersion_fromSpec
  right := h₁.isOpenImmersion_fromSpec
  covers x := by
    have hx : x ∈ U₀ ⊔ U₁ := by rw [hcov]; trivial
    rcases hx with hx | hx
    · exact .inl (h₀.range_fromSpec.ge hx : x ∈ Set.range h₀.fromSpec)
    · exact .inr (h₁.range_fromSpec.ge hx : x ∈ Set.range h₁.fromSpec)

/-- Two affine charts with affine intersection meet in the chart of the intersection. -/
theorem isPullback_chartι {U₀ U₁ : C.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁)) :
    IsPullback (chartRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) (chartRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁))
      (chartι h₀) (chartι h₁) := by
  have e₀ := h₀.map_fromSpec h₀₁ (homOfLE inf_le_left).op
  have e₁ := h₁.map_fromSpec h₀₁ (homOfLE inf_le_right).op
  have : IsOpenImmersion (chartι h₁).left := h₁.isOpenImmersion_fromSpec
  have : IsOpenImmersion (chartRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).left :=
    @IsOpenImmersion.of_comp _ _ _ (chartRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).left
      h₀.fromSpec h₀.isOpenImmersion_fromSpec (e₀.symm ▸ h₀₁.isOpenImmersion_fromSpec)
  refine isPullback_of_preimage (Over.OverMorphism.ext (e₀.trans e₁.symm)) fun z y hy ↦ ?_
  have h : (chartι h₀).left z ∈ U₀ ⊓ U₁ :=
    ⟨h₀.range_fromSpec.le ⟨z, rfl⟩, h₁.range_fromSpec.le ⟨y, hy⟩⟩
  obtain ⟨w, hw⟩ := h₀₁.range_fromSpec.ge h
  exact ⟨w, h₀.fromSpec.isOpenEmbedding.injective ((congr($e₀ w)).trans hw)⟩

variable {X : Type u} [AddCommGroup X]

/-- Sections of a torsor of a split torus on two affine charts differ by a point of the torus. -/
theorem exists_twoCharts_of_sections {F : SchemeTorsor (scheme k X) C} {U₀ U₁ : C.left.Opens}
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (hcov : U₀ ⊔ U₁ = ⊤) {s₀ : chartSpec U₀ ⟶ F.tot}
    {s₁ : chartSpec U₁ ⟶ F.tot} (hs₀ : s₀ ≫ F.proj = chartι h₀)
    (hs₁ : s₁ ≫ F.proj = chartι h₁) :
    ∃ c : TwoCharts X C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right),
      c.chart₀ = chartι h₀ ∧ c.chart₁ = chartι h₁ := by
  obtain ⟨τ, hτ, -⟩ := SchemeTorsor.existsUnique_translation F
    (chartRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) ≫ s₀) (chartRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) ≫ s₁)
    (by rw [Category.assoc, Category.assoc, hs₀, hs₁, chartRes_chartι h₀ h₀₁,
      chartRes_chartι h₁ h₀₁])
  refine ⟨
    { chart₀ := chartι h₀
      chart₁ := chartι h₁
      isPullback := isPullback_chartι h₀ h₁ h₀₁
      isOpenPair := isOpenPair_chartι h₀ h₁ hcov
      sect₀ := s₀
      sect₁ := s₁
      point := (AddMonoidAlgebra.lift k (chartAlg C.hom (U₀ ⊓ U₁)) X).symm
        (algHomEquivSpec.symm τ)
      sect₀_proj := hs₀
      sect₁_proj := hs₁
      transition := ?_ }, rfl, rfl⟩
  rw [charPoint, Equiv.apply_symm_apply]
  let _ := (constants C.hom (U₀ ⊓ U₁)).toAlgebra
  exact hτ.symm.trans (congrArg (fun z ↦ lift _ z ≫ F.act)
    (algHomEquivSpec.apply_symm_apply τ).symm)

/-- **A torsor of a split torus on a curve on two affine charts.** -/
theorem exists_curveTwoCharts [Module.Free ℤ X] [Module.Finite ℤ X] [IsAlgClosed k]
    [IsSmoothProjectiveCurve C.hom] [IsIntegral C.left] (F : SchemeTorsor (scheme k X) C) :
    ∃ (U₀ U₁ : C.left.Opens) (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁),
      U₀ ⊔ U₁ = ⊤ ∧ IsAffineOpen (U₀ ⊓ U₁) ∧ Nonempty ↑(U₀ ⊓ U₁) ∧
      ∃ c : TwoCharts X C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
        (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right),
        c.chart₀ = chartι h₀ ∧ c.chart₁ = chartι h₁ := by
  let _ : RightActObj (scheme k X) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨U₀, U₁, h₀, h₁, s₀, s₁, hs₀, hs₁, hcov, h₀₁, hne⟩ :=
    exists_twoCharts (C := C) (M := X) (π := F.proj) F.isPullback
  exact ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, hne, exists_twoCharts_of_sections h₀ h₁ h₀₁ hcov hs₀ hs₁⟩

end BunUnipotent
