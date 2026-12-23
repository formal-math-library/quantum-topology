import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.SumMapPoint

/-!
# Morphisms out of a curve given on the two charts

The charts of a curve are spectra of algebras mapping to it, every point with values in an algebra
which lies in a chart is evaluation at it, and a morphism out of the curve is a pair of morphisms
out of the charts agreeing on the overlap.

## Main definitions

* `ClassicalLanglands.Picard.affineIncl`, `TwoChartCover.incl₀`, `TwoChartCover.incl₁`.

## Main results

* `ClassicalLanglands.Picard.specOverMap_pointHom_affineIncl`.
* `ClassicalLanglands.Picard.TwoChartCover.existsUnique_hom`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands.CurveBridge

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The spectrum of the functions on an affine open, as a scheme over `k` mapping to `X`. -/
def affineIncl {U : X.left.Opens} (hU : IsAffineOpen U) :
    letI := (constants X.hom U).toAlgebra
    specOver k Γ(X.left, U) ⟶ X :=
  letI := (constants X.hom U).toAlgebra
  Over.homMk hU.fromSpec (by
    change hU.fromSpec ≫ X.hom = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ U le_top)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU le_top).symm)

@[simp]
theorem affineIncl_left {U : X.left.Opens} (hU : IsAffineOpen U) :
    (affineIncl hU).left = hU.fromSpec :=
  rfl

instance isOpenImmersion_affineIncl {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsOpenImmersion (affineIncl hU).left :=
  hU.isOpenImmersion_fromSpec

/-- A point with values in an algebra lying in an affine open is evaluation at it. -/
theorem specOverMap_pointHom_affineIncl {R : Type u} [CommRing R] [Algebra k R]
    (y : specOver k R ⟶ X) {U : X.left.Opens} (hU : IsAffineOpen U) (hy : ⊤ ≤ y.left ⁻¹ᵁ U) :
    letI := (constants X.hom U).toAlgebra
    specOverMap (pointHom (Over.w y) hy) ≫ affineIncl hU = y := by
  exact Over.OverMorphism.ext (Spec_map_appLE_comp_fromSpec y.left hU hy)

namespace TwoChartCover

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The first chart mapping to the curve. -/
def incl₀ : specOver k C.toTwoChartCurve.A₀ ⟶ X :=
  affineIncl C.isAffineOpen₀

/-- The second chart mapping to the curve. -/
def incl₁ : specOver k C.toTwoChartCurve.A₁ ⟶ X :=
  affineIncl C.isAffineOpen₁

instance : IsOpenImmersion C.incl₀.left := isOpenImmersion_affineIncl C.isAffineOpen₀

instance : IsOpenImmersion C.incl₁.left := isOpenImmersion_affineIncl C.isAffineOpen₁

theorem specOverMap_i₀_incl₀ :
    (specOverMap C.toTwoChartCurve.i₀ ≫ C.incl₀).left = C.isAffineOpen_inf.fromSpec :=
  IsAffineOpen.map_fromSpec C.isAffineOpen₀ C.isAffineOpen_inf (homOfLE inf_le_left).op

theorem specOverMap_i₁_incl₁ :
    (specOverMap C.toTwoChartCurve.i₁ ≫ C.incl₁).left = C.isAffineOpen_inf.fromSpec :=
  IsAffineOpen.map_fromSpec C.isAffineOpen₁ C.isAffineOpen_inf (homOfLE inf_le_right).op

/-- A point of a chart is evaluation at it. -/
theorem specOverMap_pointHom_incl₁ {R : Type u} [CommRing R] [Algebra k R]
    (y : specOver k R ⟶ X) (hy : ⊤ ≤ y.left ⁻¹ᵁ C.U₁) :
    specOverMap (R := C.toTwoChartCurve.A₁) (pointHom (Over.w y) hy) ≫ C.incl₁ = y :=
  specOverMap_pointHom_affineIncl y C.isAffineOpen₁ hy

/-- A point of a chart is evaluation at it. -/
theorem specOverMap_pointHom_incl₀ {R : Type u} [CommRing R] [Algebra k R]
    (y : specOver k R ⟶ X) (hy : ⊤ ≤ y.left ⁻¹ᵁ C.U₀) :
    specOverMap (R := C.toTwoChartCurve.A₀) (pointHom (Over.w y) hy) ≫ C.incl₀ = y :=
  specOverMap_pointHom_affineIncl y C.isAffineOpen₀ hy

/-- Morphisms out of the curve are pairs of morphisms out of the charts agreeing on the
overlap. -/
theorem existsUnique_hom {P : Over (Spec (CommRingCat.of k))}
    (g₀ : specOver k C.toTwoChartCurve.A₀ ⟶ P) (g₁ : specOver k C.toTwoChartCurve.A₁ ⟶ P)
    (h : specOverMap C.toTwoChartCurve.i₀ ≫ g₀ = specOverMap C.toTwoChartCurve.i₁ ≫ g₁) :
    ∃! f : X ⟶ P, C.incl₀ ≫ f = g₀ ∧ C.incl₁ ≫ f = g₁ := by
  let S : Bool → Over (Spec (CommRingCat.of k)) := fun b ↦
    cond b (specOver k C.toTwoChartCurve.A₁) (specOver k C.toTwoChartCurve.A₀)
  let ι : ∀ b, S b ⟶ X := fun b ↦ match b with | true => C.incl₁ | false => C.incl₀
  let g : ∀ b, S b ⟶ P := fun b ↦ match b with | true => g₁ | false => g₀
  have : ∀ b, IsOpenImmersion (ι b).left := fun b ↦ by cases b <;> dsimp [ι] <;> infer_instance
  have hcov : ∀ p : X.left, ∃ b q, (ι b).left q = p := fun p ↦ by
    rcases Opens.mem_sup.1 (C.sup_eq_top ▸ Opens.mem_top p) with hp | hp
    · exact ⟨false, C.isAffineOpen₀.range_fromSpec.ge hp⟩
    · exact ⟨true, C.isAffineOpen₁.range_fromSpec.ge hp⟩
  let 𝒰 : X.left.OpenCover := Scheme.Cover.mkOfCovers Bool (fun b ↦ (S b).left)
    (fun b ↦ (ι b).left) hcov
  have key : pullback.fst C.incl₀.left C.incl₁.left ≫ g₀.left =
      pullback.snd C.incl₀.left C.incl₁.left ≫ g₁.left := by
    let m := C.isAffineOpen_inf.fromSpec
    let p := pullback.fst C.incl₀.left C.incl₁.left ≫ C.incl₀.left
    have hp : Set.range p ⊆ Set.range m := by
      rintro _ ⟨z, rfl⟩
      rw [C.isAffineOpen_inf.range_fromSpec]
      refine ⟨C.isAffineOpen₀.range_fromSpec.le ⟨_, rfl⟩, ?_⟩
      refine C.isAffineOpen₁.range_fromSpec.le
        ⟨pullback.snd C.incl₀.left C.incl₁.left z, ?_⟩
      exact congrArg (fun φ : _ ⟶ X.left ↦ φ z) pullback.condition.symm
    let l := IsOpenImmersion.lift m p hp
    have h₀ : pullback.fst C.incl₀.left C.incl₁.left =
        l ≫ (specOverMap C.toTwoChartCurve.i₀).left := by
      refine (cancel_mono C.incl₀.left).1 (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact ((IsOpenImmersion.lift_fac m p hp).symm).trans
        (congrArg (l ≫ ·) C.specOverMap_i₀_incl₀.symm)
    have h₁ : pullback.snd C.incl₀.left C.incl₁.left =
        l ≫ (specOverMap C.toTwoChartCurve.i₁).left := by
      refine (cancel_mono C.incl₁.left).1 (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact (pullback.condition.symm.trans (IsOpenImmersion.lift_fac m p hp).symm).trans
        (congrArg (l ≫ ·) C.specOverMap_i₁_incl₁.symm)
    rw [h₀, h₁]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun q ↦ l ≫ q.left) h).trans (Category.assoc _ _ _).symm)
  have hg : ∀ a b, pullback.fst (ι a).left (ι b).left ≫ (g a).left =
      pullback.snd (ι a).left (ι b).left ≫ (g b).left := by
    intro a b
    cases a <;> cases b
    · rw [show pullback.fst (ι false).left (ι false).left = pullback.snd _ _ from
        (cancel_mono (ι false).left).1 pullback.condition]
    · exact key
    · rw [← pullbackSymmetry_hom_comp_fst, ← pullbackSymmetry_hom_comp_snd, Category.assoc,
        Category.assoc]
      exact (congrArg (_ ≫ ·) key).symm
    · rw [show pullback.fst (ι true).left (ι true).left = pullback.snd _ _ from
        (cancel_mono (ι true).left).1 pullback.condition]
  let φ := 𝒰.glueMorphisms (fun b ↦ (g b).left) hg
  have hφ : ∀ b, (ι b).left ≫ φ = (g b).left := 𝒰.ι_glueMorphisms _ hg
  have hw : φ ≫ P.hom = X.hom := 𝒰.hom_ext _ _ fun b ↦ by
    change (ι b).left ≫ _ = (ι b).left ≫ _
    rw [reassoc_of% (hφ b), Over.w (g b), Over.w (ι b)]
  refine ⟨Over.homMk φ hw, ⟨Over.OverMorphism.ext (hφ false), Over.OverMorphism.ext (hφ true)⟩,
    fun f ⟨hf₀, hf₁⟩ ↦ Over.OverMorphism.ext (𝒰.hom_ext _ _ fun b ↦ ?_)⟩
  refine Eq.trans ?_ (hφ b).symm
  cases b
  · exact congrArg (fun q ↦ q.left) hf₀
  · exact congrArg (fun q ↦ q.left) hf₁

end TwoChartCover

end ClassicalLanglands.Picard
