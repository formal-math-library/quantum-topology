/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.PointTransition

/-!
# Bundles over the ground field with points over two charts

A bundle on a curve with points over two charts is glued by the function with values in the group by
which they differ, and this function has constant coefficients in the parameter.

## Main definitions

* `ClassicalLanglands.toProdPoint`: the curve as its product with the point.
* `ClassicalLanglands.constantPoint`: functions with values in the group without parameters.

## Main results

* `ClassicalLanglands.nonempty_gluedBundle_hom_of_points`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry MonoidalCategory
open HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (groupPoint)

universe u

namespace ClassicalLanglands

/-- The spectrum of the ground field is the base. -/
theorem isIso_asOver_hom (k : Type u) [Field k] :
    IsIso ((Spec (.of k)).asOver (Spec (.of k))).hom :=
  inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))

/-- Maps to the spectrum of the ground field are equal. -/
theorem hom_ext_asOver {k : Type u} [Field k] {S : Over (Spec (CommRingCat.of k))}
    (a b : S ⟶ (Spec (.of k)).asOver (Spec (.of k))) : a = b := by
  have := isIso_asOver_hom k
  exact Over.OverMorphism.ext ((cancel_mono ((Spec (.of k)).asOver (Spec (.of k))).hom).1
    ((Over.w a).trans (Over.w b).symm))

variable {k H : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The curve as its product with the point. -/
def toProdPoint : X ⟶ X ⊗ (Spec (.of k)).asOver (Spec (.of k)) :=
  CartesianMonoidalCategory.lift (𝟙 X) (Over.homMk X.hom
    ((congrArg (X.hom ≫ ·) (Spec.map_id (.of k))).trans (Category.comp_id X.hom)))

/-- A chart of the curve times a point. -/
theorem includeRight_comp_toProdPoint {A : Type u} [CommRing A] [Algebra k A]
    (ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) :
    algHomEquivSpec (Algebra.TensorProduct.includeRight : A →ₐ[k] k ⊗[k] A) ≫ ι ≫ toProdPoint X =
      prodChart ι k := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [toProdPoint]
  · exact hom_ext_asOver _ _

variable [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))}
  {σ₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ P.tot}
  {σ₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ P.tot}

variable (H C) in
/-- The function with values in the group on the overlap over the ground field. -/
abbrev constantPoint : Points k H C.toTwoChartCurve.A →* Points k H (k ⊗[k] C.toTwoChartCurve.A) :=
  pointsMap k H Algebra.TensorProduct.includeRight

/-- **A bundle with points over two charts is glued** by the point of the group by which they
differ. -/
theorem nonempty_gluedBundle_hom_of_points (h₀ : σ₀ ≫ P.proj = C.ι₀ ≫ toProdPoint X)
    (h₁ : σ₁ ≫ P.proj = C.ι₁ ≫ toProdPoint X) {g : Points k H C.toTwoChartCurve.A}
    (hg : CartesianMonoidalCategory.lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ σ₀)
      (groupPoint g) ≫ P.act = algHomEquivSpec C.toTwoChartCurve.i₁ ≫ σ₁) :
    Nonempty (gluedBundle C (constantPoint H C g) ⟶
      (⟨_, P⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k))))) := by
  have hr {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] (i : A →ₐ[k] A')
      (σ : (Spec (.of A)).asOver (Spec (.of k)) ⟶ P.tot) :
      algHomEquivSpec ((Algebra.TensorProduct.map (AlgHom.id k k) i).restrictScalars k) ≫
        algHomEquivSpec Algebra.TensorProduct.includeRight ≫ σ =
          algHomEquivSpec (Algebra.TensorProduct.includeRight : A' →ₐ[k] k ⊗[k] A') ≫
            algHomEquivSpec i ≫ σ := by
    rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    congr 2
  obtain ⟨i⟩ := BunG.nonempty_gluedBundle_iso
    (σ₀ := algHomEquivSpec Algebra.TensorProduct.includeRight ≫ σ₀)
    (σ₁ := algHomEquivSpec Algebra.TensorProduct.includeRight ≫ σ₁) (g := constantPoint H C g)
    (by rw [Category.assoc, h₀, includeRight_comp_toProdPoint]; rfl)
    (by rw [Category.assoc, h₁, includeRight_comp_toProdPoint]; rfl) (by
      have hg' : groupPoint (constantPoint H C g) =
          algHomEquivSpec Algebra.TensorProduct.includeRight ≫ groupPoint g :=
        algHomEquivSpec_comp _ _
      rw [hg']
      refine (congrArg (fun x ↦ CartesianMonoidalCategory.lift x _ ≫ P.act)
        (hr C.toTwoChartCurve.i₀ σ₀)).trans (Eq.trans ?_ (hr C.toTwoChartCurve.i₁ σ₁).symm)
      rw [← hg, CartesianMonoidalCategory.comp_lift_assoc])
  exact ⟨i.hom⟩

end ClassicalLanglands
