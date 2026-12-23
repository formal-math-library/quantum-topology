import Canon.ClassicalLanglands.BundleSectionsPullback
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.BundleSections

/-!
# Inverse images of sections: linearity and trivialisations

The inverse image of sections along a morphism of local systems is semilinear over the map of the
base rings.  In trivialisations that correspond it is the pullback of functions on `X_R`.

## Main results

* `ClassicalLanglands.LocalSystemPoint.pullbackSection_smul`.
* `ClassicalLanglands.LocalSystemPoint.valuesAlong_pullbackSection`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace TensorProduct
  Opposite AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A C : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  (m : A ⟶ C) (V : FDComod.{u, u} k H)

/-- The map of the bases `X_{R'} ⟶ X_R` under a morphism of local systems. -/
abbrev baseMap : C.base ⟶ A.base :=
  X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op

theorem baseMap_baseScalars (r : A.toBunPoint.algebra) :
    (baseMap m).left.appTop (A.baseScalars r) = C.baseScalars (m.toBunHom.map.hom r) := by
  let φ := m.toBunHom.map
  have h1 : (baseMap m).left ≫ (CartesianMonoidalCategory.snd X _).left =
      (CartesianMonoidalCategory.snd X _).left ≫ ((algSpec (CommRingCat.of k)).map φ.op).left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.hom.toRingHom)
  have h3 := congrArg Scheme.Hom.appTop h1
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h3
  refine (ConcreteCategory.congr_hom h3 _).trans ?_
  exact congrArg (CartesianMonoidalCategory.snd X _).left.appTop
    (ConcreteCategory.congr_hom h2 r).symm

/-- **The inverse image of sections is semilinear** over the map of the base rings. -/
theorem pullbackSection_smul (r : A.toBunPoint.algebra) (s : A.bundleSections V) :
    pullbackSection m V (r • s) = m.toBunHom.map.hom r • pullbackSection m V s := by
  refine (congrArg (pullbackSection m V) (bundleSections_smul r s)).trans ?_
  refine (Scheme.Modules.Hom.app_smul (bundleComparison m.toBunHom.torsor V) _ s).trans ?_
  refine Eq.trans ?_ (bundleSections_smul (m.toBunHom.map.hom r) (pullbackSection m V s)).symm
  rw [← baseMap_baseScalars]
  rfl

/-- **The inverse image in trivialisations**: for sections of the two torsors that correspond it is
the pullback of functions along `X_{R'} ⟶ X_R`. -/
theorem valuesAlong_pullbackSection {σ : A.base ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 A.base) {τ : C.base ⟶ C.toBunPoint.torsor.tot}
    (hτ : τ ≫ C.toBunPoint.torsor.proj = 𝟙 C.base)
    (h : τ ≫ m.toBunHom.torsor.hom = baseMap m ≫ σ) (s : A.bundleSections V) :
    valuesAlong hτ V ⊤ (pullbackSection m V s) =
      (overMap (baseMap m).left (Over.w _) (W := ⊤) (W' := ⊤) le_top).toLinearMap.rTensor V
        (valuesAlong hσ V ⊤ s) := by
  refine (LinearMap.rTensor_comp_apply V _ _ _).symm.trans
    (Eq.trans ?_ (LinearMap.rTensor_comp_apply V _ _ _))
  refine LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext fun a => ?_)) _
  exact overMap_square (z'' := C.base.hom) (z₁ := C.toBunPoint.torsor.proj.left ≫ C.base.hom)
    m.toBunHom.torsor.hom.left (by simp only [Over.w]) τ.left (by simp only [Over.w]) σ.left
    (by simp only [Over.w]) (baseMap m).left (Over.w _) (congrArg CommaMorphism.left h)
    (W := A.toBunPoint.torsor.proj.left ⁻¹ᵁ ⊤) (W₁ := C.toBunPoint.torsor.proj.left ⁻¹ᵁ ⊤)
    (W₂ := ⊤) (W'' := ⊤) le_top le_top le_top le_top a

end ClassicalLanglands.LocalSystemPoint
