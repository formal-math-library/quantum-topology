import Canon.Lemmas.ClassicalLanglands.WeilPairing.Bilinear
import Canon.Lemmas.ClassicalLanglands.WeilPairing.BundlePullback
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PointValue
import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport

/-!
# The Weil pairing with a tensor product

A family of line bundles is the tensor product of two others if it is isomorphic to it by
isomorphisms that respect the comparison maps.  Then its Weil pairing with any family of line
bundles is the tensor product of the Weil pairings.

## Main definitions and results

* `AlgebraicGeometry.DetCohomology.BundleFamily.IsTensor`
* `LanglandsStatement.StackLine.nonempty_weilPairing_iso_tensor`
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Opposite DerivedGeometry

namespace AlgebraicGeometry.DetCohomology.BundleFamily

open Scheme.Modules (IsPullbackSquare)

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}

/-- A family of bundles is the tensor product of two others, up to isomorphisms that respect the
comparison maps. -/
def IsTensor (N L M : BundleFamily f π) : Prop :=
  ∃ e : ∀ y, N.obj y ≅ (L.tensor M).obj y, ∀ {a b} (g : a ⟶ b),
    IsPullbackSquare (totalMap f (π.map g)) (e b).hom (e a).hom (N.map g).hom
      ((L.tensor M).map g).hom

variable {N L M : BundleFamily f π}

/-- Inverse images of a tensor product of families. -/
theorem IsTensor.along (H : IsTensor N L M) {Z : Type w'} [Category.{v'} Z] (Φ : Z ⥤ Y)
    {ρ : Z ⥤ Over (Spec (.of k))} (h : Φ ⋙ π = ρ) :
    IsTensor (StackFamily.along N Φ h) (StackFamily.along L Φ h) (StackFamily.along M Φ h) := by
  subst h
  obtain ⟨e, he⟩ := H
  exact ⟨fun z => e (Φ.obj z), fun g => he (Φ.map g)⟩

variable [IsSmoothProjectiveCurve f] [GeometricallyConnected f]

/-- The class of the Weil pairing with a tensor product of line bundles. -/
theorem IsTensor.weilClass_eq_mul (H : IsTensor N L M) {E : BundleFamily f π}
    (hE : ∀ y, (E.obj y).IsInvertible) (hL : ∀ y, (L.obj y).IsInvertible)
    (hM : ∀ y, (M.obj y).IsInvertible) : E.weilClass N = E.weilClass L * E.weilClass M :=
  (weilClass_congr E H.choose H.choose_spec).trans (weilClass_tensor E hE hL hM)

end AlgebraicGeometry.DetCohomology.BundleFamily

namespace LanglandsStatement.StackLine

open AlgebraicGeometry AlgebraicGeometry.DetCohomology
open SatakeTheory.MainEquivalence (prodSecondMap)
open SatakeTheory.ModuleFibre (prodLiftMap)

section

variable {k : Type u} [CommRing k] {P V : ClassicalPrestack k} (L : StackLine (P.prod P))
  {m m' : V.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- Inverse images of a line on pairs along isomorphic maps in the second component. -/
def pullbackSecondIso (i : m ≅ m') :
    (L.pullback (prodSecondMap P m)).Iso (L.pullback (prodSecondMap P m')) :=
  L.pullbackTransform (prodLiftMap (𝟙 _) (BasedCategory.whiskerLeft _ i.hom))

end

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {P V W : ClassicalPrestack k} (U : BundleFamily f (spectra P))

/-- The inverse image of a family of bundles along a map of prestacks. -/
abbrev familyAlong (F : V.toBasedCategory ⥤ᵇ P.toBasedCategory) : BundleFamily f (spectra V) :=
  StackFamily.along U _ (comp_spectra F)

theorem familyAlong_comp (F : V.toBasedCategory ⥤ᵇ P.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    familyAlong U (G.comp F) = StackFamily.along (familyAlong U F) _ (comp_spectra G) :=
  (StackFamily.along_along F.op (comp_spectra F) U G.op (comp_spectra G) (Θ := (G.comp F).op) rfl
    (comp_spectra (G.comp F))).symm

variable [IsSmoothProjectiveCurve f] [GeometricallyConnected f]

/-- **The line of the Weil pairings with a tensor product** of line bundles. -/
theorem nonempty_weilPairing_iso_tensor {E N L M : BundleFamily f (spectra V)}
    (H : BundleFamily.IsTensor N L M) (hE : ∀ y, (E.obj y).IsInvertible)
    (hL : ∀ y, (L.obj y).IsInvertible) (hM : ∀ y, (M.obj y).IsInvertible) :
    Nonempty ((ofBundle (E.isLineBundle_weilPairing N)).Iso
      ((ofBundle (E.isLineBundle_weilPairing L)).tensor
        (ofBundle (E.isLineBundle_weilPairing M)))) := by
  have h₁ := E.isLineBundle_weilPairing L
  have h₂ := E.isLineBundle_weilPairing M
  obtain ⟨i⟩ := ((E.isLineBundle_weilPairing N).class_eq_iff (h₁.tensor h₂)).1 (by
    rw [BundleFamily.class_weilPairing, H.weilClass_eq_mul hE hL hM,
      ← BundleFamily.class_weilPairing, ← BundleFamily.class_weilPairing]
    exact ((h₁.tensor h₂).class_eq_mul h₁ h₂ (CategoryTheory.Iso.refl _)).symm)
  exact ⟨(ofBundleIso _ _ i).trans (ofBundleTensorIso _ _).symm⟩

variable {U}

/-- If the inverse images of a line on pairs are Weil pairings with a family of line bundles, then
they respect tensor products in the second component. -/
theorem nonempty_pullback_prodSecondMap_iso_tensor {L : StackLine (P.prod P)}
    (hL : ∀ {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ (P.prod P).toBasedCategory),
      Nonempty ((L.pullback F).Iso (.ofBundle (BundleFamily.isLineBundle_weilPairing
        (familyAlong U (F.comp (ClassicalPrestack.fiberProductFst _ _)))
        (familyAlong U (F.comp (ClassicalPrestack.fiberProductSnd _ _)))))))
    (hU : ∀ {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ P.toBasedCategory) (y),
      ((familyAlong U F).obj y).IsInvertible)
    {m p q : V.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (h : BundleFamily.IsTensor (familyAlong U m) (familyAlong U p) (familyAlong U q)) :
    Nonempty ((L.pullback (prodSecondMap P m)).Iso
      ((L.pullback (prodSecondMap P p)).tensor (L.pullback (prodSecondMap P q)))) := by
  obtain ⟨i⟩ := hL (prodSecondMap P m)
  obtain ⟨i₁⟩ := hL (prodSecondMap P p)
  obtain ⟨i₂⟩ := hL (prodSecondMap P q)
  have h' := h.along _ (comp_spectra (ClassicalPrestack.fiberProductSnd P.toFinal V.toFinal))
  rw [← familyAlong_comp, ← familyAlong_comp, ← familyAlong_comp] at h'
  obtain ⟨j⟩ := nonempty_weilPairing_iso_tensor h'
    (hU (ClassicalPrestack.fiberProductFst P.toFinal V.toFinal)) (hU _) (hU _)
  exact ⟨i.trans (j.trans (i₁.symm.tensor i₂.symm))⟩

end LanglandsStatement.StackLine

end
