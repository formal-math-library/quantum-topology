/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.MainEquivalence.DeepBundles.AffineSpace
import Canon.Lemmas.FurtherNotions.SectionDegree
import Canon.MainEquivalence.CurveGenus

/-!
# Line bundles of degree zero on a curve of genus one

A line bundle of degree zero on a curve is trivial as soon as it has a section. So on a curve of
genus one a non-trivial line bundle of degree zero has no cohomology, by the theorem of Riemann and
Roch.

## Main results

* `ClassicalLanglands.CurveBridge.nonempty_iso_structureModule`
* `BunUnipotent.TwoCharts.exists_eq_add`: the first cohomology, for the line of a character.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands ClassicalLanglands.CurveBridge
open AlgebraicGeometry.SplitTorus SatakeTheory.MainEquivalence Module

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] {L : X.Modules}

/-- **A line bundle of degree zero with a section is trivial.** -/
theorem nonempty_iso_structureModule (hL : HasLineFrames L) {s : Γ(L, ⊤)} (hs : s ≠ 0)
    (h : L.sectionDegree f s = 0) : Nonempty (L ≅ Scheme.Modules.structureModule X) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f L
  have := isCurveField f
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have hv : toFibre L ⊤ s ≠ 0 := fun h0 ↦
    hs (toFibre_injective hL.hasFrames ⊤ (h0.trans (map_zero _).symm))
  obtain ⟨D, hD⟩ := exists_isDivisorOf f hL hv
  rw [FurtherNotions.sectionDegree_eq_degree f hL hv hD hs, CurveField.degree] at h
  have hD0 (P) : 0 ≤ D P := by
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    have h1 := ((hD (toPlace f x) 1).1 ((one_smul X.functionField (toFibre L ⊤ s)).symm ▸
      (mem_lattice_toPlace f).2 (toFibre_mem_stalkSubgroup s trivial))).resolve_left one_ne_zero
    exact neg_nonpos.1 (h1.trans_eq (CurveField.ord_one _))
  obtain rfl : D = 0 := Finsupp.ext fun P ↦ by_contra fun hP ↦
    hP ((Finset.sum_eq_zero_iff_of_nonneg fun P _ ↦ hD0 P).1 h P (Finsupp.mem_support_iff.2 hP))
  refine nonempty_iso_of_isDivisorOf hL (fun x ↦ ⟨⊤, trivial, _, isFrame_one⟩) hv
    (isFrame_one.fibreBasis.ne_zero 0) hD (isDivisorOf_of_ord fun y ↦
      ⟨⊤, trivial, _, 1, isFrame_one, one_ne_zero, ?_, CurveField.ord_one _⟩)
  rw [one_smul, IsFrame.fibreBasis_apply]

end ClassicalLanglands.CurveBridge

namespace BunUnipotent.TwoCharts

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor (scheme k M) C} {U₀ U₁ : C.left.Opens} [Nonempty ↑(U₀ ⊓ U₁)]

/-- **A non-trivial line bundle of degree zero on a curve of genus one has no cohomology**: for
the line of a character of a torus bundle each function on the overlap of two charts is a sum of
functions on the charts. -/
theorem exists_eq_add (hC : curveGenus C = 1) (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁)) (hcov : U₀ ⊔ U₁ = ⊤)
    (c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
    (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁) {χ : M}
    (hd : (F.associatedBundle (FDComod.character k χ)).HasLineDegree C.hom 0)
    (hχ : ¬ Nonempty (F.associatedBundle (FDComod.character k χ) ≅
      Scheme.Modules.structureModule C.left)) (a : chartAlg C.hom (U₀ ⊓ U₁)) :
    ∃ (x : chartAlg C.hom U₀) (y : chartAlg C.hom U₁),
      a = (chartAlgRes C.hom inf_le_left).hom x +
        c.point (.ofAdd χ) * (chartAlgRes C.hom inf_le_right).hom y := by
  have := CurveBridge.isIntegral C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : AlgebraicGeometry.IsNoetherian C.left := ⟨⟩
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨d, h⟩ := c.exists_characterDegree h₀ h₁ h₀₁ hcov hc₀ hc₁
  obtain ⟨⟨U, s, hs⟩, hd', -, hq, he⟩ := h χ
  obtain ⟨_, _, -, hd⟩ := hd
  obtain ⟨e₀, e₁, he₀, he₁, ht⟩ := c.exists_frames h₀ h₁ h₀₁ hc₀ hc₁ χ
  have hker := ker_lineDifference_eq_bot C.hom _ hcov he₀ he₁ ht fun s ↦ by
    by_contra hs
    refine hχ (nonempty_iso_structureModule C.hom (fun x ↦ ?_) hs (hd ⊤ s hs))
    exact (show x ∈ U₀ ⊔ U₁ from hcov ▸ trivial).elim
      (fun h ↦ ⟨U₀, h, e₀, isFrame_single_of_isTrivializingSection he₀⟩)
      fun h ↦ ⟨U₁, h, e₁, isFrame_single_of_isTrivializingSection he₁⟩
  have hg : finrank k (Scheme.Modules.cohomologyModule C.hom
      (SheafOfModules.unit C.left.ringCatSheaf) 1) = 1 :=
    (finrank_cohomology_unit_one C.hom).trans hC
  rw [hker, finrank_bot, hg, ← hd' U s hs, hd U s hs] at he
  have hr := Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 (by simpa using he))
  obtain ⟨⟨x, y⟩, h⟩ := LinearMap.range_eq_top.1 hr a
  exact ⟨x, -y, by rw [map_neg, mul_neg]; exact h.symm⟩

end BunUnipotent.TwoCharts
