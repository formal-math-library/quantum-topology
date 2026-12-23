import Canon.Lemmas.DerivedGeometry.CotangentSpace.PathInvariance
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.ComponentEquivalence
import Canon.Lemmas.FurtherNotions.AffineLine.Line
import Canon.Lemmas.FurtherNotions.AffineLine.PolynomialPoints

/-!
# Cotangent spaces of affine prestacks

Equivalent prestacks have the same cotangent spaces.  So those of a prestack with an initial point
are those of the spectrum of its algebra.  The affine line is such a prestack.

## Main results

* `ComplementaryLemmas.DeformationTheory.isCotangentSpace_of_isWeakEquivalence`
* `ComplementaryLemmas.DeformationTheory.exists_isCotangentSpace_of_spec`
* `ComplementaryLemmas.DeformationTheory.exists_isStronglyInitial_affineLine`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral
  MainEquivalence
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open DerivedGeometry.Prestack (IsCotangentSpace)

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y Z : Prestack k}

/-- **Equivalent prestacks** have the same cotangent spaces. -/
theorem isCotangentSpace_of_isWeakEquivalence (f : Y.obj ⟶ Z.obj)
    (hf : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap f s)) {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = pointVertex K) {L : ChainComplex (ModuleCat.{u} K) ℤ}
    (h : IsCotangentSpace K Z (f.left.app _ σ) L) : IsCotangentSpace K Y σ L := by
  have l := leftFibrations_deformationsOver hσ
  obtain ⟨hσ', hLp, hLb, e, he⟩ := h
  exact ⟨hσ, hLp, hLb, _, (isEquivalenceOver_of_isWeakEquivalence_fibres l
    (leftFibrations_deformationsOver hσ') (deformationsMap (K := K) f rfl)
    (isWeakEquivalence_deformationsMap f hf hσ rfl)).comp he
      (leftFibrations.isCoCartesianFibration l)⟩

/-- The cotangent spaces of an affine prestack are those of the spectrum of its algebra. -/
theorem exists_isCotangentSpace_of_spec {y : Y.points _⦋0⦌} (hy : IsStronglyInitial y)
    {σ : (Prestack.Spec (Y.proj.app _ y)).points _⦋0⦌}
    (hσ : (Prestack.Spec (Y.proj.app _ y)).proj.app _ σ = pointVertex K) :
    ∃ τ : Y.points _⦋0⦌, Y.proj.app _ τ = pointVertex K ∧
      ∀ L, IsCotangentSpace K Y τ L → IsCotangentSpace K (Prestack.Spec (Y.proj.app _ y)) σ L := by
  have := animatedAlgebras.quasicategory k
  have hA := HomInitial.isStronglyInitial_identity (Y.proj.app _ y)
  obtain ⟨f, hf, hfy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Prestack.Spec (Y.proj.app _ y)).proj hA y (Prestack.Spec.proj_identityPoint _).symm
  let F : (Prestack.Spec (Y.proj.app _ y)).obj ⟶ Y.obj := Over.homMk f hf
  exact ⟨f.app _ σ, proj_app_map (a := F) rfl hσ, fun L hL =>
    isCotangentSpace_of_isWeakEquivalence F
      (LineBundleMaps.isWeakEquivalence_overFibreMap_of_isStronglyInitial
        (Prestack.Spec _).property Y.property F hA (hfy.symm ▸ hy)) hσ hL⟩

variable (k) in
/-- The affine line is affine. -/
theorem exists_isStronglyInitial_affineLine :
    ∃ y : (FurtherNotions.affineLine k).points _⦋0⦌, IsStronglyInitial y :=
  let ⟨_, hf⟩ := FurtherNotions.exists_isEquivalence_spec_polynomials
    (FurtherNotions.affineLine.isPullback k)
  ⟨_, hf.isStronglyInitial_app (HomInitial.isStronglyInitial_identity _)⟩

end ComplementaryLemmas.DeformationTheory

end
