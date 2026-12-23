/-
Convolutions of bounded coherent kernels between the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.PushforwardCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.TensorRegular
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorCoherent

/-!
# Fourier–Mukai transforms and convolutions of bounded coherent kernels

The rings of the intersections of stack charts of `Y_n` are principal localisations of polynomial
rings in `n` variables, so pullbacks and tensor products on products of these varieties keep
bounded coherent cohomology, and so do Fourier–Mukai transforms and convolutions.

## Main results

* `CautisKamnitzer.isPolynomialLocalization_chartDiagram`
* `CautisKamnitzer.isBoundedCoherent_fourierMukai`
* `CautisKamnitzer.isBoundedCoherent_convolution`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

/-- An intersection of stack charts of `Y_n` is a principal open of an affine space. -/
theorem isPolynomialLocalization_chartDiagram {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
    (U : ChartSet n) :
    Algebra.IsPolynomialLocalization ℂ ((chartDiagram hn d w).ring U) n :=
  isPolynomialLocalization_of_isUniversalFor
    (Finset.mem_image_of_mem (wordFrame hn) U.2.choose_spec) (isUniversalFor_chartChain hn U)

variable {N b : ℕ} (hb : b ≤ N) [LinearOrder (Fin b → Fin 2)] (d : ℤ) (w : Fin 2 → ℤ)
  {P R : Type} [Preorder P] [Preorder R] {X : GradedRingDiagram P} {Z : GradedRingDiagram R}
  [IsLocalizing X] [IsLocalizing Z]

/-- **Fourier–Mukai transforms of bounded coherent kernels keep bounded coherent objects.** -/
theorem isBoundedCoherent_fourierMukai {m : ℕ}
    (hZ : ∀ U, Algebra.IsPolynomialLocalization ℂ (Z.ring U) m)
    {K : DerivedCategory ((chartDiagram hb d w).prod Z).Modules}
    (hK : isBoundedCoherent ((chartDiagram hb d w).prod Z) K)
    {A : DerivedCategory (chartDiagram hb d w).Modules}
    (hA : isBoundedCoherent (chartDiagram hb d w) A) :
    isBoundedCoherent Z (((fourierMukai (chartDiagram hb d w) Z).obj K).obj A) :=
  isBoundedCoherent_derivedPushforwardSnd hb d w Z
    (isBoundedCoherent_derivedTensor
      (isPolynomialLocalization_prod (isPolynomialLocalization_chartDiagram hb d w) hZ)
      (isBoundedCoherent_derivedPullback_of_isPolynomialLocalization _
        (isPolynomialLocalization_chartDiagram hb d w) hA)
      hK)

/-- **Convolutions of bounded coherent kernels are bounded coherent.** -/
theorem isBoundedCoherent_convolution {k m : ℕ}
    (hX : ∀ U, Algebra.IsPolynomialLocalization ℂ (X.ring U) k)
    (hZ : ∀ U, Algebra.IsPolynomialLocalization ℂ (Z.ring U) m)
    {K : DerivedCategory ((chartDiagram hb d w).prod Z).Modules}
    (hK : isBoundedCoherent ((chartDiagram hb d w).prod Z) K)
    {L : DerivedCategory (X.prod (chartDiagram hb d w)).Modules}
    (hL : isBoundedCoherent (X.prod (chartDiagram hb d w)) L) :
    isBoundedCoherent (X.prod Z)
      (((convolution X (chartDiagram hb d w) Z).obj K).obj L) :=
  isBoundedCoherent_derivedPushforwardSnd hb d w (X.prod Z)
    (isBoundedCoherent_derivedTensor
      (isPolynomialLocalization_prod (isPolynomialLocalization_chartDiagram hb d w)
        (isPolynomialLocalization_prod hX hZ))
      (isBoundedCoherent_derivedPullback_of_isPolynomialLocalization _
        (isPolynomialLocalization_prod hX (isPolynomialLocalization_chartDiagram hb d w)) hL)
      (isBoundedCoherent_derivedPullback_of_isPolynomialLocalization _
        (isPolynomialLocalization_prod (isPolynomialLocalization_chartDiagram hb d w) hZ) hK))

end CautisKamnitzer
