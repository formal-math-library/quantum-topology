/-
Positivity at connected extended surfaces.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.Positivity
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.Standard
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.Positivity
import Canon.Bridge.Proofs.ReshetikhinTuraev.FillingPositivity

/-!
# Positivity at connected extended surfaces

In a unitary modular category with positive dimensions the phased values of closed classes are
positive on connected fillings of the standard surfaces: these are surgeries on half links, their
doubles are surgeries on doubled links, the weights are differences plus signatures, and the
colouring sums of doubled links are positive.  So they are positive at every connected extended
surface.

## Main results

* `Canon.ExtendedSurface.isPositive_of_connectedSpace`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff ComplexConjugate

universe v u

namespace Canon.ExtendedSurface

open DoubleModel

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [Finite (SimpleClass C)]

/-- The phased values of the doubles of connected fillings of a standard surface form a positive
semidefinite matrix. -/
theorem re_sum_connectedFillings_nonneg (hU : IsUnitary C) (hd : HasPositiveDimensions C) {D : ℝ}
    (hD0 : 0 < D) (hD : (D : ℂ) ^ 2 = sphericalDim ℂ C) {c : ℂ}
    (hc : c = (D : ℂ) / gaussSumInv ℂ C) (hcc : c * conj c = 1)
    {τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ}
    (hτ : ∀ (W : Bordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface) (n : ℤ)
      (M : ClosedOrientedManifold 3) (κ : M.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.carrier),
      IsOrientationPreserving M.orientation W.orientation κ → ∀ x,
        IsMultiplicativeReshetikhinTuraevValue ℂ C (D : ℂ) M x →
          τ ((⟨W, n⟩ : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty).homMk) =
            c ^ n * x)
    (T : ExtendedSurface) (g : ℕ) (hT : T.surface = boundarySurface g) (t : ℕ)
    (X : Fin t → WeightedBordism ExtendedSurface.empty T)
    (hX : ∀ i, ConnectedSpace (X i).bordism.carrier) (z : Fin t → ℂ) :
    0 ≤ (∑ i, ∑ j, z i * conj (z j) * τ ((X i).homMk ≫ dag (X j).homMk)).re := by
  obtain ⟨S, L, hL⟩ := T
  obtain rfl : S = boundarySurface g := hT
  have hP : ∀ i, Nonempty (HalfPresentation (X i).bordism) := fun i =>
    have := hX i
    nonempty_halfPresentation _
  let P := fun i => (hP i).some
  refine re_sum_double_nonneg_of_doubledLink hD0 hD hc hcc hτ X
    (fun p => (X p).reducedWeight (P p).surgery) (fun p => (P p).link)
    (fun p => (P p).isHalfLink) (fun p q => ?_)
    (fun p q => HalfPresentation.weight_comp_reverse hL (X p) (X q) (P p) (P q)) Finset.univ
    (fun w m d hd' hrep => hd.re_sum_colouringSum_doubledLink_nonneg hU _ w (fun p => (P p).link)
      (fun p => (P p).isHalfLink) m d hd' hrep) z
  obtain ⟨N, κ, hκ⟩ :=
    ((X p).bordism.comp (X q).bordism.reverse).exists_closedOrientedManifold_diffeomorph
  exact ⟨N, κ, hκ, _, SpatialFramedLink.isIsotopicUnoriented_refl _,
    (P p).isIntegralSurgery_doubledLink (P q) N κ hκ⟩

/-- **Positivity at connected surfaces.** In a unitary modular category with positive dimensions
the phased values of closed classes are positive at every connected extended surface. -/
theorem isPositive_of_connectedSpace (hU : IsUnitary C) (hd : HasPositiveDimensions C) {D : ℝ}
    (hD0 : 0 < D) (hD : (D : ℂ) ^ 2 = sphericalDim ℂ C) {c : ℂ}
    (hc : c = (D : ℂ) / gaussSumInv ℂ C) (hcc : c * conj c = 1)
    {τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ}
    (hτ : ∀ (W : Bordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface) (n : ℤ)
      (M : ClosedOrientedManifold 3) (κ : M.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.carrier),
      IsOrientationPreserving M.orientation W.orientation κ → ∀ x,
        IsMultiplicativeReshetikhinTuraevValue ℂ C (D : ℂ) M x →
          τ ((⟨W, n⟩ : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty).homMk) =
            c ^ n * x)
    (hcomp : ∀ f g, τ (f ≫ g) = τ f * τ g) (hdag : ∀ f, τ (dag f) = conj (τ f))
    (F : ExtendedSurface) [ConnectedSpace F.surface.carrier] : reversal.IsPositive τ F :=
  isPositive_of_connected hcomp hdag (re_sum_connectedFillings_nonneg hU hd hD0 hD hc hcc hτ) F

end Canon.ExtendedSurface

end
