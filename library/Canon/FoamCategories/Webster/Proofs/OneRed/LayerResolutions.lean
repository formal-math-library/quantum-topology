/-
The layers of one red strand have resolutions of every slope that the smaller quotient has.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Inflation
import Canon.FoamCategories.Webster.Proofs.OneRed.Layer

/-!
# Resolutions of the layers

A layer is a tensor product of one red strand with a quiver Hecke algebra, which is split and of
bounded projective dimension on finite-dimensional modules. So its modules have resolutions of the
slope that the quotient of the smaller block has.

## Main results

* `FloerLinks.Webster.OneRed.hasLayerResolutions`
-/

noncomputable section

universe u v

open CategoryTheory GradedModuleCatB

open scoped Classical TensorProduct

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {lam : Fin 1 → I → ℕ} {ν₀ ν₁ : I →₀ ℕ}

/-- **The layers.** -/
theorem hasLayerResolutions [IsNoetherianRing (StendhalAlgebra P lam ν₀)]
    [IsNoetherianRing (KLR.KLRAlgebra P ν₁)] {b₀ b₁ : ℤ} (hb₀0 : 0 ≤ b₀)
    (hb₀ : ∀ i < -b₀, StendhalAlgebra.degreePiece P lam ν₀ i = ⊥) (hb₁0 : 0 ≤ b₁)
    (hb₁ : ∀ i < -b₁, KLR.degreePiece P ν₁ i = ⊥) {s : ℤ} (hs : 0 ≤ s) {d₀ d₁ : ℕ}
    (hd₀ : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (TensorProductAlgebra.ofStendhal P lam ν₀ : StendhalAlgebra P lam ν₀ →+*
        TensorProductAlgebra P lam ν₀)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν₀) (TensorProductAlgebra P lam ν₀))) (d₀ + 1))
    (hd₁ : ∀ Y : GradedModuleCatB (KLR.degreePiece P ν₁),
      isFiniteDimensional k (KLR.degreePiece P ν₁) Y →
        HasProjectiveDimensionLT (ModuleCat.of (KLR.KLRAlgebra P ν₁) Y) (d₁ + 1))
    (hsplit : IsSplit k (KLR.degreePiece P ν₁)) (hA : HasQuotientResolutions P lam ν₀ s) :
    HasLayerResolutions P lam ν₀ ν₁ s := by
  obtain ⟨c, hc⟩ := exists_forall_isResolvable_killed_left hb₀0 hb₀ hs hd₀ hA
  exact ⟨c + b₁ + d₁ * (s + b₁), fun m W hfd hW hlow =>
    exists_forall_isResolvable_killed hb₀ hb₁0 hb₁ hsplit
      (StendhalAlgebra.e P lam '' {w : Triple ν₀ 1 | w.1.getLast? ≠ some none}) hs d₁ hd₁ hc m W hfd
      (by rintro a ⟨w, hw, rfl⟩ x; exact hW w hw x) hlow⟩

end FloerLinks.Webster.OneRed

end
