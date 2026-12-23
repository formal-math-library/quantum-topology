/-
The resolutions of the layers in finite type.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.LayerResolutions
import Canon.FoamCategories.Webster.Proofs.OneRed.Noetherian
import Canon.FoamCategories.Webster.Proofs.OneRed.RightFactor

/-!
# Resolutions of the layers in finite type

In finite type the quiver Hecke factor of a layer is Noetherian, split and of bounded projective
dimension on finite-dimensional modules, so the layers have resolutions of the slope of the
quotient of the smaller block once this has finite projective dimension.

## Main results

* `FloerLinks.Webster.OneRed.hasLayerResolutions_of_isFiniteType`
-/

noncomputable section

universe u v

open CategoryTheory

open scoped Classical

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal

variable {I : Type u} {k : Type v} [Field k]

/-- **The layers in finite type.** -/
theorem hasLayerResolutions_of_isFiniteType [Fintype I] {C : QuantumGroup.CartanDatum I}
    {Q : I → I → MvPolynomial (Fin 2) k} (hC : C.IsFiniteType)
    (hQ : _root_.KLR.IsParameterPolynomials C Q) {lam : Fin 1 → I → ℕ} {ν₀ ν₁ : I →₀ ℕ} {s : ℤ}
    (hs : 0 ≤ s)
    (hd : ∃ d, HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (TensorProductAlgebra.ofStendhal hQ.toOther lam ν₀ : StendhalAlgebra hQ.toOther lam ν₀ →+*
        TensorProductAlgebra hQ.toOther lam ν₀)).obj
      (ModuleCat.of (TensorProductAlgebra hQ.toOther lam ν₀)
        (TensorProductAlgebra hQ.toOther lam ν₀))) (d + 1))
    (hA : HasQuotientResolutions hQ.toOther lam ν₀ s) :
    HasLayerResolutions hQ.toOther lam ν₀ ν₁ s := by
  have := isNoetherianRing_stendhal hQ.toOther lam ν₀
  have := isNoetherianRing_klr hQ.toOther ν₁
  obtain ⟨b₀, hb₀0, hb₀⟩ := exists_degreePiece_bound hQ.toOther lam ν₀
  obtain ⟨b₁, hb₁0, hb₁⟩ := exists_klrDegree_bound hQ.toOther ν₁
  obtain ⟨d, hd⟩ := hd
  obtain ⟨d₁, hd₁⟩ := exists_hasProjectiveDimensionLT_klr hC hQ ν₁
  exact hasLayerResolutions hb₀0 hb₀ hb₁0 hb₁ hs hd hd₁ (isSplit_klrDegree hQ ν₁) hA

end FloerLinks.Webster.OneRed

end
