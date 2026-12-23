import Canon.Agreement.Mostow.HalfSpace
import Canon.Agreement.Mostow.QuasiConformal
import Canon.Agreement.Mostow.IsometryTopology
import Canon.Agreement.Mostow.FiniteCovolume

/-!
# Mostow's theorem on quasi-conformal equivariant maps
-/

namespace RefAgreement.Mostow

/-- Mostow's main theorem: in dimension above two, an isomorphism of discrete subgroups of finite
covolume of the isometry group of hyperbolic space that some quasi-conformal homeomorphism
intertwines is the restriction of an inner automorphism.

Catalogue: qt-thm-w-ref-add-maintheorem -/
theorem mainTheorem (n : ℕ) (hn : 2 < n) (Γ Γ' : Subgroup (HalfSpace n ≃ᵢ HalfSpace n))
    (hΓd : letI := isometryTopology (HalfSpace n); DiscreteTopology Γ)
    (hΓ'd : letI := isometryTopology (HalfSpace n); DiscreteTopology Γ')
    (hΓ : letI := isometryTopology (HalfSpace n); HasFiniteCovolume Γ)
    (hΓ' : letI := isometryTopology (HalfSpace n); HasFiniteCovolume Γ')
    (θ : Γ ≃* Γ') (φ : HalfSpace n ≃ₜ HalfSpace n) (hφ : IsQuasiConformal φ)
    (hequiv : ∀ (γ : Γ) (x : HalfSpace n),
      φ ((γ : HalfSpace n ≃ᵢ HalfSpace n) x) = (θ γ : HalfSpace n ≃ᵢ HalfSpace n) (φ x)) :
    ∃ ψ : HalfSpace n ≃ᵢ HalfSpace n, ∀ γ : Γ,
      (θ γ : HalfSpace n ≃ᵢ HalfSpace n) = ψ * γ * ψ⁻¹ := sorry

end RefAgreement.Mostow
