/-
Locally free sheaves have bases of sections near each point.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.FrameRank

/-!
# Locally free sheaves

A sheaf of modules on a scheme is locally free of rank `n` exactly if each point has an open
neighbourhood `U` on which the sheaf is isomorphic to `𝒪ⁿ`: there are `n` sections over `U` which
form a basis of the sections over every smaller open set.

## Main result

* `AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_iff_exists_basis`
-/

open CategoryTheory AlgebraicGeometry ClassicalLanglands.CurveBridge

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **The locally free sheaves of rank `n`** are those which are isomorphic to `𝒪ⁿ` near each
point. -/
theorem isLocallyFreeOfRank_iff_exists_basis {X : Scheme.{u}} {M : X.Modules} {n : ℕ} :
    IsLocallyFreeOfRank n M ↔ ∀ x : X, ∃ (U : X.Opens) (e : Fin n → Γ(M, U)), x ∈ U ∧
      ∀ (W : X.Opens) (hW : W ≤ U), Function.Bijective fun c : Fin n → Γ(X, W) =>
        ∑ i, c i • M.presheaf.map (homOfLE hW).op (e i) :=
  ⟨fun h x => let ⟨U, hx, e, he⟩ := exists_frame_fin h x; ⟨U, e, hx, he⟩,
    isLocallyFreeOfRank_of_frames⟩

end AlgebraicGeometry.Scheme.Modules
