import Canon.Lemmas.EtaleDuality.BidualitySmooth
import Canon.Lemmas.EtaleDuality.DualShriek

/-!
# Direct images from open subschemes of smooth schemes

Let `κ` be a finite field of characteristic `ℓ`, and `k` an algebraically closed field in which `ℓ`
is invertible. On a smooth noetherian scheme over `k` the derived direct image of a constructible
complex of étale sheaves of vector spaces over `κ` on an open subscheme is constructible, because it
is the dual of the extension by zero of the dual of the complex.

## Main results

* `EtaleDuality.EtaleComplex.IsConstructible.push_of_smooth`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]

include hℓ

/-- **Finiteness of direct images**: the derived direct image of a constructible complex on an open
subscheme of a smooth noetherian scheme over an algebraically closed field is constructible. -/
theorem EtaleComplex.IsConstructible.push_of_smooth {U X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (.of k)) [Smooth s] (j : U ⟶ X) [IsOpenImmersion j] {K : EtaleComplex κ U}
    (hK : K.IsConstructible) : ((EtaleComplex.push κ j).obj K).IsConstructible := by
  have : IsNoetherian U := isNoetherian_of_isOpenImmersion j
  have h := isReflexive_of_smooth hℓ (j ≫ s) hK
  obtain ⟨L, hL, ⟨e⟩⟩ := h.1.2
  have := isIso_of_isReflexive h
  obtain ⟨e'⟩ := nonempty_push_iso_dual_shriek j (K := L) (L := K)
    (asIso ((toBidual κ U).app (Plus.ι.obj K)) ≪≫ (dual κ U).mapIso e.op)
  exact isConstructible_ι_iff.1 (isConstructible.prop_of_iso e'.symm
    (isReflexive_of_smooth hℓ s (hL.shriek j)).1.2)

end EtaleDuality
