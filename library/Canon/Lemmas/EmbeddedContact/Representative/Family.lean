/-
Surfaces with the class of a family of surfaces with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.Representative.Basic

/-!
# The class of a family of surfaces

A holomorphic current has components with multiplicities, and its relative class is the sum of the
classes of these, each taken as often as its multiplicity says.  This file has the surfaces that
represent this sum.

## Main definitions

* `EmbeddedContact.HasFamilyClass`: a surface has the class of a family of surfaces.

## Main results

* `EmbeddedContact.hasFamilyClass_const_iff`: families of one surface.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] {K : Type*} [Fintype K]

/-- The class of the surface `u` in `H₂(M, L; ℤ) = H₂(M / L; ℤ)` is the sum of the classes of the
surfaces `v k`, with the multiplicities `d k`. -/
def HasFamilyClass (L : Set M) (u : Parametrisation M) (v : K → Parametrisation M) (d : K → ℕ) :
    Prop :=
  ∃ (_ : IsManifold 𝓘(ℂ) ω u.Domain) (_ : ∀ k, IsManifold 𝓘(ℂ) ω (v k).Domain)
    (f : C(u.Domain, OnePoint ↥Lᶜ)) (g : ∀ k, C((v k).Domain, OnePoint ↥Lᶜ))
    (z : singularChain u.Domain 2) (w : ∀ k, singularChain (v k).Domain 2)
    (c : singularChain (OnePoint ↥Lᶜ) 3),
    ⇑f = collapse L u ∧ (∀ k, ⇑(g k) = collapse L (v k)) ∧
    Manifold.IsFundamentalCycle (complexOrientation u.Domain) z ∧
    (∀ k, Manifold.IsFundamentalCycle (complexOrientation (v k).Domain) (w k)) ∧
    singularChainBoundary (OnePoint ↥Lᶜ) 3 c =
      singularChainTransport f 2 z - ∑ k, d k • singularChainTransport (g k) 2 (w k)

/-- A family of one surface with the multiplicity one has the class of that surface. -/
theorem hasFamilyClass_const_iff {L : Set M} {u v : Parametrisation M} :
    HasFamilyClass L u (fun _ : Unit => v) (fun _ => 1) ↔ HasSameClass L u v := by
  constructor
  · rintro ⟨h1, h2, f, g, z, w, c, hf, hg, hz, hw, hc⟩
    exact ⟨h1, h2 (), f, g (), z, w (), c, hf, hg (), hz, hw (), by simpa using hc⟩
  · rintro ⟨h1, h2, f, g, z, w, c, hf, hg, hz, hw, hc⟩
    exact ⟨h1, fun _ => h2, f, fun _ => g, z, fun _ => w, c, hf, fun _ => hg, hz, fun _ => hw,
      by simpa using hc⟩

end EmbeddedContact
