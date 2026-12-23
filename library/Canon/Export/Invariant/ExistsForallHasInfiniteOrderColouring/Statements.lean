import Canon.QuantumRep.Basic
import Canon.Surface.Basic
import Canon.Surface.NielsenThurston
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Pseudo-Anosov classes of the four-punctured sphere have infinite order
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

/-- For a pseudo-Anosov mapping class `φ` of the sphere with four marked points there is `r₀` such
that at every `r ≥ r₀` and every `A` with `A ^ 4` a primitive `r`-th root of unity, for every finite
set of colours containing an admissible colour of level `r` whose meridian eigenvalue equals that
of the colour `1`, some colouring of the points from the set, preserved by `φ`, gives `φ` an image
of infinite order.

Catalogue: qt-thm-w-export-exists-forall-hasinfiniteordercolouring
Convention: the sphere is oriented; orders are projective. No twist functional at `A` is assumed: it is an auxiliary of the classical proof and exists for every such `A` with `r ≥ 4` (the skein functional of a plane chart at the points), so its omission only strengthens the claim. -/
theorem exists_forall_infiniteOrder_colouring {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : Manifold.Orientation (𝓡 2) M) (hM : Surface.IsOfType M 0 0 0) (P : Finset M)
    (hP : P.card = 4) (φ : Surface.Mod o (P : Set M)) (hφ : Surface.Mod.IsPseudoAnosov φ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A ^ 4) r → ∀ S : Finset ℕ,
      ∀ c ∈ S, c ∈ QuantumRep.colours r →
        QuantumRep.peripheralValue (A : ℂ) c = QuantumRep.peripheralValue (A : ℂ) 1 →
          ∃ (d : M → ℕ) (h : ∀ f : Surface.diffeoGroup o (P : Set M),
              (QuotientGroup.mk f : Surface.Mod o (P : Set M)) = φ →
                ∀ p ∈ (P : Set M), d ((↑f : M ≃ₜ M) p) = d p),
            (∀ p ∈ P, d p ∈ S ∧ d p ∈ QuantumRep.colours r) ∧
              ¬ IsOfFinOrder (QuantumRep.rep o (P : Set M) A 0 d φ h) := by
  sorry

end Export
