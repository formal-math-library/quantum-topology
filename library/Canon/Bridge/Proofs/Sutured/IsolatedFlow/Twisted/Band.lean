/-
A band that carries zeros of a field, and the gates through which their discs leave it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic

/-!
# Bands and their gates

Next to a sheet the field between the edges of a cut is a product, and the zeros outside the cut
are in a band about the sheet.  Whatever the field does off the band, the orbits of their discs
that have not yet left it stay off its edge except at given curves, the gates.  With the rule that
between the edges no orbit leaves the band and comes back, this is all that the transversality of
the twisted flow reads off the band.

## Main definitions

* `Canon.Sutured.IsBandFlow`, `Canon.Sutured.IsGatedBand`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The discs of the zeros `pl`, `ph` of the field `Z` with flow `φ` in the band `K`: as long as
they have been in it on the side of their zeros they meet its edge only in the gates `up`, `dn`,
and those that meet along an orbit inside it cross there. -/
structure IsBandFlow (h : N → ℝ) (K : Set N) (Z : N → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ → N → N) {ι κ : Type} (pl ph : ι → N) (up dn : κ → ℝ → N) (uk dk : κ → ι)
    (J : Set ℝ) : Prop where
  /-- An orbit out of a zero of index one that has stayed in the band meets its edge at an upper
  gate. -/
  low_gate : ∀ k, ∀ x ∈ unstableIn h Z (pl k), (∀ t ≤ (0 : ℝ), φ t x ∈ K) → x ∈ frontier K →
    ∃ l, ∃ u ∈ J, x = up l u
  /-- An orbit into a zero of index two that stays in the band meets its edge at a lower gate. -/
  high_gate : ∀ k, ∀ x ∈ stableIn h Z (ph k), (∀ t, (0 : ℝ) ≤ t → φ t x ∈ K) → x ∈ frontier K →
    ∃ l, ∃ u ∈ J, x = dn l u
  /-- An upper gate is on the disc out of its zero. -/
  up_mem : ∀ l, ∀ u ∈ J, 0 < h (up l u) → up l u ∈ unstableIn h Z (pl (uk l))
  /-- A lower gate is on the disc into its zero. -/
  dn_mem : ∀ l, ∀ u ∈ J, 0 < h (dn l u) → dn l u ∈ stableIn h Z (ph (dk l))
  /-- The disc into a zero of index one is in the band. -/
  stable_low : ∀ k, stableIn h Z (pl k) ⊆ K
  /-- The disc out of a zero of index two is in the band. -/
  unstable_high : ∀ k, unstableIn h Z (ph k) ⊆ K
  low_low : ∀ a b, a ≠ b → Disjoint (unstableIn h Z (pl a)) (stableIn h Z (pl b))
  high_high : ∀ a b, a ≠ b → Disjoint (unstableIn h Z (ph a)) (stableIn h Z (ph b))
  /-- At a point of an orbit inside the band between two of the zeros, in the zero set of a
  function with rate, one disc lies in a line of a chart and the other contains a second one. -/
  crossing : ∀ a b, ∀ p ∈ unstableIn h Z (pl a) ∩ stableIn h Z (ph b), (∀ t, φ t p ∈ K) →
    ∃ (f : N → ℝ) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))),
      rateAlong Z f p ≠ 0 ∧ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N ∧ p ∈ c.source ∧ c p = 0 ∧
      ∀ z ∈ c.source, c z 0 = f z ∧ (f z = 0 → (z ∈ unstableIn h Z (pl a) → c z 1 = 0) ∧
        (c z 2 = 0 → z ∈ stableIn h Z (ph b)))

/-- A band of the side about the zeros `pl`, `ph`, with compact gates, in which every field equal
to `Z` on it has the discs of a band flow. -/
structure IsGatedBand (h s : N → ℝ) (K : Set N) (Z : N → EuclideanSpace ℝ (Fin 3))
    {ι κ : Type} (pl ph : ι → N) (up dn : κ → ℝ → N) (uk dk : κ → ι) (J : Set ℝ) : Prop where
  isClosed : IsClosed K
  side : ∀ x ∈ K, 0 ≤ h x
  zeros_mem : ∀ k, pl k ∈ interior K ∧ ph k ∈ interior K
  isCompact_times : IsCompact J
  contMDiff_up : ∀ l, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (up l)
  contMDiff_dn : ∀ l, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (dn l)
  gates_mem : ∀ l, ∀ u ∈ J, up l u ∈ K ∧ dn l u ∈ K
  /-- In the open side a gate is inside its curve. -/
  gates_nhds : ∀ l, ∀ u ∈ J, (0 < h (up l u) → J ∈ nhds u) ∧ (0 < h (dn l u) → J ∈ nhds u)
  /-- At the edge of the side the upper gates are where orbits leave, the lower where they
  enter. -/
  rim : ∀ l, ∀ u ∈ J, (h (up l u) = 0 → 0 ≤ s (up l u)) ∧ (h (dn l u) = 0 → s (dn l u) ≤ 0)
  discs : ∀ (Z' : N → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → N → N),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 3) N)) →
      IsFlowOf φ Z' → (∀ x ∈ K, Z' x = Z x) →
        IsBandFlow h K Z' φ pl ph up dn uk dk J

/-- A field equal on the band has the same gated band. -/
theorem IsGatedBand.congr {h s : N → ℝ} {K : Set N} {Z Z' : N → EuclideanSpace ℝ (Fin 3)}
    {ι κ : Type} {pl ph : ι → N} {up dn : κ → ℝ → N} {uk dk : κ → ι} {J : Set ℝ}
    (hK : IsGatedBand h s K Z pl ph up dn uk dk J) (heq : ∀ x ∈ K, Z' x = Z x) :
    IsGatedBand h s K Z' pl ph up dn uk dk J :=
  { hK with discs := fun Y φ hY hφ he => hK.discs Y φ hY hφ fun x hx =>
      (he x hx).trans (heq x hx) }

end Canon.Sutured

end
