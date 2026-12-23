/-
Labourie's theorem: statement.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Canon.Surface.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Labourie's theorem

Hitchin representations of the fundamental group of a closed surface are Anosov with respect to
the Borel subgroup.
-/

namespace FockGoncharov

/-- **Labourie's theorem.**  Let `S` be a closed connected orientable surface of genus `g ≥ 2`,
`gens` a finite generating set of its fundamental group and `m ≥ 2`.  Every Hitchin representation
of the fundamental group in `PGL_m(ℝ)` is Anosov with respect to the Borel subgroup: the
logarithms of its singular value gaps grow at least linearly in the word length.

Catalogue: qt-thm-w-labourie-s-theorem-hitchin-representations-are-b
First proved or stated (we believe): Labourie (2006), Anosov flows, surface groups and curves in projective space. -/
theorem hitchinRep_isBorelAnosov {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    (gens : Finset (FundamentalGroup S x₀))
    (hgens : Subgroup.closure (gens : Set (FundamentalGroup S x₀)) = ⊤)
    {m : ℕ} (hm : 2 ≤ m) (ρ : FundamentalGroup S x₀ →* RealPGL m) (hρ : IsHitchinRep ρ) :
    IsBorelAnosov (gens : Set (FundamentalGroup S x₀)) ρ :=
  sorry

end FockGoncharov
