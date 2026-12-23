import Canon.ToricCode.RandomBond.Magnetisation

/-!
# Winding domain walls and the magnetisation: statement
-/

namespace ComparisonTheorems.RandomBond

open Filter

/-- For every `0 < p < 1`, the random-bond Ising model on the Nishimori line is ordered at `p`, in
the sense that the free energy of the cheapest domain wall around the torus exceeds every bound with
probability tending to `1`, if and only if it is in its ferromagnetic phase: the lower limit of the
mean squared magnetisation per site, as the size `L ≥ 2` of the torus (written `n + 2`) grows, is
positive.

Catalogue: qt-thm-w-std-bridge-1-21-is-nishimori-ordered -/
theorem isNishimoriOrdered_iff_liminf_meanSquaredMagnetisation_pos (p : ℝ) (h₀ : 0 < p)
    (h₁ : p < 1) :
    ToricCode.IsNishimoriOrdered p ↔
      0 < liminf (fun n : ℕ =>
        meanSquaredMagnetisation (n + 2) (ToricCode.nishimoriCoupling p) p) atTop :=
  sorry

end ComparisonTheorems.RandomBond
