import Canon.ChernSimons.UnitaryPlumbing
import Canon.GPPV.BlowUp
import Canon.GukovManolescu.PlumbedComplement
import Canon.Knot.Framing
import Canon.Manifold3.HomologySphere
import Canon.FurtherTheorems.PlumbedSurgery

/-!
# Dehn surgery on plumbed knots: statement

The q-series of the surgeries on a plumbed knot in an integral homology sphere are Laplace
transforms of the two-variable series of the knot.
-/

open scoped Manifold ContDiff

open GukovManolescu

namespace FurtherTheorems.PlumbedSurgery

/-- **The Dehn surgery formula for plumbed knots** (Gukov–Manolescu).  Let `Y` be the complement of
a knot `K` in an integral homology sphere `M`, both given by plumbings: `M` is the plumbed manifold
of a negative definite tree `Γ`, and `K` is the knot of one more vertex, a leaf at `v`, of the
weight `m` at which its graph longitude, the parallel of the tube `U`, is the Seifert longitude.
Let `N` be the `p/r` surgery on `K`, where `p ≠ 0` and `r ≥ 1` are coprime, and let the chain `w`
expand `p/r + m`.  Then `Γ` with the chain `w` at `v` is a plumbing tree of `N`.  If it is weakly
negative definite, then there are a sign `ε` and a rational number `d` such that for every spinᶜ
structure `a` of `N` the Laplace transform `L^{(a)}_{p/r}` of `(x^{1/(2r)} - x^{-1/(2r)}) F_K(x, q)`
is well defined and `Ẑ_a(N)` is `ε q^d` times it.  Here `F_K` is the two-variable series of `K`, and
the transform is taken at the number of `a` in `ℤ + (r + 1)/2` modulo `p`.  The invariant `Ẑ_a(N)`
is the series of this tree of `N`, and of every negative definite tree that blow-ups and blow-downs
join to it.

The lens space that is the `5` surgery on the positive trefoil has a negative definite tree, but the
transform is not defined, see `FurtherTheorems.PlumbedSurgery.Tests.not_isLaplaceDefined_trefoil`.

Catalogue: qt-thm-w-part-gukov-manolescu-fk-2
See more: gukov-manolescu-two-variable-series p.4; gukov-manolescu-two-variable-series p.42
Convention: the weakly negative definite plumbing of `N` has to be the one of the source, the chain glued to the tree of `Y` (p. 32). If `N` only has another one, the claim, as we formalise it, fails in Lean: `5` surgery on the positive trefoil is a lens space, but the transform diverges. The distinguished vertex is a leaf (p. 36). -/
theorem exists_zhatCoeff_eq_laplaceCoeff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {K : Knot.Link (𝓡 3) M 1} (U : Knot.Tube K) (hU : U.IsZeroFramed)
    {s : ℕ} (Γ : Plumbing.Graph s) (hΓ : Γ.IsNegativeDefinite) (v : Fin s) (m : ℤ)
    (hK : FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (p : ℤ) (r : ℕ) (hp : p ≠ 0) (hr : 0 < r) (hpr : IsCoprime p (r : ℤ))
    (hN : Manifold3.IsOrientedDehnSurgery o U (fun _ => p) (fun _ => (r : ℤ)) oN)
    {n : ℕ} (w : Fin (n + 1) → ℤ)
    (hw : ChernSimons.IsSurgeryChain (p + r * m) r (List.ofFn w)) :
    (∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (n + 1)))
        (V : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
        (Γ.attachChain v w).IsPlumbingPresentation V oN φ) ∧
      ((Γ.attachChain v w).IsWeaklyNegativeDefinite →
        ∃ (ε : ℤˣ) (d : ℚ), ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
          IsLaplaceDefined p r (surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a)
            (surgerySeries r (knotSeries (Γ.attachChain v ![m]) (Fin.last s))) ∧
          (∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
            laplaceCoeff p r (surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a)
              (surgerySeries r (knotSeries (Γ.attachChain v ![m]) (Fin.last s))) (e - d)) ∧
          ∀ (t : ℕ) (Δ : Plumbing.Graph t) (b : Fin t → ℤ),
            Plumbing.BlowUpEquivalent (Γ.attachChain v w) a Δ b →
              ∀ e : ℚ, Δ.zhatCoeff b e = (Γ.attachChain v w).zhatCoeff a e) :=
  sorry

end FurtherTheorems.PlumbedSurgery
