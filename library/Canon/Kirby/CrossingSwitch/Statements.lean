/-
A crossing change in front of a zero-framed meridian is a Kirby equivalence: statement.
-/
import Canon.Diagram.Projection
import Canon.Kirby.Moves
import Canon.Knot.IntFramed
import Canon.Knot.MeridianCircle

/-!
# Crossing changes across a zero-framed meridian

In the presence of a zero-framed meridian of one strand, a crossing of that strand can be
switched without leaving the Kirby class.
-/

open scoped Manifold

namespace Kirby

/-- Let `M` be a link of `ℝ³` in general position for the vertical projection (it is projected to
a plane diagram `D`), and let the point with parameter `s` of the component `a` and the different
point with parameter `u` of the component `b` lie over one point of the diagram.  Let `g` be
integer framings of `M`.  Then there are a link `M'` with the same projected curves, again in
general position, with the height of `M` over every other crossing and with the two strands over
this crossing in the opposite vertical order, such that the following holds.  Every framed link
`L` made of `M` framed by `g` and, as last component, a meridian circle of `a` framed by `0` is
Kirby equivalent in `S³` to a framed link `L'` made in the same way of `M'` and framings `g'`,
where `g'` is `g` except possibly at `a` when `a = b`.

Catalogue: qt-thm-w-alias-exists-switch
Convention: Kirby equivalence is read in the 3-sphere, the framed links of ℝ³ being carried there by inverse stereographic projection. -/
theorem exists_crossingSwitch_equivalent {n : ℕ}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PlaneDiagram n}
    (hD : D.IsProjectionOf M) {a b : Fin n} {s u : ℝ} (hsu : D a s = D b u)
    (hne : ¬(a = b ∧ ∃ k : ℤ, s - u = k * (2 * Real.pi))) (g : Fin n → ℤ) :
    ∃ (M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D' : Diagram.PlaneDiagram n),
      D'.IsProjectionOf M' ∧ (∀ k t, D' k t = D k t) ∧
      (∀ k t, D k t ∈ D.crossings → D k t ≠ D a s → M' k t 2 = M k t 2) ∧
      (M' b u 2 - M' a s 2) * (M b u 2 - M a s 2) < 0 ∧
      ∀ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1),
        (∀ (k : Fin n) (t : ℝ), L.toLink k.castSucc t = M k t) →
        M.IsMeridianCircle a (Set.range (L.toLink (Fin.last n))) →
        (∀ k : Fin n, L.framing k.castSucc = g k) → L.framing (Fin.last n) = 0 →
        ∃ (g' : Fin n → ℤ) (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
          (∀ k, ¬(k = a ∧ a = b) → g' k = g k) ∧
          (∀ (k : Fin n) (t : ℝ), L'.toLink k.castSucc t = M' k t) ∧
          M'.IsMeridianCircle a (Set.range (L'.toLink (Fin.last n))) ∧
          (∀ k : Fin n, L'.framing k.castSucc = g' k) ∧ L'.framing (Fin.last n) = 0 ∧
          Equivalent L.toSphere L'.toSphere :=
  sorry

end Kirby
