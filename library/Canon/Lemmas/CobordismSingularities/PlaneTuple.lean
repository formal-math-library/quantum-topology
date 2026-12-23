import Canon.Lemmas.CobordismSingularities.PlaneCones
import Canon.Lemmas.CobordismSingularities.PlaneStratum

/-!
# Bordisms with singularities moved in a plane

A bordism with singularities, moved in the plane of a radial coordinate and a time
(`PlaneChange.lean`), is one again.

## Main results

* `CobordismSingularities.SingularityShape.Tuple.isTuple_planeGraph`: the moved bordism.
-/

open HigherBord

namespace CobordismSingularities

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {e : Fin n}
  {g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ} {t₀ : ℝ} {J : ∀ d, IntSimplex (K d) l}

/-- **A bordism moved in the plane of a radial coordinate and a time.**  The bordism `p` has no
strata of greater codimension than that of the radial coordinate, its times in the direction `e`
are at least `t₀`, and it is a product with cones where the radial coordinates are less than a
constant.  The new cuts in the directions up to `e` are transverse: over them some vector of the
moved bordism has given times in the direction of the cut and the later ones. -/
theorem SingularityShape.Tuple.isTuple_planeGraph (p : X.Tuple m K l) {i : Fin k}
    (hg : IsPlaneChange e g t₀ p.1.1 J) (ht₀ : ∀ j β, ∀ z ∈ p.1.2 j β, t₀ ≤ z.1.1.2.1 e)
    (htop : ∀ j, i.succ < j → ∀ β, p.1.2 j β = ∅)
    (hcones : ∀ (a : Fin k) (j : Fin ((a : ℕ) + 1)), ∃ ε > 0, ∀ β,
      ∀ z : X.Graph (j.castLE (Nat.succ_le_succ a.isLt.le)) l, z.1.1.1 (radialCoord k a) < ε →
        (z ∈ p.1.2 (j.castLE (Nat.succ_le_succ a.isLt.le)) β ↔
          z ∈ X.coneGraph a j (p.1.2 a.succ β)))
    (hcut : ∀ d ≤ e, ∀ (a : Fin (K d + 1)) (j : Fin (k + 1)) (β : Fin m),
      ∀ z : X.Graph j l, z.1.1.2 ∈ boxFamily J →
        planeGraph (radialCoord k i) e g z ∈ p.1.2 j β →
        (J d).a a z.1.1.2.2 ≤ z.1.1.2.1 d → z.1.1.2.1 d ≤ (J d).b a z.1.1.2.2 →
        ∀ w : Fin n → ℝ, ∃ z' : X.Graph j l, planeGraph (radialCoord k i) e g z' ∈ p.1.2 j β ∧
          z'.1.1 = z.1.1 ∧ ∀ d' ≥ d, z'.1.2.2 d' = w d') :
    X.IsTuple J fun j β =>
      {z | z.1.1.2 ∈ boxFamily J ∧ planeGraph (radialCoord k i) e g z ∈ p.1.2 j β} :=
  ⟨fun j => (p.2.strata j).planeGraph hg (ht₀ j) fun d hd a β z => hcut d hd a j β z,
    p.hasCones_planeGraph hg ht₀ htop hcones, p.2.links, p.2.length_le⟩

end CobordismSingularities
