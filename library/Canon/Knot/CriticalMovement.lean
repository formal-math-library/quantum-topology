/-
Movements of a critical point of a knot: isotopies that change the knot only near one critical
point of the height and create no critical points, after Chmutov, Duzhin and Mostovoy,
Introduction to Vassiliev knot invariants, §8.6.
-/
import Canon.Knot.Morse

/-!
# Movements of a critical point

The height on a knot of `ℝ³ = ℂ × ℝ` is the real coordinate `t`.  A movement of a critical point
`C` of the height on a knot `K` is an isotopy of `K` that changes the knot only inside a small
neighbourhood of `C`, outside of which it is the identity, and creates no new critical points.
The neighbourhood is small in that it is compact, meets the knot in one arc, and holds no
critical point of the knot but `C`.

## Main definition

* `Knot.Link.IsCriticalPointMovement K C F`: the family of knots `F` is a movement of the
  critical point `C` of the knot `K`.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace Link

/-- The family `F` of knots of `ℝ³` is a movement of the critical point `C` of the knot `K`.
Here `C` is a point of `K` at which the derivative of the height along `K` vanishes, and `F` is an
isotopy of `K`: a family of knots `F u`, jointly smooth in the time `u` and the parameter of the
circle, with `F 0 = K`.  The isotopy is the identity outside a small neighbourhood of `C` and
creates no critical points: there is a compact neighbourhood `N` of `C`, meeting `K` in one arc
`K [a, b]` only, such that at every time `u` of `[0, 1]` each point of `K` outside `N` is where
it was, `F u 0 s = K 0 s`, each point of `K` inside `N` is still inside `N`, so that outside `N`
the knot `F u` is the knot `K`, and at most one point of `F u` inside `N` is a critical point of
the height on `F u`.

See more: cdm-vassiliev-book p.240
See more: cdm-vassiliev-book p.240
Convention: knots are parametrized knots of `ℝ³`, the height is the third coordinate, and an isotopy is a smooth family of knots over the real line that runs from time `0` to time `1`, as in `Knot.Link.IsotopicB`; the knot at time `1` is the result of the movement. The neighbourhood is small in this sense: it is compact, the part of `K` inside it is one arc and no more, and it holds no critical point of `K` but `C`, which is the last condition at time `0`. -/
def IsCriticalPointMovement
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (C : EuclideanSpace ℝ (Fin 3))
    (F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  (∃ s, K 0 s = C ∧ deriv (K.height 0) s = 0) ∧
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ => F p.1 i p.2) ∧
    F 0 = K ∧
    ∃ N : Set (EuclideanSpace ℝ (Fin 3)), IsCompact N ∧ N ∈ 𝓝 C ∧
      (∃ a b : ℝ, N ∩ Set.range (K 0) = K 0 '' Set.Icc a b) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (∀ s, K 0 s ∉ N → F u 0 s = K 0 s) ∧ (∀ s, K 0 s ∈ N → F u 0 s ∈ N) ∧
          ∀ s s', F u 0 s ∈ N → F u 0 s' ∈ N → deriv ((F u).height 0) s = 0 →
            deriv ((F u).height 0) s' = 0 → F u 0 s = F u 0 s'

end Link

end Knot
