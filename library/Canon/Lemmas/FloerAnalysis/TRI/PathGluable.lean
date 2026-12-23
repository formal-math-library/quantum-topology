/-
Gluing of a configuration along a path of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyParity
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Gluing at a vertex with a parameter

In the space of pairs of a time and a triangle a configuration at a vertex at the time `τ₀` can be
glued when there is a centre for its disc and, at every late neck length, one pair with time near
`τ₀` that is spliced there with centred disc, and only one (Ozsváth and Szabó, Proposition 8.13).

## Main definitions

* `FloerAnalysis.IsPathVertexGluable`: gluing of one configuration.
-/

open Set Metric

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X]

/-- The configuration of the triangle `U` at the time `τ₀` and the disc `D` at the vertex `k` can
be glued in the space `A` of pairs of a time and a map: there is a centre for the disc, and at
every late time there is one pair with time near `τ₀` spliced there with centred disc, and only
one. -/
def IsPathVertexGluable (A : Set (ℝ × C(closedBall (0 : ℂ) 1, X))) (τ₀ : ℝ) (k : Fin 3)
    (U D : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ Φ : A → ℝ → ℝ,
    GLUB.IsCentre (fun (a : A) s t => a.1.2 (vertexReading k s t))
      (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t)) (fun _ b => b)
      Φ ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a : A, |a.1.1 - τ₀| ≤ ε ∧
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => a.1.2 (vertexReading k s t)) ∧ Φ a T = 0) ∧
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a' : A, |a.1.1 - τ₀| ≤ ε → |a'.1.1 - τ₀| ≤ ε →
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => a.1.2 (vertexReading k s t)) → Φ a T = 0 →
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => a'.1.2 (vertexReading k s t)) → Φ a' T = 0 → a = a'

end FloerAnalysis

end
