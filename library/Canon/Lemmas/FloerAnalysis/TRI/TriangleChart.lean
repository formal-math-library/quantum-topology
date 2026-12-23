/-
Chart families along the punctured strip of a triangle.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.TRI.CornerMap
import Canon.Lemmas.FloerAnalysis.TRI.Substitution

/-!
# Charts along a triangle

The triangle is the strip without the origin, with the ends `t → -∞` at `x`, `t → +∞` at `v` and,
in the coordinate `cornerMap 0`, `t → -∞` at `y`.  A chart family along it is a family of inverse
charts `Φ (p, ξ)` that depends only on the abscissa of the end coordinate deep in each end, has
the zero section at the vertices there, and in which the three tori are the real vectors on the
three edges.  In it a triangle near the reference is a section with small values.

## Main definitions

* `FloerAnalysis.triangleStrip`: the closed strip without the origin.
* `FloerAnalysis.IsTriangleChart`: the hypotheses on a chart family.
* `FloerAnalysis.IsTriangleSection`: the triangle `u` is the section `ξ` of the family.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The closed strip without the origin. -/
def triangleStrip : Set (ℝ × ℝ) :=
  strip \ {0}

/-- The coordinate at the puncture of a point of the strip. -/
def cornerCoord (p : ℝ × ℝ) : ℝ × ℝ :=
  holoMap (cornerMap 0) p

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The hypotheses on a chart family `Φ` with inverse `Ψ` along a triangle with vertices `x`, `y`,
`v`: on the open sets `V` and `W` it is smooth with invertible fibre derivative and smooth
inverse; `V` contains the ball of radius `ρ` over the punctured strip; beyond `R` in each of the
three end coordinates only their abscissa matters and the zero section is the vertex; on the
edges `Tα` at `s = 1`, `Tβ` at `s = 0`, `t < 0` and `Tγ` at `s = 0`, `0 < t` are exactly the real
vectors. -/
structure IsTriangleChart (Tα Tβ Tγ : Set X) (x y v : X) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X))
    (ρ R : ℝ) : Prop where
  radius_pos : 0 < ρ
  time_nonneg : 0 ≤ R
  isOpen_source : IsOpen V
  isOpen_target : IsOpen W
  subset_source : triangleStrip ×ˢ ball 0 ρ ⊆ V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V
  isInvertible : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible
  contMDiffOn_inverse :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W
  left_inv : ∀ q ∈ V, (q.1, Φ q) ∈ W ∧ Ψ (q.1, Φ q) = q.2
  right_inv : ∀ q ∈ W, (q.1, Ψ q) ∈ V ∧ Φ (q.1, Ψ q) = q.2
  static_pos : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < q.1.2 → R < t →
    ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)
  static_neg : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → q.1.2 < -R → t < -R →
    ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)
  static_corner : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (p : ℝ × ℝ), q ∈ V → q.1 ∈ triangleStrip →
    p ∈ triangleStrip → (cornerCoord q.1).2 < -R → (cornerCoord p).2 < -R →
    (cornerCoord q.1).1 = (cornerCoord p).1 → (p, q.2) ∈ V ∧ Φ q = Φ (p, q.2)
  zero_pos : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < p.2 → Φ (p, 0) = v
  zero_neg : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → p.2 < -R → Φ (p, 0) = x
  zero_corner : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -R → Φ (p, 0) = y
  edge_one : ∀ t : ℝ, ∀ ξ ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((1, t), ξ) ∈ Tα ↔ ξ ∈ realVectors d
  edge_lower : ∀ t < (0 : ℝ), ∀ ξ ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((0, t), ξ) ∈ Tβ ↔ ξ ∈ realVectors d
  edge_upper : ∀ t : ℝ, 0 < t → ∀ ξ ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((0, t), ξ) ∈ Tγ ↔ ξ ∈ realVectors d

/-- The triangle `u` is the section `ξ` of the chart family: the values of `ξ` stay in a ball of
radius less than `ρ`, and on the punctured strip `u` is their image. -/
def IsTriangleSection (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ : ℝ) (ξ : ℝ × ℝ → Fin d → ℂ)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  (∃ r < ρ, ∀ p ∈ triangleStrip, ‖ξ p‖ ≤ r) ∧
    ∀ p ∈ triangleStrip, stripForm u p = Φ (p, ξ p)

namespace IsTriangleChart

variable {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

/-- The zero section lies in the domain. -/
theorem zero_mem (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) : (p, (0 : Fin d → ℂ)) ∈ V :=
  h.subset_source ⟨hp, mem_ball_self h.radius_pos⟩

/-- Beyond `R` the inverse chart does not depend on the time. -/
theorem inverse_static_pos (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {s t t' : ℝ} {z : X}
    (hz : ((s, t), z) ∈ W) (ht : R < t) (ht' : R < t') :
    ((s, t'), z) ∈ W ∧ Ψ ((s, t'), z) = Ψ ((s, t), z) := by
  obtain ⟨hV, hΦ⟩ := h.right_inv _ hz
  obtain ⟨hV', hΦ'⟩ := h.static_pos ((s, t), Ψ ((s, t), z)) t' hV ht ht'
  have key := h.left_inv _ hV'
  rwa [← hΦ', hΦ] at key

/-- Below `-R` the inverse chart does not depend on the time. -/
theorem inverse_static_neg (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {s t t' : ℝ} {z : X}
    (hz : ((s, t), z) ∈ W) (ht : t < -R) (ht' : t' < -R) :
    ((s, t'), z) ∈ W ∧ Ψ ((s, t'), z) = Ψ ((s, t), z) := by
  obtain ⟨hV, hΦ⟩ := h.right_inv _ hz
  obtain ⟨hV', hΦ'⟩ := h.static_neg ((s, t), Ψ ((s, t), z)) t' hV ht ht'
  have key := h.left_inv _ hV'
  rwa [← hΦ', hΦ] at key

/-- Deep in the end at the puncture the inverse chart depends only on the abscissa there. -/
theorem inverse_static_corner (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {p p' : ℝ × ℝ}
    {z : X} (hz : (p, z) ∈ W) (hp : p ∈ triangleStrip) (hp' : p' ∈ triangleStrip)
    (ht : (cornerCoord p).2 < -R) (ht' : (cornerCoord p').2 < -R)
    (hs : (cornerCoord p).1 = (cornerCoord p').1) :
    (p', z) ∈ W ∧ Ψ (p', z) = Ψ (p, z) := by
  obtain ⟨hV, hΦ⟩ := h.right_inv _ hz
  obtain ⟨hV', hΦ'⟩ := h.static_corner (p, Ψ (p, z)) p' hV hp hp' ht ht' hs
  have key := h.left_inv _ hV'
  rwa [← hΦ', hΦ] at key

/-- The inverse chart at the outgoing vertex. -/
theorem inverse_top (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (ht : R < p.2) : (p, v) ∈ W ∧ Ψ (p, v) = 0 := by
  have key := h.left_inv _ (h.zero_mem hp)
  rwa [h.zero_pos _ (h.zero_mem hp) ht] at key

/-- The inverse chart at the incoming vertex of the strip. -/
theorem inverse_bottom (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (ht : p.2 < -R) : (p, x) ∈ W ∧ Ψ (p, x) = 0 := by
  have key := h.left_inv _ (h.zero_mem hp)
  rwa [h.zero_neg _ (h.zero_mem hp) ht] at key

/-- The inverse chart at the vertex of the puncture. -/
theorem inverse_corner (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (ht : (cornerCoord p).2 < -R) : (p, y) ∈ W ∧ Ψ (p, y) = 0 := by
  have key := h.left_inv _ (h.zero_mem hp)
  rwa [h.zero_corner _ hp ht] at key

/-- A section is read off from its triangle by the inverse chart. -/
theorem inverse_stripForm (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {ξ : ℝ × ℝ → Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hξ : IsTriangleSection Φ ρ ξ u) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    (p, stripForm u p) ∈ W ∧ Ψ (p, stripForm u p) = ξ p := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  rw [hξ.2 p hp]
  exact h.left_inv (p, ξ p)
    (h.subset_source ⟨hp, mem_ball_zero_iff.2 ((hle p hp).trans_lt hr)⟩)

end IsTriangleChart

end FloerAnalysis
