/-
Bands between two knots and the band sum of two knots along a band.
-/
import Canon.Knot.Basic

/-!
# Band sums of knots

A band between two disjoint knots `K₁` and `K₂` in a smooth manifold is an embedded square one of
whose edges lies on `K₁` and the opposite edge on `K₂`.  Cutting both knots open along these edges
and reconnecting them through the band gives a band sum of `K₁` and `K₂`.  This is the operation
that the handle slide of the Kirby calculus performs on a component of a framed link and a
push-off of another component.

## Main definitions

* `Kirby.IsBand b K₁ K₂`: the map `b` of the plane restricts to a band from `K₁` to `K₂`.
* `Kirby.IsBandSum b K₁ K₂ K`: the knot `K` is a band sum of `K₁` and `K₂` along the band `b`.
-/

open scoped Manifold ContDiff

namespace Kirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `b : ℝ × ℝ → M` restricts to a band from the knot `K₁` to the knot `K₂`: `b` is
smooth, it embeds the closed unit square `[0,1] × [0,1]` (it is injective there and its
differential is injective at every point of the square), and a point `b (s, t)` of the embedded
square lies on `K₁` exactly when `s = 0` and on `K₂` exactly when `s = 1`.  So the band meets the
two knots in its two opposite edges `{0} × [0,1]` and `{1} × [0,1]` and nowhere else. -/
def IsBand (b : ℝ × ℝ → M) (K₁ K₂ : Knot.Link I M 1) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b ∧
    Set.InjOn b (Set.Icc 0 1) ∧
    (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b p)) ∧
    (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∈ K₁.carrier ↔ p.1 = 0) ∧
    (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∈ K₂.carrier ↔ p.1 = 1)

/-- The knot `K` is a band sum of the disjoint knots `K₁` and `K₂` along the band `b`: `K` runs
inside the union of `K₁`, the band and `K₂`; it contains all of `K₁` except the open edge
`b ({0} × (0,1))` of the band and all of `K₂` except the open edge `b ({1} × (0,1))`; and it avoids
these two open edges.  Thus `K` follows `K₁` outside the band, crosses the band to `K₂`, follows
`K₂` outside the band and crosses the band back.  Only the sets of points of the three knots
enter: the relation does not see their parametrizations or their directions.

See more: standard textbooks
Convention: knots are smooth, so the corners of the sum are rounded inside the band: the two arcs of `K` that cross the band may run anywhere in the band, not only along its two free edges; the band is the image of the closed unit square under a smooth map of the plane. -/
def IsBandSum (b : ℝ × ℝ → M) (K₁ K₂ K : Knot.Link I M 1) : Prop :=
  IsBand b K₁ K₂ ∧ Disjoint K₁.carrier K₂.carrier ∧
    K.carrier ⊆ K₁.carrier ∪ b '' Set.Icc 0 1 ∪ K₂.carrier ∧
    K₁.carrier \ b '' {p | p.1 = 0 ∧ p.2 ∈ Set.Ioo 0 1} ⊆ K.carrier ∧
    K₂.carrier \ b '' {p | p.1 = 1 ∧ p.2 ∈ Set.Ioo 0 1} ⊆ K.carrier ∧
    Disjoint K.carrier (b '' {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Set.Ioo 0 1})

end Kirby
