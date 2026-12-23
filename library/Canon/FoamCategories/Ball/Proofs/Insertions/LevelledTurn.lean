/-
Moving curves that level the heights of descending arcs and turn their legs.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Turn

/-!
# Levelled turns

A levelled turn of descending arcs is a motion of embedded curves that ends at the link, whose
shadows are the shadows of the link turned about the centre, and that starts with heights growing
along the numbering of the arcs and along each arc wherever something turns.  As these heights
tell all points of the arcs apart, the curves stay embedded whatever the angles are.

## Main definitions

* `Canon.Link.DescendingArcs.IsLevelledTurn`: such a motion;
* `Canon.Link.DescendingArcs.IsLevelledTurn.startLink`: the link at its start.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r₂ : ℝ} {m : ℕ}

/-- The moving curves `G` end at the link, have its shadows turned by the share `μ` of the angles
`V`, all of them at the start, and start with heights that grow along the numbering and along each
arc within the radius `R`. -/
structure IsLevelledTurn (A : L.DescendingArcs c r₂ m) (R : ℝ)
    (V : Fin L.numComponents → ℝ → ℝ) (μ : ℝ → ℝ)
    (G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (uncurry (G i))
  periodic : ∀ i τ, Periodic (G i τ) 1
  deriv_ne_zero : ∀ i τ t, deriv (G i τ) t ≠ 0
  eq_imp : ∀ i j τ t t', G i τ t = G j τ t' → i = j ∧ ∃ k : ℤ, t' = t + k
  finish : ∀ i, G i 1 = L.curve i
  turn_zero : μ 0 = 1
  shadow_eq : ∀ i τ s, (G i τ s 0, G i τ s 1) = turnAbout c (μ τ * V i s) (L.shadow i s)
  /-- Of two points within the radius the later is the higher, wherever they are. -/
  higher : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), L.sqDist c (A.comp j) s ≤ R ^ 2 →
    ∀ u ∈ Icc (A.lo j') (A.hi j'), L.sqDist c (A.comp j') u ≤ R ^ 2 →
      (j < j' ∨ j = j' ∧ A.dir j * s < A.dir j * u) → G (A.comp j) 0 s 2 < G (A.comp j') 0 u 2
  /-- Within the radius the height grows along each arc. -/
  climbing : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), L.sqDist c (A.comp j) s ≤ R ^ 2 →
    0 < A.dir j * deriv (fun t => G (A.comp j) 0 t 2) s

/-- The link at the start of a levelled turn. -/
def IsLevelledTurn.startLink {A : L.DescendingArcs c r₂ m} {R : ℝ}
    {V : Fin L.numComponents → ℝ → ℝ} {μ : ℝ → ℝ}
    {G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : A.IsLevelledTurn R V μ G) : Link where
  numComponents := L.numComponents
  curve i := G i 0
  smooth i := (h.contDiff i).comp (contDiff_const.prodMk contDiff_id)
  periodic i := h.periodic i 0
  deriv_ne_zero i := h.deriv_ne_zero i 0
  eq_imp i j s t := h.eq_imp i j 0 s t

/-- The shadow at the start is the turned shadow. -/
theorem IsLevelledTurn.shadow_startLink {A : L.DescendingArcs c r₂ m} {R : ℝ}
    {V : Fin L.numComponents → ℝ → ℝ} {μ : ℝ → ℝ}
    {G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : A.IsLevelledTurn R V μ G) (i : Fin L.numComponents) :
    h.startLink.shadow i = L.turnedShadow c V i := funext fun s => by
  have := h.shadow_eq i 0 s
  rw [h.turn_zero, one_mul] at this
  exact this

end Canon.Link.DescendingArcs

end
