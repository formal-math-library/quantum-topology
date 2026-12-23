/-
Two drawings that differ inside a disc, where each has two arcs between the same four points.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Basic

/-!
# Windows of drawings

A window of two drawings is a compact set outside which they have the same branches and crossings
and in which each has two arcs without crossings, between four points `p 0, …, p 3` of its
frontier that follow one another counterclockwise.  The first drawing joins `p 0` to `p 3` and
`p 1` to `p 2`, the second `p 0` to `p 1` and `p 2` to `p 3`.  The frontier without the four
points is covered by connected pieces through four points `w q`, of which `w q` lies between
`p q` and the next one: it is on the right of the arc that runs into the set at `p q`.

## Main definitions

* `Diagram.RawPD.ComplexDrawing.ArcsIn`: two arcs of a drawing inside a set.
* `Diagram.RawPD.ComplexDrawing.Window`: two drawings with a window.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

/-- The sign with which a parameter moves along a direction: `1` forwards, `-1` backwards. -/
def dirSgn (b : Bool) : ℝ := if b = true then 1 else -1

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}

/-- Two arcs of a drawing inside `K`: the curve through the end `q` runs from it into `K`, against
the direction `out q` in which it leaves there, and comes to the end `τ q` after the length
`len q`.  Two points of the frontier that are between the two arcs are joined off the drawing. -/
structure ArcsIn (A : P.ComplexDrawing o k) (K : Set ℂ) (p w : Fin 4 → ℂ) (out : Fin 4 → Bool)
    (τ : Fin 4 → Fin 4) where
  /-- The curve at an end. -/
  comp : Fin 4 → Fin k
  /-- The parameter at an end. -/
  par : Fin 4 → ℝ
  /-- The length of the arc at an end. -/
  len : Fin 4 → ℝ
  point : ∀ q, A.curve (comp q) (par q) = p q
  len_pos : ∀ q, 0 < len q
  out_pair : ∀ q, out (τ q) = !out q
  sameParam_pair : ∀ q,
    SameParam (comp (τ q)) (comp q) (par (τ q)) (par q - dirSgn (out q) * len q)
  isSimple : ∀ q, ∀ θ ∈ Icc 0 (len q), A.IsSimple (comp q) (par q - dirSgn (out q) * θ)
  mem_interior : ∀ q, ∀ θ ∈ Ioo 0 (len q),
    A.curve (comp q) (par q - dirSgn (out q) * θ) ∈ interior K
  covers : ∀ i t, A.curve i t ∈ K → ∃ q, ∃ θ ∈ Icc 0 (len q),
    SameParam i (comp q) t (par q - dirSgn (out q) * θ)
  /-- Somewhere on the arc its right side is joined to `w q` off the drawing. -/
  right : ∀ q, ∃ θ ∈ Ioo 0 (len q), ∃ v : ℂ,
    cross (-dirSgn (out q) * A.velocity (comp q) (par q - dirSgn (out q) * θ)) v < 0 ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ A.supportᶜ ∧
        A.curve (comp q) (par q - dirSgn (out q) * θ) + ε * v ∈ S ∧ w q ∈ S
  middle : ∀ q q', τ q ≠ q + 1 → τ q' ≠ q' + 1 →
    ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ A.supportᶜ ∧ w q ∈ S ∧ w q' ∈ S

/-- Every stretch of the first drawing that avoids the interior of `K` is a stretch of the
second, run through in the same direction. -/
def Follows (A : P.ComplexDrawing o k) (B : P'.ComplexDrawing o' k') (K : Set ℂ) : Prop :=
  ∀ i a b, a ≤ b → (∀ t ∈ Icc a b, A.curve i t ∉ interior K) →
    ∃ j ψ, ContinuousOn ψ (Icc a b) ∧ StrictMonoOn ψ (Icc a b) ∧ ∀ t ∈ Icc a b,
      B.curve j (ψ t) = A.curve i t ∧
        ∃ c : ℝ, 0 < c ∧ B.velocity j (ψ t) = c * A.velocity i t

/-- A window of two drawings. -/
structure Window (A : P.ComplexDrawing o k) (B : P'.ComplexDrawing o' k') where
  /-- The set inside which the drawings differ. -/
  set : Set ℂ
  /-- The four points at which the curves enter it. -/
  port : Fin 4 → ℂ
  /-- A point of the frontier between an end and the next. -/
  mid : Fin 4 → ℂ
  /-- Whether the curves leave the set at the four points. -/
  out : Fin 4 → Bool
  isCompact : IsCompact set
  port_injective : Function.Injective port
  port_mem : ∀ q, port q ∈ frontier set
  mid_mem : ∀ q, mid q ∈ frontier set
  mid_ne : ∀ q q', mid q ≠ port q'
  frontier_cover : ∀ x ∈ frontier set, (∀ q, x ≠ port q) → ∃ q, ∃ S : Set ℂ,
    IsPreconnected S ∧ S ⊆ frontier set ∧ (∀ q', port q' ∉ S) ∧ x ∈ S ∧ mid q ∈ S
  first : A.ArcsIn set port mid out ![3, 2, 1, 0]
  second : B.ArcsIn set port mid out ![1, 0, 3, 2]
  follows : A.Follows B set
  follows' : B.Follows A set
  /-- The crossings of the second drawing are those of the first. -/
  crossing : P.Crossing ≃ P'.Crossing
  /-- The shift of the darts at a crossing. -/
  turn : P.Crossing → ZMod 4
  out_dart : ∀ c i, o'.out (crossing c, i + turn c) = o.out (c, i)
  point_dart : ∀ c i, B.point (crossing c, i + turn c) = A.point (c, i)
  dir_dart : ∀ c i, ∃ r : ℝ, 0 < r ∧
    B.dir (crossing c, i + turn c) = r * A.dir (c, i)

end Diagram.RawPD.ComplexDrawing

end
