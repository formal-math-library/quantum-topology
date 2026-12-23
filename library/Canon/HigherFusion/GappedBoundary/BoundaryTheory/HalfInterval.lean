import Canon.Bordism.Higher.FramedBoundary

/-!
# Products of framed bordisms with a half-interval

Freed and Teleman picture a boundary theory, a natural transformation out of a truncated field
theory, by the products `I × X` of the framed bordisms `X` with an interval one end of which is free.
The product has a constant framing.  A turn of this framing makes it a bordism with free boundary,
along which the last vector of the frame points inward.

## Main definitions

* `HigherFusion.timesHalfInterval k i c I M`: the product of the framed manifold `M` with a
  half-interval, with its constant framing.
* `HigherFusion.IsTimesHalfInterval k i q I N`: the framed manifold `N` over the intervals `I` is the
  product of the framed bordism `q` with a half-interval, with its constant framing.
* `HigherFusion.turnedFraming j θ M`: the framed manifold `M` with its framing turned.
-/

open Bundle HigherBord Opposite Simplicial

namespace HigherFusion

noncomputable section

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- A triple of the graph space of framed bordisms of dimension `n + 1` in `n + 1` directions
without its components along the hyperplane coordinate of `ℝ^∞`, along the direction `k` and
along the last vector of the frame: a triple of the graph space one dimension down. -/
def dropHalfInterval (k : Fin (n + 1))
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0 :=
  (((fun i => z.1.1.1 (i + 1), k.removeNth z.1.1.2.1, z.1.1.2.2),
      (fun i => z.1.2.1 (i + 1), k.removeNth z.1.2.2)),
    ⟨PUnit.unit, WithLp.toLp 2 fun i : Fin n =>
      (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) i.castSucc⟩)

/-- The triple `z` with the coordinates of its tangent vector in the frame written in another order:
the one number `i` comes last. -/
abbrev putLast (i : Fin (n + 1))
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
  let f : Fin (n + 1) → ℝ := (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd)
  (z.1, ⟨PUnit.unit, WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (i.removeNth f) (f i))⟩)

/-- The Cartesian product of an `n`-framed manifold `M` with a half-interval, with its **constant
product framing**: the vector of the half-interval has the number `i` in the frame, and those of
`M` have the other numbers in their order.  Manifolds are given by the triples of a point, a tangent
vector and the coordinates of this vector in the frame.  The product lies over the box of the
intervals `I`; the half-interval runs in the direction `k`, from its free end at `t_k = c` on, and
the height over this end is the coordinate `x_0 ≥ 0` of `ℝ^∞`.

For `n = 2` the source numbers the vectors of `M` by `0` and `2` and that of the half-interval by
`1`.

See more: freed-teleman-gapped-boundary-3d p.14 -/
def timesHalfInterval (k i : Fin (n + 1)) (c : ℝ) {K' : Fin (n + 1) → ℕ}
    (I : ∀ i, IntSimplex (K' i) 0)
    (M : Set (GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :=
  {z | 0 ≤ z.1.1.1 0 ∧ z.1.1.2 ∈ boxFamily I ∧ z.1.1.1 0 = z.1.1.2.1 k - c ∧
    z.1.2.1 0 = z.1.2.2 k ∧
      GraphInf.lastCoord (putLast i z) = z.1.2.2 k ∧ dropHalfInterval k (putLast i z) ∈ M}

/-- The framed manifold `N` over the intervals `I` is the Cartesian product of the framed bordism `q`
with a half-interval, with its constant product framing.  The direction of the half-interval has the
number `k` and its vector in the frame the number `i`; the directions and the vectors of `q` have the
other numbers in their order.

So `I` consists of the intervals of `q` and one step in the direction `k`.  The free end lies at a
height `c` strictly between the two intervals of this direction: the product runs from nothing to `q`.
Along the free end the vector number `i` of the frame points inward.

Every framed bordism has a product, for all `k` and `i`.  In general it is a manifold with corners and
no morphism of `HigherBord.PBordStrBdryGamma`, whose free boundary meets no cut: the source makes it
one afterwards by bending the ends of `q` away from the free boundary.  For a closed manifold `M` the
product is such a morphism, `M × [0, 1)`, unique up to a path.

In `CobordismProgram.freeBoundaryBord` the last vector points inward along the free boundary, so a
nonempty bordism of this kind is a product only for `i = n`; for the other `i` the source turns the
frame afterwards (`turnedFraming`).

See more: freed-teleman-gapped-boundary-3d p.13
See more: freed-teleman-gapped-boundary-3d p.15
See more: freed-teleman-gapped-boundary-3d p.38
See more: freed-teleman-gapped-boundary-3d p.39; freed-teleman-gapped-boundary-3d p.12
See more: freed-teleman-gapped-boundary-3d p.14
Convention: I = [0,1], free at its incoming end, stands as [c,b) in the open box, cut at 1; it has direction k and frame vector i, 1 in the source; any n, k, i; k = dim M for closed M; no ends are bent, so k = 0 for X = id₊, as in (2.8), where I × X is to be a morphism; the frame is constant: the quarter turn of p.15, (A.35), is turnedFraming. -/
def IsTimesHalfInterval (k i : Fin (n + 1))
    (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) {K' : Fin (n + 1) → ℕ}
    (I : ∀ j, IntSimplex (K' j) 0)
    (N : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0)) : Prop :=
  GraphInf.IsInwardFramed (putLast i '' N) ∧
    (∀ j : Fin n, K' (k.succAbove j) = (K j).len) ∧ K' k = 1 ∧
    (∀ (j : Fin n) (l : Fin (K' (k.succAbove j) + 1)) (l' : Fin ((K j).len + 1)),
      (l : ℕ) = l' →
        (I (k.succAbove j)).a l (ExtSimplex.vertex 0) = (q.1.1 j).a l' (ExtSimplex.vertex 0) ∧
          (I (k.succAbove j)).b l (ExtSimplex.vertex 0) = (q.1.1 j).b l' (ExtSimplex.vertex 0)) ∧
    ∃ c : ℝ, (I k).b 0 (ExtSimplex.vertex 0) < c ∧
      c < (I k).a (Fin.last _) (ExtSimplex.vertex 0) ∧ N = timesHalfInterval k i c I (q.1.2 0)

/-- The coordinates in a frame of the tangent vector of `z`, when those that `z` holds are its
coordinates in the frame turned through the angle `θ` in the plane of the vectors number `j` and
`n`. -/
abbrev turnHalfIntervalFrame (j : Fin n) (θ : ℝ)
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
  let f : Fin (n + 1) → ℝ := (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd)
  (z.1, ⟨PUnit.unit, WithLp.toLp 2 (Function.update (Function.update f j.castSucc
    (Real.cos θ * f j.castSucc + Real.sin θ * f (Fin.last n)))
      (Fin.last n) (Real.cos θ * f (Fin.last n) - Real.sin θ * f j.castSucc))⟩)

/-- The framed manifold `M` with its framing **turned**: at the point whose coordinates in the box
are `t` the frame is turned through the angle `θ t` in the plane of its vectors number `j` and `n`.
A quarter turn makes the old vector number `j` the new one number `n`, and minus the old vector
number `n` the new one number `j`.  The angle is a continuous function, so the new frame is a framing
again.

See more: freed-teleman-gapped-boundary-3d p.15 -/
def turnedFraming (j : Fin n) (θ : C(Fin (n + 1) → ℝ, ℝ))
    (M : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :=
  {z | turnHalfIntervalFrame j (θ z.1.1.2.1) z ∈ M}

end

end HigherFusion
