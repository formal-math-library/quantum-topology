import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Isotopy
import Canon.CobordismSingularities.Structured.Proofs.Extend.Straight
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flat

/-!
# The formulas of a stage

With approximations `G` of the inverses of the walls of codimension `i + 1` and functions `τ`,
`A`, `C` of the parameters, the new link vector at a vector in the band is the retraction of the
segment from the old one to the value of `G`, at the time `τ` cut off in the band, and the moved
vector is given by the isotopy to the retracted value of `G`.  Both are read off curves along the
vector, so that vectors go by derivatives.

## Main definitions

* `CobordismSingularities.Extend.reLink X i R W τ p G`: the new link vectors.
* `CobordismSingularities.Extend.moveVector X i R W τ A C p G`: the moved vectors.
* `CobordismSingularities.Extend.IsStage X i R W τ A C p G`: what is assumed.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ}

/-- A function that is one up to `|a| = W / 4` and zero from `|a| = W / 2` on. -/
def bandProfile (W a : ℝ) : ℝ := 1 - Real.smoothTransition (((4 * a / W) ^ 2 - 1) / 3)

/-- The line along a vector. -/
def lineMap (z : FamilyVector n l) (h : ℝ) : TotalInf n l :=
  (z.1.1 + h • z.2.1, z.1.2.1 + h • z.2.2, z.1.2.2)

/-- The start and, coordinate by coordinate, the velocity of a curve of sequences. -/
def curveVector (γ : ℝ → ℕ → ℝ) : PointVector := (γ 0, fun c => deriv (fun h => γ h c) 0)

variable (X : SingularityShape n k) (i : Fin k)
  (R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x)

/-- A sequence retracted onto the double of the stratum `j` of the link at `x`. -/
def retract (x : (X.toStructured.bundle i.succ).Base) (j : Fin ((i : ℕ) + 1)) (v : ℕ → ℝ) :
    ℕ → ℝ :=
  extendZero (R x).N ((R x).R j (restrictSeq (R x).N v, 0))

variable (W : ℝ) (τ A C : (Fin (l + 1) → ℝ) → ℝ)
  (G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ)
  (x : (X.toStructured.bundle i.succ).Base) (j : Fin ((i : ℕ) + 1)) (β : Fin m)

/-- The value of `G` at a point of the band. -/
def approxValue (y : TotalInf n l) : ℕ → ℝ :=
  G j β (freePart k i y.1) (squashPoint k i W (stratumPoint k i y))

/-- The segment from the old link point to the value of `G`, at the time `τ` in the band. -/
def reSegment (e : ℕ → ℝ) (y : TotalInf n l) : ℕ → ℝ :=
  (1 - τ y.2.2.1 * bandProfile W (y.1 (radialCoord k i))) • linkEmb k i e +
    (τ y.2.2.1 * bandProfile W (y.1 (radialCoord k i))) • approxValue i W G j β y

/-- The curve of the new link points along a vector `z` with old link vector `e`. -/
def reCurve (z : FamilyVector n l) (e : PointVector) (h : ℝ) : ℕ → ℝ :=
  linkProj k i (retract X i R x j (reSegment i W τ G j β (e.1 + h • e.2) (lineMap z h)))

/-- The moved point: in the coordinates of the link the isotopy to the retracted value of `G`. -/
def movedPoint (y : TotalInf n l) : ℕ → ℝ :=
  let σ := τ y.2.2.1 * bandProfile (W / 4) (y.1 (radialCoord k i))
  y.1 - freePart k i y.1 + isotopy k i (W / 8) (spreadWeight (A y.2.2.1) σ)
    (witnessAmount (C y.2.2.1) σ) (stepWeight σ) (freePart k i y.1)
    (retract X i R x j (approxValue i W G j β y))

variable (p : X.toStructured.Tuple m K l)

open scoped Classical in
/-- The old link vector at a vector in the band. -/
def oldLink (z : FamilyVector n l) : PointVector :=
  if h : ∃ e, ((stratumPart k i z, e), (Function.update z.1.1 (radialCoord k i) 0,
      Function.update z.2.1 (radialCoord k i) 0)) ∈ p.walls i j β then h.choose else 0

open scoped Classical in
/-- The new link vectors: the curve at the label of the stratum of codimension `i + 1`. -/
def reLink (j : Fin ((i : ℕ) + 1)) (β : Fin m) (z : FamilyVector n l) : PointVector :=
  if h : ∃ zS ∈ p.strata i.succ β, zS.1 = stratumPart k i z then
    curveVector (reCurve X i R W τ G h.choose.2.proj j β z (oldLink X i j β p z))
  else 0

open scoped Classical in
/-- The moved vectors: the velocity of the moved point along the vector, at that label. -/
def moveVector (j : Fin ((i : ℕ) + 1)) (β : Fin m) (z : FamilyVector n l) : FamilyVector n l :=
  if h : ∃ zS ∈ p.strata i.succ β, zS.1 = stratumPart k i z then
    let γ := curveVector fun t => movedPoint X i R W τ A C G h.choose.2.proj j β (lineMap z t)
    ((γ.1, z.1.2), (γ.2, z.2.2))
  else z

/-- What a stage assumes: a flat bordism with straight walls below, approximations within the
width of the retractions, and smooth functions of the parameters with values between `0` and `1`,
the witness growing only on full spreading and missing only where nothing is to move. -/
structure IsStage (p : X.toStructured.Tuple m K l) : Prop where
  pos : 0 < W
  flat : IsFlat W p
  straight : IsStraightBelow X i p
  width : ∀ β, ∀ z ∈ p.strata i.succ β, W ≤ (R z.2.proj).c / 2
  approx : IsWallApprox X i R W p G
  contDiff : ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ C
  mem_Icc : ∀ s : ExtSimplex l,
    τ s.1 ∈ Icc (0 : ℝ) 1 ∧ A s.1 ∈ Icc (0 : ℝ) 1 ∧ C s.1 ∈ Icc (0 : ℝ) 1
  spread_of_witness : ∀ s : ExtSimplex l, C s.1 ≠ 0 → A s.1 = 1
  still : ∀ s : ExtSimplex l, C s.1 ≠ 1 →
    (∀ j β (a : ℕ → ℝ) (b : TotalInf n l), b.2.2 = s → G j β a b = a) ∧
      ∀ j β, ∀ q ∈ wallSource p i j β, q.1.1.2.2 = s →
        freePart k i (wallFun p i j β q).1 = linkEmb k i q.2.1 ∧
          freePart k i (wallFun p i j β q).2 = linkEmb k i q.2.2

end CobordismSingularities.Extend
