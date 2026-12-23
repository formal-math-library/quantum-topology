import Canon.CobordismSingularities.Structured.Proofs.Extend.BandVectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.Straight

/-!
# New identifications in the band of a wall

For a bordism over the structured shape of a framed one with straight walls below the codimension
`i + 1`, a function of the vectors in the band of that wall with values in the vectors of the link
gives new values to the strata there and new identifications to this wall and to the deeper ones;
no point moves.

## Main definitions

* `CobordismSingularities.Extend.IsReidentification X i W w p κ`: the functions that may be used.
* `CobordismSingularities.Extend.reStrata X i W p κ`: the strata with the new values.
* `CobordismSingularities.Extend.reWalls X i W p κ`: the new identifications.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} (X : SingularityShape n k) {K : Fin n → ℕ} (i : Fin k)

open scoped Classical in
/-- The vector of a link of codimension `i' + 1 ≥ i + 1` with its part at the link of codimension
`i + 1` replaced by `v`. -/
def newSource (i i' : ℕ) (e v : PointVector) : PointVector :=
  if i' = i then v else (linkReplace i' i e.1 v.1, linkReplace i' i e.2 v.2)

/-- The function `κ` gives new link vectors to the vectors in the band of width `W` of the wall
of codimension `i + 1`: over every point and radial coordinate a bijection of the vectors of the
link, linear in the vectors and keeping the labels, smooth along the links of this and of the
deeper codimensions, the old vector near the edge of the band; in the bands of width `w` constant,
invariant along deeper radial coordinates and a product at the corners of the link. -/
structure IsReidentification (W w : ℝ) (p : X.toStructured.Tuple m K l)
    (κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector) : Prop where
  pos : 0 < w
  le : w ≤ W
  mem : ∀ j β, ∀ q ∈ wallSource p i j β, ∀ a b : ℝ, 0 ≤ a → a < W →
    (q.1, κ j β (bandVector p i j β q a b)) ∈ wallSource p i j β
  label : ∀ j β, ∀ q ∈ wallSource p i j β, ∀ a b : ℝ, 0 ≤ a → a < W →
    ∀ zE ∈ X.toStructured.link i j, ∀ zE' ∈ X.toStructured.link i j,
      zE.1.2.2.proj = zE'.1.2.2.proj → zE.1.1.1 = (κ j β (bandVector p i j β q a b)).1 →
        zE'.1.1.1 = q.2.1 → (∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ zS.2.proj = zE.1.2.2.proj) →
          zE.2.proj = zE'.2.proj
  bijOn : ∀ j β (s : FamilyVector n l) (a b : ℝ), 0 ≤ a → a < W →
    BijOn (fun e => κ j β (bandVector p i j β (s, e) a b)) {e | (s, e) ∈ wallSource p i j β}
      {e | (s, e) ∈ wallSource p i j β}
  fst_eq : ∀ j β, ∀ q ∈ wallSource p i j β, ∀ q' ∈ wallSource p i j β, q.1.1 = q'.1.1 →
    q.2.1 = q'.2.1 → ∀ a b b' : ℝ, 0 ≤ a → a < W →
      (κ j β (bandVector p i j β q a b)).1 = (κ j β (bandVector p i j β q' a b')).1
  linear : ∀ j β, ∀ q ∈ wallSource p i j β, ∀ q' ∈ wallSource p i j β, q.1.1 = q'.1.1 →
    q.2.1 = q'.2.1 → ∀ a b b' c c' : ℝ, 0 ≤ a → a < W →
      (κ j β (bandVector p i j β
          ((q.1.1, c • q.1.2 + c' • q'.1.2), (q.2.1, c • q.2.2 + c' • q'.2.2))
          a (c * b + c' * b'))).2 =
        c • (κ j β (bandVector p i j β q a b)).2 + c' • (κ j β (bandVector p i j β q' a b')).2
  eq_old : ∃ W₁ < W, ∀ j β, ∀ q ∈ wallSource p i j β, ∀ a b : ℝ, W₁ ≤ a → a < W →
    κ j β (bandVector p i j β q a b) = q.2
  const : ∀ j β, ∀ q ∈ wallSource p i j β, ∀ a b : ℝ, 0 ≤ a → a < w →
    κ j β (bandVector p i j β q a b) = κ j β (bandVector p i j β q 0 0)
  slide : ∀ i' : Fin k, i < i' → ∀ j β, ∀ q ∈ wallSource p i j β,
    q.1.1.1 (radialCoord k i') < w → ∀ a' b' a b : ℝ, 0 ≤ a' → a' < w → 0 ≤ a → a < W →
      κ j β (bandVector p i j β (setCoord (radialCoord k i') a' b' q.1, q.2) a b) =
        κ j β (bandVector p i j β q a b)
  band : ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) (s : FamilyVector n l)
    (eS e : PointVector) (a' b' : ℝ), 0 ≤ a' → a' < w → (s, eS) ∈ wallSource p i i'.succ β →
    (wallImage p i i'.succ β (s, eS), e) ∈ wallSource p (i'.castLE i.isLt.le) j β →
    ∀ a b : ℝ, 0 ≤ a → a < W →
      κ (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
          (bandVector p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
            (s, cornerPoint i i' a' b' eS e) a b) =
        cornerPoint i i' a' b' (κ i'.succ β (bandVector p i i'.succ β (s, eS) a b)) e
  continuousOn : ∀ j β, ContinuousOn (κ j β)
    ((fun x : (FamilyVector n l × PointVector) × (ℝ × ℝ) =>
      bandVector p i j β x.1 x.2.1 x.2.2) '' (wallSource p i j β ×ˢ (Ico 0 W ×ˢ univ)))
  smooth : ∀ (i' : Fin k) (hi : i ≤ i') (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    ∀ q₀ ∈ wallSource p i' (j.castLE (Nat.succ_le_succ hi)) β,
      ∃ U : Set (TotalInf n l), IsOpen U ∧ q₀.1.1 ∈ U ∧
        ∃ (r r' : ℕ) (Ψ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Ψ ∧
          ∀ q ∈ wallSource p i' (j.castLE (Nat.succ_le_succ hi)) β, q.1.1 ∈ U → q.1.2 = 0 →
            (wallFun p i' (j.castLE (Nat.succ_le_succ hi)) β q).1 (radialCoord k i) < W →
              ∃ e u : Fin r → ℝ, q.2 = (extendZero r e, extendZero r u) ∧
                κ j β (wallImage p i' (j.castLE (Nat.succ_le_succ hi)) β q) =
                  (extendZero r' (Ψ q.1.1 e), extendZero r' (fderiv ℝ (Ψ q.1.1) e u))

variable (W : ℝ) (p : X.toStructured.Tuple m K l)
  (κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector)

/-- The strata with the new values: in the band a vector gets the value of the link at the new
vector, with the radial component and the value of the vector of the stratum `i + 1`. -/
def reStrata (j : Fin (k + 1)) (β : Fin m) : Set (X.toStructured.Graph j l) :=
  if h : (j : ℕ) ≤ i then
    {z | (W ≤ z.1.1.1 (radialCoord k i) → z ∈ p.strata j β) ∧
      (z.1.1.1 (radialCoord k i) < W → 0 ≤ z.1.1.1 (radialCoord k i) ∧
        ∃ zS ∈ p.strata i.succ β, zS.1.1.2 = z.1.1.2 ∧ zS.1.2.2 = z.1.2.2 ∧
          (∃ e, ((zS.1, e), (Function.update z.1.1.1 (radialCoord k i) 0,
            Function.update z.1.2.1 (radialCoord k i) 0)) ∈
              p.walls i ⟨j, Nat.lt_succ_of_le h⟩ β) ∧
          ((κ ⟨j, Nat.lt_succ_of_le h⟩ β z.1, (z.1.2.1 (radialCoord k i), zS.2)), z.2) ∈
            X.toStructured.link i ⟨j, Nat.lt_succ_of_le h⟩)}
  else p.strata j β

/-- The new identifications: products below the codimension `i + 1`, from it on the old ones
composed with the new vectors of the link in the band. -/
def reWalls (i' : Fin k) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) : Set (WallGraph n l) :=
  if i' < i then X.productWalls (reStrata X i W p κ) i' j β
  else if h : (j : ℕ) ≤ i then
    {w | ∃ e, ((w.1.1, e), w.2) ∈ p.walls i' j β ∧
      w.1.2 = if w.2.1 (radialCoord k i) < W then newSource i i' e
        (κ ⟨j, Nat.lt_succ_of_le h⟩ β ((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2))) else e}
  else p.walls i' j β

end CobordismSingularities.Extend
