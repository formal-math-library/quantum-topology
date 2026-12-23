import Canon.CobordismSingularities.Structured.Proofs.Extend.BandVectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushCoord

/-!
# The correction of the values at the corners of a flattening step

A step of the flattening pushes the radial coordinate of a codimension `i₀ + 1`.  At the corners
of the deeper codimensions this pushes the links, which multiplies the component of their vectors
along that coordinate by the rate of the push.  The correction divides it by the rate again, cut
off away from the deeper walls; it is read in the vectors of the links, so it moves no point.

## Main definitions

* `CobordismSingularities.Extend.IsFlatAbove c A p`: collars and nestings of width `A` from the
  codimension `c + 1` on.
* `CobordismSingularities.Extend.correctVec p i₀ A W d j β`: the corrected vectors.
* `CobordismSingularities.Extend.correctedStrata p i₀ A W d j β`: the corrected stratum.
-/

open Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} (p : X.Tuple m K l)

/-- The identifications of the walls agree with those inside the links where the radial coordinate
of the deeper codimension is less than `A` and that of the other one less than `ε`. -/
def IsNestedWithin (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) (A : ℝ)
    (ε : (Fin n → ℝ) × ExtSimplex l → ℝ) : Prop :=
  ∀ zS ∈ p.strata i.succ β, ∀ eS ∈ X.link i i'.succ, ∀ y e' q q' : PointVector,
    ∀ a a' b b' : ℝ, 0 ≤ a → a < A → 0 ≤ a' → a' < ε zS.1.1.2 → eS.1.2 = (b, zS.2) →
    ((zS.1, eS.1.1), y) ∈ p.walls i i'.succ β →
    ((((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y.2, zS.1.2.2)), e'), q) ∈
        p.walls (i'.castLE i.isLt.le) j β →
    (((zS.2.proj, eS.1.1), e'), q') ∈ X.linkWall i i' j →
    ((zS.1, (Pi.single (radialCoord i i') a' + q'.1, Pi.single (radialCoord i i') b' + q'.2)),
      (Pi.single (radialCoord k i') a' + q.1 - Pi.single (radialCoord k i) a,
        Pi.single (radialCoord k i') b' + q.2 - Pi.single (radialCoord k i) b)) ∈
          p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β

/-- From the codimension `c + 1` on the collars hold up to `A`, and so do the nestings, in the
radial coordinates of these codimensions; in those of the smaller ones near the wall. -/
structure IsFlatAbove (c : ℕ) (A : ℝ) : Prop where
  pos : 0 < A
  collared : ∀ i : Fin k, c ≤ i → ∀ (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    X.IsCollared i j (fun _ => A) (p.strata i.succ β)
      (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i j β)
  nested : ∀ (i : Fin k) (i' : Fin (i : ℕ)), c ≤ i' → ∀ (j : Fin ((i' : ℕ) + 1)) (β : Fin m),
    IsNestedWithin p i i' j β A fun _ => A
  nested_below : ∀ (i : Fin k) (i' : Fin (i : ℕ)), c ≤ i → (i' : ℕ) < c →
    ∀ (j : Fin ((i' : ℕ) + 1)) (β : Fin m),
      ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
        (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧ IsNestedWithin p i i' j β A ε

variable {p}

/-- The weight of the band of width `A` of a radial coordinate: one up to `A / 2`, zero from
`3 * A / 4` on. -/
def bandWeight (A r : ℝ) : ℝ :=
  max 0 (min 1 (3 - 4 * r / A))

/-- One in some band of a codimension greater than `i₀ + 1`, zero away from all of them. -/
def cornerWeight (i₀ : Fin k) (A : ℝ) (y : ℕ → ℝ) : ℝ :=
  1 - ∏ i ∈ Finset.Ioi i₀, (1 - bandWeight A (y (radialCoord k i)))

/-- The factor of the correction at the point `y` for the coordinate `h` of a point of the link:
the inverse of the rate of the push which takes a point to `h`, cut off by the weight. -/
def correctScale (i₀ : Fin k) (A W δ : ℝ) (y : ℕ → ℝ) (h : ℝ) : ℝ :=
  1 + cornerWeight i₀ A y * ((pushRate W δ (pushInv W δ h))⁻¹ - 1)

/-- A point and vector with the component `r` of the vector multiplied by `s`. -/
def correctLink (r : ℕ) (s : ℝ) (e : PointVector) : PointVector :=
  (e.1, update e.2 r (s * e.2 r))

variable (p)

/-- The vectors of a stratum and of a link that give the point and vector of a wall below `v`. -/
def bandSource (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m) (v : FamilyVector n l) :
    FamilyVector n l × PointVector :=
  have : Nonempty (FamilyVector n l × PointVector) := ⟨(v, 0)⟩
  invFunOn (wallImage p i j β) (wallSource p i j β) (setCoord (radialCoord k i) 0 0 v)

variable (i₀ : Fin k) (A W : ℝ) (d : ExtSimplex l → ℝ)

/-- The correction read in the band of the wall of codimension `i + 1 > i₀ + 1`: the component of
the vector of the link along the coordinate of codimension `i₀ + 1` is multiplied by the factor. -/
def correctAt {i : Fin k} (hi : i₀ < i) (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m)
    (v : FamilyVector n l) : FamilyVector n l :=
  let q := bandSource p i (j.castLE (Nat.succ_le_succ hi.le)) β v
  bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
    (q.1, correctLink (radialCoord i i₀)
      (correctScale i₀ A W (d v.1.2.2) v.1.1 (q.2.1 (radialCoord i i₀))) q.2)
    (v.1.1 (radialCoord k i)) (v.2.1 (radialCoord k i))

open scoped Classical in
/-- The corrected vector: in a band of a deeper wall read in the link there. -/
def correctVec (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) (v : FamilyVector n l) : FamilyVector n l :=
  if h : ∃ i, i₀ < i ∧ v.1.1 (radialCoord k i) < A then
    correctAt p i₀ A W d h.choose_spec.1 j β v
  else v

/-- The stratum with the corrected values: a vector gets the value of its corrected vector. -/
def correctedStrata (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) :
    Set (X.Graph (j.castLE (Nat.succ_le_succ i₀.isLt.le)) l) :=
  {z | z.1 ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β ∧
    (correctVec p i₀ A W d j β z.1, z.2) ∈
      p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β}

end CobordismSingularities.Extend
