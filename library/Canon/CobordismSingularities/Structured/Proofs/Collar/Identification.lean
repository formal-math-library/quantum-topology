import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Structured.Proofs.Collar.Shadow
import Canon.CobordismSingularities.Structured.Proofs.Collar.SumOver

/-!
# Identifications over a family of classes

An identification over a family of classes over the frames of the deepest bundle gives, to each
moved point and each of its frames, walls: offsets of the points and vectors of the link read
through the frame.  These are the data that make a collar family from its shadow, so they satisfy
what the walls of collar families do and their offsets form families of manifolds over the double
of the stratum next to the wall, with the lifts that the walls give as tangent pairs.

## Main definitions

* `CobordismSingularities.Collar.classDouble σ β j`: the double of a stratum of a part.
* `CobordismSingularities.Collar.identifiedReps σ ω β c`: the moved points with representatives.
* `CobordismSingularities.Collar.offsetPairs σ ω β j r`: the offsets over the double.
* `CobordismSingularities.Collar.IsIdentification σ ω`: `ω` is an identification over `σ`.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (placePoint fold liftVector)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep Walls IsWalls
  IsTranslated IsRegularWalls rotWalls boxComb compWalls)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
  (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n)

/-- The double of the stratum of codimension `j` of a part: its points over the standard point of
the sphere. -/
def classDouble (β : Fin m) (j : ℕ) : Set (Point n a.len) :=
  placePoint j ⁻¹' σ.family.part β

/-- The moved points of codimension `c` of a part with their representatives, identified. -/
def identifiedReps (β : Fin m) (c : ℕ) :
    Set (Point n a.len × StratumRep X (Fin.last k).succ) :=
  (fun z ↦ (z.1, ⟨z.2.2, z.2.1, ω z.1 z.2.2⟩)) '' movedLift σ β c

/-- The pairs of a point of the double next to the wall and a coordinate vector whose fold is the
offset, in the coordinates of the link, of a point of the stratum `j` of the link over it. -/
def offsetPairs (β : Fin m) (j r : ℕ) : Set (Point n a.len × (Fin r → ℝ)) :=
  {x | x.1 ∈ classDouble σ β k ∧ ∃ z ∈ identifiedReps σ ω β k,
    z.1 = ((collarMove k (fold 1 x.1.1.1), x.1.1.2), x.1.2) ∧
      ∃ e, ((e, 0), (linkEmb (k + 1) k (fold (k - j) (extendZero r x.2)), 0)) ∈ z.2.walls j}

/-- `ω` is an identification over the family of classes `σ`, whose moved points with frames get
walls.

* (`smul`) it is equivariant;
* (`walls`, `support`, `nonneg`, `corner`) its walls are walls into the coordinates of the strata
  in the orthant, a point of the link lying on a corner exactly when its offset does;
* (`radial`, `const`) on the deepest stratum they are zero on the radial vector, and they are
  constant along the cone rays near it;
* (`regular`, `translated`) they are regular, and translated near the corners of the links;
* (`nested`) seen from a point of a stratum of the link the offsets of the walls of lower
  codimension use only the coordinates of the link of that stratum;
* (`family`) their offsets form families of compact manifolds over the double next to the wall,
  and the combinations of the frame with the vectors of the walls are tangent pairs. -/
structure IsIdentification : Prop where
  smul : ∀ β c, ∀ z ∈ movedLift σ β c,
    ∀ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      ω z.1 (g • z.2.2) = rotWalls g (ω z.1 z.2.2)
  walls : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, IsWalls (Fin.last k) z.2
  support : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, ∀ (j : ℕ), ∀ w ∈ z.2.walls j,
    ∀ p ∉ stratumCoords (k + 1) j, w.2.1 p = 0 ∧ w.2.2 p = 0
  nonneg : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, ∀ (j : ℕ), ∀ w ∈ z.2.walls j,
    ∀ q < k + 1 - j, 0 ≤ w.2.1 q
  corner : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, ∀ (i : Fin k) (j : ℕ), j ≤ (i : ℕ) →
    ∀ w ∈ z.2.walls j, w.1.1 (radialCoord k i) = 0 ↔ w.2.1 (radialCoord (k + 1) i) = 0
  radial : ∀ β, ∀ z ∈ identifiedReps σ ω β (k + 1), ∀ (j : ℕ) e pt V (b : Fin n → ℝ),
    (∀ d : Fin n, (d : ℕ) ≠ k → b d = 0) → ((e, (0, b)), (pt, V)) ∈ z.2.walls j → V = 0
  const : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
    ∀ β, ∀ z ∈ movedLift σ β (k + 1), timeParam z.1 ∈ O → ∀ r : ℝ, 0 ≤ r → r < c →
      ω ((Pi.single 0 r + z.1.1.1, z.1.1.2), z.1.2) z.2.2 = ω z.1 z.2.2
  regular : ∀ j : ℕ, IsRegularWalls
    {w : ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ)) |
      ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
        z.1 = w.1.1.1 ∧ z.2.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ z.2.walls j}
  translated : ∀ i : Fin ((Fin.last k : Fin (k + 1)) : ℕ), ∀ q₀ ∈ σ.family.intervals.box,
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ β c', ∀ z ∈ identifiedReps σ ω β c',
      timeParam z.1 ∈ O → IsTranslated (Fin.last k) i c z.2
  nested : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, ∀ (i : Fin k) e r,
    (e, r) ∈ X.link (Fin.last k) z.2.frame i.succ → ∀ (j : ℕ), ∀ w ∈ compWalls z.2.walls e r j,
      ∀ p ∉ range (linkCoord (k + 1) i), w.2.1 p = 0 ∧ w.2.2 p = 0
  family : ∀ β (j : Fin (k + 1)), ∃ r : ℕ,
    (∀ z ∈ identifiedReps σ ω β k, ∀ w ∈ z.2.walls j, ∀ p, r ≤ p →
      w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0) ∧
    IsFamilyOver (n - k) (k - j) (classDouble σ β k) (offsetPairs σ ω β j r) ∧
    ∀ x ∈ offsetPairs σ ω β j r, ∀ v : Excision.ConfigValue (pointShape n k),
      ∀ u : X.Frame (Fin.last k).succ, (x.1, (v, u)) ∈ liftStrata σ β →
        Excision.codim v = k → ∀ e U V,
          ((e, U), (linkEmb (k + 1) k (extendZero r x.2), V)) ∈
              ω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j →
            (boxComb (k + 1) v.2 U.2, fun q : Fin r ↦ linkBack k V q) ∈
              overTangent (offsetPairs σ ω β j r) x

end CobordismSingularities.Collar
