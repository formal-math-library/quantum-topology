import Canon.CobordismSingularities.Proofs.Excision.Product.ColourSplit
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingSlides
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetWalls

/-!
# Offsets and lifts read from an identification

Offsets and lifts that are read from the walls of an identification over the points of the double
next to the wall: on the points and tangent vectors of the links they are the walls' offsets and
vectors, the lifts take the combinations of a frame with the box to the vectors of the walls and
vanish on the orthogonal complements of the tangent spaces, and both respect the reflections.

## Main definitions

* `CobordismSingularities.Collar.linkRead k r`: the coordinates of the link in `ℝ^r`.
* `CobordismSingularities.Collar.IsPointOffset σ ω j hM hr x g`: a map with the offsets over `x`.
* `CobordismSingularities.Collar.IsPointReading σ ω Q ι h hM hr`: offsets and lifts with the walls.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape Walls boxComb)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m M N : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}

/-- The coordinates of the link of a vector in `ℝ^r`. -/
def linkRead (k r : ℕ) (o : ℕ → ℝ) : Fin r → ℝ :=
  fun p ↦ linkBack k o p

variable
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
  (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n)

/-- A map with the offsets and, on tangent vectors, the vectors of the walls over `x`, which
commutes with the reflections. -/
def IsPointOffset {r : ℕ} (j : Fin (k + 1)) (hM : k ≤ M) (hr : k ≤ r) (x : Point n a.len)
    (g : (Fin M → ℝ) → (Fin r → ℝ)) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
    (∀ i : Fin k, j ≤ i.castSucc → ∀ e,
      g ((linkStrataCoords hM).flip i e) = (linkStrataCoords hr).flip i (g e)) ∧
    ∀ v u, IsLiftOver σ x v u → ∀ (e U : Fin M → ℝ) o,
      ((extendZero M e, (extendZero M U, (0 : Fin n → ℝ))), o) ∈ pointWalls ω x u j →
        g e = linkRead k r o.1 ∧ fderiv ℝ g e U = linkRead k r o.2

/-- Offsets and lifts read from the walls over the parameters of `Q`.

* (`links`, `base`, `vec`, `bound`) the coordinates suffice;
* (`slides`) near every point of the box the walls move with the small radial coordinates;
* (`smooth`, `offset`) the offsets are a smooth family of maps with the walls' offsets;
* (`lift`, `lift_fold`, `lift_flip`, `lift_zero`) the lifts take the combinations of a frame with
  the box to the walls' vectors, commute with the reflections and vanish on the orthogonal
  complements of the tangent spaces;
* (`continuous_lift`) the lifts are continuous. -/
structure IsPointReading {r : ℕ} (Q : Set (Canon.TopologicalSimplex a.len))
    (ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ))
    (h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
      (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ))
    (hM : k ≤ M) (hr : k ≤ r) : Prop where
  links : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
    ∀ q, M ≤ q → e q = 0
  base : ∀ x ∈ doubleOn σ univ, ∀ q, N ≤ q → x.1.1 q = 0
  vec : ∀ x v u, IsLiftOver σ x v u → ∀ (d : Fin n) q, N ≤ q → (v.2 d).1 q = 0
  bound : ∀ (j : Fin (k + 1)) x v u, IsLiftOver σ x v u → x.2 ∈ Q →
    ∀ w ∈ pointWalls ω x u j, linkLift k r (linkRead k r w.2.1) = w.2.1 ∧
      linkLift k r (linkRead k r w.2.2) = w.2.2
  slides : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q → timeParam x ∈ O → HasSlides ω x u c
  smooth : ∀ j, IsSmoothFamily (doubleOn σ Q) (ι j)
  offset : ∀ j, ∀ x ∈ doubleOn σ Q,
    ι j x = ι j (foldOne x) ∧ IsPointOffset σ ω j hM hr x (ι j x)
  lift : ∀ (j : Fin (k + 1)) x v u, IsLiftOver σ x v u → x.2 ∈ Q → ∀ (e : Fin M → ℝ) b o,
    ((extendZero M e, ((0 : ℕ → ℝ), b)), o) ∈ pointWalls ω x u j →
      h j (foldOne x, ι j x e) (projLinear n N (boxComb (k + 1) v.2 b)) = linkRead k r o.2
  lift_fold : ∀ j, ∀ y ∈ offsetImages σ Q ι j, ∀ v : (Fin N → ℝ) × (Fin n → ℝ),
    h j y v = h j (foldOne y.1, y.2)
      (fun q ↦ if (q : ℕ) = 0 ∧ y.1.1.1 0 < 0 then -v.1 q else v.1 q, v.2)
  lift_flip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ x ∈ doubleOn σ Q,
    ∀ e ∈ pointLink σ j M x, ∀ v, h j (x, (linkStrataCoords hr).flip i (ι j x e)) v =
      (linkStrataCoords hr).flip i (h j (x, ι j x e) v)
  lift_zero : ∀ j, ∀ y ∈ offsetImages σ Q ι j, ∀ v,
    (∀ w ∈ verticalTangent (doubleOn σ Q) y.1,
      Product.dotForm (Fin N) (Fin n) v (projLinear n N w) = 0) → h j y v = 0
  continuous_lift : ∀ j, ContinuousOn (h j) (offsetImages σ Q ι j)

end CobordismSingularities.Collar
