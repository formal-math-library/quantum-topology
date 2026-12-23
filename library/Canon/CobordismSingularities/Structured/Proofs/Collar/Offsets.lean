import Canon.CobordismSingularities.Structured.Proofs.Collar.FamilyOn
import Canon.CobordismSingularities.Structured.Proofs.Collar.Identification
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardCoords

/-!
# Identifications by offsets of the doubles of the links

Over a point of the double of the stratum next to the wall an identification moves the doubles of
the strata of the link into one `ℝ^r`, smoothly along the link, and lifts the tangent vectors of
the double linearly to the images, which form a family of manifolds over it.  Both are compatible
with the reflections and the bands of the radial coordinates.  These data give an identification,
and an identification gives such data; in this form they can be smoothed and extended.

## Main definitions

* `CobordismSingularities.Collar.FrameClass X`: frames of the deepest bundle up to rotation.
* `CobordismSingularities.Collar.linkDoubleSet X j b`: the doubles of the strata of the link.
* `CobordismSingularities.Collar.linkFamily X u D M j`: they over a family of classes.
* `CobordismSingularities.Collar.HasBandedLinks X`: the doubles vary as banded families.
* `CobordismSingularities.Collar.doubleOn σ Q`, `pointLink σ j M x`: the points and their links.
* `CobordismSingularities.Collar.offsetImages σ Q ι j`: the images over the points.
* `CobordismSingularities.Collar.IsOffsetData σ Q ι h`: offsets with lifts over parameters in `Q`.
* `CobordismSingularities.Collar.offsetWalls σ ι h`: the walls they give.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Excision (placePoint fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls boxComb)
open CobordismSingularities.StrataSmoothing (standardCoords)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} (X : ConfigShape n (k + 1))

/-- The frames of the deepest bundle up to rotation. -/
abbrev FrameClass : Type :=
  MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (X.Frame (Fin.last k).succ)

/-- The double in `ℝ^∞` of the stratum `j` of the link over a class of frames: the sequences that
fold to its points. -/
def linkDoubleSet (j : Fin (k + 1)) (b : FrameClass X) : Set (ℕ → ℝ) :=
  {e | ∃ f, Quotient.mk _ f = b ∧ ∃ r, (fold (k - j) e, r) ∈ X.link (Fin.last k) f j}

/-- The standard coordinates of the strata of the link in `ℝ^N`. -/
abbrev linkStrataCoords {k N : ℕ} (hk : k ≤ N) : StrataSmoothing.StrataCoords (Fin N → ℝ) k :=
  standardCoords hk ∅ fun _ h ↦ h.elim

/-- The doubles in `ℝ^M` of the strata of the links over a continuous family of classes on a set
of parameters. -/
def linkFamily {P : Type*} (u : P → FrameClass X) (D : Set P) (M : ℕ) (j : Fin (k + 1)) :
    Set ((Fin M → ℝ) × P) :=
  {q | q.2 ∈ D ∧ extendZero M q.1 ∈ linkDoubleSet X j (u q.2)}

/-- The doubles of the strata of the links vary as banded families.

* (`banded`) over compact sets of classes of frames they lie in one `ℝ^M` and form banded families
  over every continuous family of these classes;
* (`wall`) the walls of a representative of a link have lower indices; a wall point, put over its
  point, is a point of the shallower stratum, and the offset and the vector are zero in the
  coordinates of the stratum and on its radial coordinate. -/
structure HasBandedLinks : Prop where
  banded : ∀ L : Set (FrameClass X), IsCompact L → ∃ M, ∃ hk : k ≤ M,
    (∀ b ∈ L, ∀ j, ∀ e ∈ linkDoubleSet X j b, ∀ q, M ≤ q → e q = 0) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : Set V)
      (u : V → FrameClass X), IsOpen D → ContinuousOn u D → MapsTo u D L →
      ∃ ε, (linkStrataCoords hk).IsBanded (fun j ↦ k - (j : ℕ)) (linkFamily X u D M) D ε
  wall : ∀ (f : X.Frame (Fin.last k).succ) (j : Fin (k + 1)) e r,
    (e, r) ∈ X.link (Fin.last k) f j → ∀ (j' : ℕ), ∀ w ∈ r.walls j',
      (∃ (h : j' < (j : ℕ)) (r' : _),
        (e + w.2.1, r') ∈ X.link (Fin.last k) f ⟨j', h.trans j.isLt⟩ ∧
        (w.2.2, 0) + boxComb (j : ℕ) r.vec w.1.2.2 ∈ Submodule.span ℝ (range r'.vec)) ∧
      ∀ q, q ∈ stratumCoords k (j : ℕ) ∨ q + (j : ℕ) = k → w.2.1 q = 0 ∧ w.2.2 q = 0

variable {X}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)

/-- The points of the doubles of the stratum next to the wall with parameters in `Q`. -/
def doubleOn (Q : Set (Canon.TopologicalSimplex a.len)) : Set (Point n a.len) :=
  {x | x.2 ∈ Q ∧ ∃ β, x ∈ classDouble σ β k}

/-- The folded point. -/
def foldOne (x : Point n a.len) : Point n a.len :=
  ((fold 1 x.1.1, x.1.2), x.2)

/-- The classes of frames over a point. -/
def pointClasses (x : Point n a.len) : Set (FrameClass X) :=
  {b | ∃ β, ∃ z ∈ liftStrata σ β, Excision.codim z.2.1 = k ∧ z.1 = foldOne x ∧
    Quotient.mk _ z.2.2 = b}

/-- The double in `ℝ^M` of the stratum `j` of the link over a point. -/
def pointLink (j : Fin (k + 1)) (M : ℕ) (x : Point n a.len) : Set (Fin M → ℝ) :=
  {e | ∃ b ∈ pointClasses σ x, extendZero M e ∈ linkDoubleSet X j b}

variable {M N r : ℕ} (Q : Set (Canon.TopologicalSimplex a.len))
  (ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ))
  (h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ))

/-- The images of the offsets over the points with parameters in `Q`. -/
def offsetImages (j : Fin (k + 1)) : Set (Point n a.len × (Fin r → ℝ)) :=
  {y | y.1 ∈ doubleOn σ Q ∧ ∃ e ∈ pointLink σ j M y.1, y.2 = ι j y.1 e}

/-- Offsets of the doubles of the links with lifts of the tangent vectors, over the points with
parameters in `Q`.

* (`links`, `base`) the coordinates suffice;
* (`smooth`, `injOn`, `immersive`) the offsets are a continuous family of smooth maps, injective
  and immersive on the doubles;
* (`fold`, `lift_fold`) they depend on the folded point alone;
* (`support`, `flip`, `sign`) they respect the coordinates and signs of the strata;
* (`bands`) within a width they commute with the moves of the radial coordinates and with the
  projections to the deeper strata, the lifts being constant along the moves, without radial
  component and compatible with the projections;
* (`family`, `lift`, `continuous_lift`) the images form families of manifolds over the points on
  the parameters of `Q`, to which the lifts, continuous, take the tangent vectors;
* (`ray`) near the wall they are constant along the rays, whose vectors lift to zero. -/
structure IsOffsetData (hM : k ≤ M) (hr : k ≤ r) : Prop where
  links : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
    ∀ q, M ≤ q → e q = 0
  base : ∀ x ∈ doubleOn σ Q, ∀ q, N ≤ q → x.1.1 q = 0
  smooth : ∀ j, IsSmoothFamily (doubleOn σ Q) (ι j)
  injOn : ∀ j, ∀ x ∈ doubleOn σ Q, InjOn (ι j x) (pointLink σ j M x)
  immersive : ∀ j, ∀ x ∈ doubleOn σ Q, ∀ e ∈ pointLink σ j M x,
    ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) e),
      fderiv ℝ (ι j x) e v = 0 → v = 0
  fold : ∀ j, ∀ x ∈ doubleOn σ Q, ∀ e ∈ pointLink σ j M x, ι j x e = ι j (foldOne x) e
  lift_fold : ∀ j, ∀ y ∈ offsetImages σ Q ι j, ∀ v : (Fin N → ℝ) × (Fin n → ℝ),
    h j y v = h j (foldOne y.1, y.2)
      (fun q ↦ if (q : ℕ) = 0 ∧ y.1.1.1 0 < 0 then -v.1 q else v.1 q, v.2)
  support : ∀ j, ∀ x ∈ doubleOn σ Q, ∀ e ∈ pointLink σ j M x,
    (linkStrataCoords hr).proj j (ι j x e) = ι j x e ∧
      ∀ v, (linkStrataCoords hr).proj j (h j (x, ι j x e) v) = h j (x, ι j x e) v
  flip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ x ∈ doubleOn σ Q,
    ∀ e ∈ pointLink σ j M x,
      ι j x ((linkStrataCoords hM).flip i e) = (linkStrataCoords hr).flip i (ι j x e) ∧
      ∀ v, h j (x, (linkStrataCoords hr).flip i (ι j x e)) v =
        (linkStrataCoords hr).flip i (h j (x, ι j x e) v)
  sign : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ x ∈ doubleOn σ Q,
    ∀ e ∈ pointLink σ j M x, 0 ≤ (linkStrataCoords hM).radial i e →
      0 ≤ (linkStrataCoords hr).radial i (ι j x e)
  bands : ∃ ε : Point n a.len → ℝ, ContinuousOn ε (doubleOn σ Q) ∧
    (∀ x ∈ doubleOn σ Q, 0 < ε x) ∧
    ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ x ∈ doubleOn σ Q,
      ∀ e ∈ pointLink σ j M x,
      (ε x ≤ |(linkStrataCoords hM).radial i e| →
        ε x ≤ |(linkStrataCoords hr).radial i (ι j x e)|) ∧
      (|(linkStrataCoords hM).radial i e| < ε x →
        (linkStrataCoords hM).proj i.succ e ∈ pointLink σ i.succ M x ∧
        ι i.succ x ((linkStrataCoords hM).proj i.succ e) =
          (linkStrataCoords hr).proj i.succ (ι j x e) ∧
        (∀ c : ℝ, |c| < ε x → (linkStrataCoords hM).slide i c e ∈ pointLink σ j M x ∧
          ι j x ((linkStrataCoords hM).slide i c e) =
            (linkStrataCoords hr).slide i c (ι j x e) ∧
          h j (x, (linkStrataCoords hr).slide i c (ι j x e)) = h j (x, ι j x e)) ∧
        ∀ v, (linkStrataCoords hr).radial i (h j (x, ι j x e) v) = 0 ∧
          (linkStrataCoords hr).proj i.succ (h j (x, ι j x e) v) =
            h i.succ (x, (linkStrataCoords hr).proj i.succ (ι j x e)) v)
  family : ∀ j : Fin (k + 1),
    IsFamilyOverOn (n - k) (k - (j : ℕ)) (doubleOn σ univ) (offsetImages σ univ ι j) Q
  lift : ∀ j, ∀ y ∈ offsetImages σ Q ι j, ∀ v ∈ verticalTangent (doubleOn σ Q) y.1,
    (v, h j y (projLinear n N v)) ∈ overTangent (offsetImages σ Q ι j) y
  continuous_lift : ∀ j, ContinuousOn (h j) (offsetImages σ Q ι j)
  ray : ∀ q₀ ∈ σ.family.intervals.box, q₀.2 ∈ Q → ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ doubleOn σ Q, timeParam x ∈ O → |x.1.1 0| < c →
      let x₀ : Point n a.len := ((Function.update x.1.1 0 0, x.1.2), x.2)
      ∀ j, ∀ e ∈ pointLink σ j M x₀, ι j x e = ι j x₀ e ∧
        h j (x, ι j x e) = h j (x₀, ι j x e) ∧
        ∀ v : (Fin N → ℝ) × (Fin n → ℝ), v.2 = 0 → (∀ q : Fin N, (q : ℕ) ≠ 0 → v.1 q = 0) →
          h j (x, ι j x e) v = 0

/-- The walls of offsets: over the moved folded point `z` and a frame, to a point and a vector of
a link its offset and the derivative plus the lift of the combination of the frame, in the
coordinates of the link. -/
def offsetWalls (z : Point n a.len) (u : X.Frame (Fin.last k).succ) : Walls n :=
  fun j' ↦ {w | ∃ hj : j' < k + 1, ∃ β, ∃ zS ∈ liftStrata σ β,
    z = ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) ∧ zS.2.2 = u ∧
    ∃ rep, (w.1.1, rep) ∈ X.link (Fin.last k) u ⟨j', hj⟩ ∧
      w.1.2 ∈ Submodule.span ℝ (range rep.vec) ∧
    ∃ e U : Fin M → ℝ, w.1.1 = extendZero M e ∧ w.1.2.1 = extendZero M U ∧
      w.2 = (linkEmb (k + 1) k (extendZero r (ι ⟨j', hj⟩ zS.1 e)),
        linkEmb (k + 1) k (extendZero r (fderiv ℝ (ι ⟨j', hj⟩ zS.1) e U +
          h ⟨j', hj⟩ (zS.1, ι ⟨j', hj⟩ zS.1 e)
            (projLinear n N (boxComb (k + 1) zS.2.1.2 w.1.2.2)))))}

end CobordismSingularities.Collar
