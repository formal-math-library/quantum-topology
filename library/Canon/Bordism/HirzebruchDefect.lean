/-
The Hirzebruch defect of a p₁-structure on a closed three-manifold.
-/
import Canon.Manifold.FramingNumber
import Canon.Manifold.P1Lift

/-!
# The Hirzebruch defect of a p₁-structure

Let `α` be a p₁-structure on a closed oriented three-manifold `M` and `W` a compact oriented
four-manifold bounded by `M`.  The outward normal and `α` trivialise the complexified tangent
bundle of `W` along the boundary, and `p₁(W; α)` is the first Pontryagin number of `TW` relative
to this trivialisation.  By Chern–Weil theory it is

`∫_W -tr (F ∧ F) / 8π²`

for the curvature `F` of any connection on `TW ⊗ ℂ` for which the trivialisation is parallel near
the boundary.  The Hirzebruch defect of the p₁-structure is `σ(α) = p₁(W; α) - 3 sign W`.  It tells
the p₁-structures of a connected manifold apart up to homotopy, and corrects the framing anomaly of
a quantum field theory on manifolds with p₁-structure.

A connection on `TW ⊗ ℂ` is written `∇ + i B`, with a connection `∇` on `TW` as its real part and a
field `B` of bilinear maps as its imaginary part.

## Main definitions

* `BordismB.complexCurvature`, `BordismB.complexPontryaginForm`: the curvature of `∇ + i B` and the
  form `-tr (F ∧ F) / 8π²`.
* `BordismB.IsParallelP1`: the trivialisation by the outward normal and `α` is parallel near the
  boundary.
* `BordismB.IsHirzebruchDefect α s`: the number `s` is `σ(α)`.
-/

open Set Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

section Connection

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ W]
  (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
    (fun x : W => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x))
  (B : (x : W) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ]
    TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ] TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)

/-- The field `B` of bilinear maps in the chart at `x`, at the coordinates `z`. -/
def chartBilinear (x : W) (z w b : BoundingModel) : BoundingModel :=
  tangentCoordChange ((𝓡∂ 1).prod (𝓡 3)) ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z) x
    ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z)
    (B ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z)
      (tangentCoordChange ((𝓡∂ 1).prod (𝓡 3)) x ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z)
        ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z) w)
      (tangentCoordChange ((𝓡∂ 1).prod (𝓡 3)) x ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z)
        ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z) b))

/-- The connection one-form of `∇ + i B` in the chart at `x`, at the coordinates `z`: the matrix of
`b ↦ ∇_w ∂_b + i B(w, ∂_b)`, for the coordinate vector fields `∂_b`. -/
def complexOneForm (x : W) (z w : BoundingModel) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    (boundingBasis.repr (christoffelOneForm cov x z w (boundingBasis j)) i : ℂ) +
      Complex.I * boundingBasis.repr (chartBilinear B x z w (boundingBasis j)) i

/-- The curvature `F(a, b) = (∂ₐ A) b - (∂_b A) a + [A a, A b]` at `x` of the connection `∇ + i B`,
with `A` its one-form in the chart at `x`. -/
def complexCurvature (x : W) (a b : BoundingModel) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun i j =>
    fderivWithin ℝ (fun z => complexOneForm cov B x z b i j) (range ((𝓡∂ 1).prod (𝓡 3)))
        (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) a -
      fderivWithin ℝ (fun z => complexOneForm cov B x z a i j) (range ((𝓡∂ 1).prod (𝓡 3)))
        (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) b) +
    (complexOneForm cov B x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) a *
        complexOneForm cov B x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) b -
      complexOneForm cov B x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) b *
        complexOneForm cov B x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) a)

/-- The real part of the form `-tr (F ∧ F) / 8π²` of the connection `∇ + i B` on the complexified
tangent bundle of a four-manifold, a form of top degree. -/
def complexPontryaginForm (x : W) :
    TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (32 * Real.pi ^ 2)) * ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (complexCurvature cov B x (boundingBasis (σ 0)) (boundingBasis (σ 1)) *
        complexCurvature cov B x (boundingBasis (σ 2)) (boundingBasis (σ 3))).trace.re) •
    (show BoundingModel [⋀^Fin 4]→L[ℝ] ℝ from boundingVolume)

/-- The field `B` of bilinear maps is smooth: it takes two smooth vector fields to a smooth one. -/
def IsSmoothBilinear : Prop :=
  ∀ v s : (x : W) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x,
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)).tangent ∞
        (fun x => (⟨x, v x⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) W)) →
      ContMDiff ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)).tangent ∞
        (fun x => (⟨x, s x⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) W)) →
      ContMDiff ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)).tangent ∞
        (fun x => (⟨x, B x (v x) (s x)⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) W))

end Connection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The p₁-structure `α` is smooth on the tangent bundle. -/
def IsSmoothP1 (α : P1Lift o 0) : Prop :=
  ContMDiff (𝓡 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞ fun q : TangentBundle (𝓡 3) M =>
    α.toFun q.proj (0, q.2)

/-- The coordinates in `ℂ × ℂ³` of a vector `w` tangent to the bounding manifold `W` at the point
`p` of its collar `[0, ∞) × M`, with respect to the trivialisation by the outward normal and `α`:
minus the half-line part of `w`, and the value of `α` on its part in `M`. -/
def collarValue (W : Bounding (𝓡 3) M o) (α : P1Lift o 0) (p : EuclideanHalfSpace 1 × M)
    (w : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (W.collar p)) : Fin 4 → ℂ :=
  let u : BoundingModel :=
    (mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar p).inverse w
  Fin.cons (-(u.1 0 : ℂ)) (α.toFun p.2 (0, u.2))

/-- The connection `∇ + i B` on the complexified tangent bundle of the bounding manifold `W` makes
the trivialisation by the outward normal and `α` parallel near the boundary: for some `ε > 0`, at
the points of the collar of coordinate less than `ε`, the derivative in direction `v` of the
coordinates of a smooth vector field `s` is the coordinates of `∇_v s + i B(v, s)`. -/
def IsParallelP1 (W : Bounding (𝓡 3) M o) (α : P1Lift o 0)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x))
    (B : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ]
      TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ] TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x,
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)).tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) W.carrier)) →
    ∀ (p : EuclideanHalfSpace 1 × M) (u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) p), p.1.1 0 < ε →
      letI v := mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar p u
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, Fin 4 → ℂ)
          (fun q => collarValue W α q (s (W.collar q))) p u =
        collarValue W α p (cov s (W.collar p) v) +
          Complex.I • collarValue W α p (B (W.collar p) v (s (W.collar p)))

/-- The number `s` is the **Hirzebruch defect** `σ(α) = p₁(W; α) - 3 sign W` of the p₁-structure `α`
on the closed oriented three-manifold `M`. By `BordismB.isHirzebruchDefect_iff_relativeP1Number`
this holds, for every compact oriented four-manifold `W` bounded by `M`, if and only if `s` is the
value on `[W, M]` of the first Pontryagin class of `TW` relative to `α`, an integral characteristic
class, minus three times the signature of `W`. The definition takes the relative number by
Chern–Weil theory: there are a smooth p₁-structure `β` homotopic to `α`, a compact oriented
four-manifold `W` bounded by `M`, its signature `n`, and a smooth connection `∇ + i B` on `TW ⊗ ℂ`
for which the trivialisation by the outward normal and `β` is parallel near the boundary, such that
`s` is the integral over `W` of `-tr (F ∧ F) / 8π²` minus `3 n`. For the complexification of a
framing it is the Pontryagin number `Manifold.IsFramingNumber` of the framing.

See more: blanchet-hecke-algebras-modular p.15
See more: standard textbooks
Convention: the number `σ(α)` of p.15, which the page does not define, with the sign of Kirby and Melvin for framings (some authors take `3 sign W - p₁(W; α)`); the relative number is taken by Chern–Weil theory for a smooth p₁-structure homotopic to `α`; outward normal first; a real number, with integer values. -/
def IsHirzebruchDefect [T2Space M] (α : P1Lift o 0) (s : ℝ) : Prop :=
  letI : MeasurableSpace BoundingModel := borel BoundingModel
  haveI : BorelSpace BoundingModel := ⟨rfl⟩
  ∃ (β : P1Lift o 0) (W : Bounding (𝓡 3) M o) (n : ℤ)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x))
    (B : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ]
      TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x →ₗ[ℝ] TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x),
    α.Homotopic β ∧ IsSmoothP1 β ∧ IsSignature 1 W.orientation n ∧
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ IsSmoothBilinear B ∧
    IsParallelP1 W β cov B ∧
    s = integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation (complexPontryaginForm cov B) - 3 * (n : ℝ)

end BordismB
