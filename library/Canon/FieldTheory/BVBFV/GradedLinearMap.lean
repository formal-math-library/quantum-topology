/-
Linear maps of graded spaces, and their action on formal functions.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional
import Mathlib.Algebra.DirectSum.Module

/-!
# Linear maps of graded spaces

A linear map of graded spaces that shifts the degrees of coordinates by `s` acts on the formal
functions of its target.  For `s = 0` a function can be composed with it.  A map of a graded space
to itself is a linear vector field, and gives a derivation.

## Main definitions

* `BVBFV.GradedLinearMap W' W s`: the linear maps from `W'` to `W` that raise the degrees of
  coordinates by `s`.
* `BVBFV.GradedLinearMap.comap L F`: the composite `F ∘ L`.
* `BVBFV.GradedLinearMap.derivation L F`: the derivation given by a linear vector field.
-/

universe u w u'

open scoped DirectSum

noncomputable section

namespace BVBFV

/-- The vectors whose coordinates have degree `m`: the direct sum of the homogeneous parts of that
degree. -/
abbrev GradedSpace.degreePart (W : GradedSpace.{u}) (m : ℤ) : Type u :=
  ⨁ i : {i // W.degree i = m}, W.space i

open Classical in
/-- A linear map to a homogeneous part, as a map to the vectors of its degree. -/
def toDegreePart {W : GradedSpace.{u}} {m : ℤ} {X : Type u'} {_ : AddCommGroup X}
    {_ : Module ℝ X} (i : W.Index) (h : W.degree i = m) (φ : X →ₗ[ℝ] W.space i) :
    X →ₗ[ℝ] W.degreePart m :=
  DirectSum.lof ℝ {i // W.degree i = m} (fun i => W.space i) ⟨i, h⟩ ∘ₗ φ

/-- A **linear map of graded spaces** that raises the degrees of coordinates by `s`: on each
homogeneous part of the source, a linear map to the vectors of the target whose coordinates have a
degree larger by `s`.  A vector has the negative of the degree of its coordinate, so in the degrees
of vectors the map has degree `-s`.

See more: loday-vallette-algebraic-operads p.35
See more: standard textbooks
Convention: the family of maps `V_n → W_{n+r}` for `r = s`, with `V_n` the direct sum of the parts of degree `n`, the degree being that of the coordinates; in the degrees of vectors, the negatives of these, `r = -s`; linear over the reals. -/
structure GradedLinearMap (W' : GradedSpace.{u'}) (W : GradedSpace.{u}) (s : ℤ) where
  /-- The linear map on each homogeneous part. -/
  toFun : ∀ i, W'.space i →ₗ[ℝ] W.degreePart (W'.degree i + s)

variable {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {R : Type w} [CommRing R] {s : ℤ}

open Classical in
/-- The sum of the values of `g` on the homogeneous components of the image of a homogeneous
vector. -/
def GradedLinearMap.sumImage (L : GradedLinearMap W' W s) (x : W'.Point) (g : W.Point → R) : R :=
  DFinsupp.sum (L.toFun x.1 x.2) fun i v => g ⟨i, v⟩

/-- The composite `F ∘ L` of a formal function with a linear map of degree zero: on a list, the
value of `F` on the list of the images, extended linearly. -/
def GradedLinearMap.comap (L : GradedLinearMap W' W 0) (F : List W.Point → R) :
    List W'.Point → R
  | [] => F []
  | x :: l => L.sumImage x fun y => L.comap (fun k => F (y :: k)) l

/-- The **derivation** of formal functions given by a linear vector field `L` that raises degrees
of coordinates by `s`: on a list, the sum over the entries of the value with that entry replaced by
its image, with the sign of moving `L` past the entries before it.

See more: cmr-perturbative-quantum-gauge p.41
See more: standard textbooks
Convention: one linear vector field, such as `∫ d𝔸 δ/δ𝔸` in the source's formula, without the factor that stands there; derivatives act from the left, so the sign is that of the parity of `s` times the degree of the preceding entries. -/
def GradedLinearMap.derivation (L : GradedLinearMap W W s) (F : List W.Point → R) :
    List W.Point → R
  | [] => 0
  | x :: l => L.sumImage x (fun y => F (y :: l)) +
      koszulSign R s (W.degree x.1) * L.derivation (fun k => F (x :: k)) l

end BVBFV
