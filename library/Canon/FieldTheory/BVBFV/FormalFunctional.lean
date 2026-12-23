/-
Formal functions on a graded space, given by their multilinear coefficients.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

/-!
# Formal functions on a graded space

A graded space is a family of real vector spaces, each with an integer degree: the ghost number
of the linear coordinate on it.  Coordinates of odd degree anticommute.  The fields of a gauge
theory in the BV-BFV formalism form such a space, and so do its residual fields.

A formal function `F` on a graded space is recorded by its Taylor coefficients.  For homogeneous
vectors `x₁, …, xₙ` introduce parameters `t₁, …, tₙ`, the parity of `tₖ` being that of the degree
of `xₖ`; the value of the function on the list `[x₁, …, xₙ]` is the coefficient of
`t₁ t₂ ⋯ tₙ` in `F (t₁ x₁ + ⋯ + tₙ xₙ)`, with the parameters written to the left of everything.
These values are multilinear and graded symmetric, and every multilinear graded symmetric family
is the family of coefficients of one formal function.

Derivatives are taken from the left: the coefficients of `∂F/∂x` at `l` are those of `F` at
`x :: l`.

## Main definitions

* `BVBFV.GradedSpace`: a graded space, with the points `GradedSpace.Point` its homogeneous
  vectors.
* `BVBFV.formalFunctions W R`: the formal functions on `W` with values in `R`.
* `BVBFV.HasDegree m f`: the function `f` is homogeneous of degree `m`.
* `BVBFV.mul f g`: the product of functions.
* `BVBFV.exponential f h`: the exponential of a function without constant term.
* `BVBFV.GradedMap`: linear maps of graded spaces shifting the degree.
* `BVBFV.comap L f`: the function `F ∘ L`.
* `BVBFV.derivation L f`: the derivation given by a linear vector field.
-/

universe u w u'

noncomputable section

namespace BVBFV

/-- A graded space: real vector spaces `space i` indexed by `Index`, each with the degree (ghost
number) `degree i` of the linear coordinate on it.

See more: cmr-perturbative-quantum-gauge p.27
See more: standard textbooks
Convention: the space is given by its homogeneous parts, several of which may share a degree; the degree recorded is that of the coordinate. -/
structure GradedSpace where
  /-- The index of the homogeneous parts. -/
  Index : Type u
  /-- The homogeneous parts. -/
  space : Index → Type u
  [addCommGroup : ∀ i, AddCommGroup (space i)]
  [module : ∀ i, Module ℝ (space i)]
  /-- The degree of the coordinate on a homogeneous part. -/
  degree : Index → ℤ

instance (W : GradedSpace.{u}) (i : W.Index) : AddCommGroup (W.space i) := W.addCommGroup i

instance (W : GradedSpace.{u}) (i : W.Index) : Module ℝ (W.space i) := W.module i

/-- A homogeneous vector of a graded space.

See more: cmr-perturbative-quantum-gauge p.42
See more: standard textbooks
Convention: a vector together with the index of its homogeneous part. -/
abbrev GradedSpace.Point (W : GradedSpace.{u}) : Type u :=
  Σ i, W.space i

/-- The degree of a list of homogeneous vectors: the sum of the degrees of their coordinates. -/
def GradedSpace.listDegree (W : GradedSpace.{u}) (l : List W.Point) : ℤ :=
  (l.map fun x => W.degree x.1).sum

/-- The Koszul sign `(-1) ^ (a b)` of exchanging coordinates of degrees `a` and `b`, in a
ring `R`. -/
def koszulSign (R : Type w) [Ring R] (a b : ℤ) : R :=
  (((a * b).negOnePow : ℤˣ) : ℤ)

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]

variable (W R) in
/-- The **formal functions** on the graded space `W` with values in the commutative algebra `R`:
the functions of finite lists of homogeneous vectors that are linear in every entry and change by
`(-1) ^ (a b)` when two neighbouring entries of degrees `a` and `b` are exchanged.  The value on
`[x₁, …, xₙ]` is the coefficient of `t₁ ⋯ tₙ` in the function at `∑ tₖ xₖ`, the parameter `tₖ`
having the parity of the degree of `xₖ` and standing on the left.

See more: cdm-vassiliev-book p.474
See more: loday-vallette-algebraic-operads p.447
See more: standard textbooks
Convention: sources differ on the constant term: `n ≥ 0` here, so functions need not vanish at `0`; `W` graded, of any dimension, no differential; values in `R`; a function is its family of multilinear Taylor coefficients, no convergence or continuity; parameters to the left; degrees are those of coordinates. -/
def formalFunctions : Submodule R (List W.Point → R) where
  carrier := {f |
    (∀ (pre post : List W.Point) (i : W.Index) (v v' : W.space i),
      f (pre ++ ⟨i, v + v'⟩ :: post) = f (pre ++ ⟨i, v⟩ :: post) + f (pre ++ ⟨i, v'⟩ :: post)) ∧
    (∀ (pre post : List W.Point) (i : W.Index) (c : ℝ) (v : W.space i),
      f (pre ++ ⟨i, c • v⟩ :: post) = c • f (pre ++ ⟨i, v⟩ :: post)) ∧
    ∀ (pre post : List W.Point) (x y : W.Point),
      f (pre ++ x :: y :: post) =
        koszulSign R (W.degree x.1) (W.degree y.1) * f (pre ++ y :: x :: post)}
  add_mem' := by
    rintro f g ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩
    refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
    · simp only [Pi.add_apply, h₁, k₁]; abel
    · simp only [Pi.add_apply, h₂, k₂, smul_add]
    · rw [Pi.add_apply, Pi.add_apply, h₃, k₃, mul_add]
  zero_mem' := ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  smul_mem' := by
    rintro a f ⟨h₁, h₂, h₃⟩
    refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h₁, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [h₂, Algebra.mul_smul_comm]
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [h₃]; ring

variable (W R) in
/-- Another name of `formalFunctions`. -/
abbrev formalFunctionals : Submodule R (List W.Point → R) :=
  formalFunctions W R

/-- The function `f` is homogeneous of degree `m`: it vanishes on the lists whose degrees do not
add up to `m`. -/
def HasDegree (m : ℤ) (f : List W.Point → R) : Prop :=
  ∀ l, W.listDegree l ≠ m → f l = 0

/-- All the ways to divide a list into a sublist and the complementary sublist, each with the
Koszul sign of the permutation that moves the first sublist to the front. -/
def splits (R : Type w) [Ring R] : List W.Point → List (List W.Point × List W.Point × R)
  | [] => [([], [], 1)]
  | x :: l => (splits R l).flatMap fun s =>
      [(x :: s.1, s.2.1, s.2.2),
       (s.1, x :: s.2.1, koszulSign R (W.degree x.1) (W.listDegree s.1) * s.2.2)]

/-- The product of two formal functions: its coefficient on a list is the sum, over the divisions
of the list into two sublists, of the Koszul sign times the coefficient of the first factor on
the first sublist times that of the second factor on the second.

See more: cmr-perturbative-quantum-gauge p.42
See more: standard textbooks
Convention: the scalar coefficients are moved out without a sign, the parameters standing to the left. -/
def mul (f g : List W.Point → R) : List W.Point → R := fun l =>
  ((splits R l).map fun s => s.2.2 * (f s.1 * g s.2.1)).sum

/-- The constant function `1`. -/
def one : List W.Point → R := fun l => if l.length = 0 then 1 else 0

/-- The powers of a formal function for `BVBFV.mul`. -/
def pow (f : List W.Point → R) : ℕ → List W.Point → R
  | 0 => one
  | m + 1 => mul f (pow f m)

/-- The exponential `∑ fᵐ / m!` of the part without constant term of a formal function; on a list
of length `n` only the powers up to `n` are non-zero.

See more: cmr-perturbative-quantum-gauge p.42
See more: standard textbooks
Convention: the constant term is dropped, so the value on the empty list is `1`; a constant factor is always written outside. -/
def exp (f : List W.Point → R) : List W.Point → R := fun l =>
  ∑ m ∈ Finset.range (l.length + 1),
    ((m.factorial : ℝ)⁻¹) • pow (fun k => if k.length = 0 then 0 else f k) m l

/-- The **exponential** `∑ fᵐ / m!` of a formal function `f` without constant term; on a list of
length `n` only the powers up to `n` are non-zero.

See more: cmr-perturbative-quantum-gauge p.42
See more: standard textbooks
Convention: for exponents that vanish on the empty list, as those of the sources do; a constant factor is always written outside. -/
def exponential (f : List W.Point → R) (_ : f [] = 0) : List W.Point → R := fun l =>
  ∑ m ∈ Finset.range (l.length + 1), ((m.factorial : ℝ)⁻¹) • pow f m l

/-- A linear map of graded spaces that raises degrees by `s`: for each homogeneous part of the
source, finitely many linear maps to parts whose degree is larger by `s`.  The image of a vector
is the sum of its images under these.

See more: cmr-perturbative-quantum-gauge p.27
See more: standard textbooks
See more: loday-vallette-algebraic-operads p.35
Convention: with exactly one component on each part these are the families of maps `V_n → W_{n+r}` (proved); wider: a part may have several components, a formal sum of which only the sum is used (proved); linearity is over the reals and each homogeneous part goes to finitely many parts; maps with several components into one part act by their sum; the components are the terms of a sum: only the sum is used, and with one part in each degree it is one linear map on each part. -/
structure GradedMap (W' : GradedSpace.{u'}) (W : GradedSpace.{u}) (s : ℤ) where
  /-- The components of the map on each homogeneous part. -/
  components : ∀ i, List (Σ j, W'.space i →ₗ[ℝ] W.space j)
  /-- Every component raises the degree by `s`. -/
  degree_eq : ∀ i, ∀ c ∈ components i, W.degree c.1 = W'.degree i + s

variable {W' : GradedSpace.{u'}} {s : ℤ}

/-- The images of a homogeneous vector under the components of a graded map. -/
def GradedMap.apply (L : GradedMap W' W s) (x : W'.Point) : List W.Point :=
  (L.components x.1).map fun c => ⟨c.1, c.2 x.2⟩

/-- The lists obtained from a list by choosing for every entry one of its images. -/
def GradedMap.choices (L : GradedMap W' W s) : List W'.Point → List (List W.Point)
  | [] => [[]]
  | x :: l => (L.apply x).flatMap fun y => (L.choices l).map fun r => y :: r

/-- The composite `F ∘ L` of a formal function with a linear map of degree zero: on a list, the
sum of the values of `F` over the choices of one component image for each entry. -/
def comap (L : GradedMap W' W 0) (f : List W.Point → R) : List W'.Point → R := fun l =>
  ((L.choices l).map f).sum

/-- The auxiliary recursion for `BVBFV.derivation`: `pre` is the part of the list already passed. -/
def derivationAux (L : GradedMap W W s) (f : List W.Point → R) :
    List W.Point → List W.Point → R
  | _, [] => 0
  | pre, x :: l =>
      koszulSign R s (W.listDegree pre) * ((L.apply x).map fun y => f (pre ++ y :: l)).sum +
        derivationAux L f (pre ++ [x]) l

/-- The derivation of formal functions given by a linear vector field `L` that raises degrees of
coordinates by `s`: on a list, the sum over the entries of the value with that entry replaced by
its image, with the sign of moving `L` past the entries before it.

See more: cmr-perturbative-quantum-gauge p.41
See more: standard textbooks
Convention: derivatives act from the left, so the sign is that of the parity of `s` times the degree of the preceding entries. -/
def derivation (L : GradedMap W W s) (f : List W.Point → R) : List W.Point → R :=
  derivationAux L f []

end BVBFV
