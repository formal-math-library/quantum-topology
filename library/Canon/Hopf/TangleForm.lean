/-
The linear form of a tangle diagram in the modules of a ribbon Hopf algebra, and Lyubashenko's
link invariant for a 3-modular Hopf algebra.
-/
import Canon.Diagram.BottomTangle
import Canon.Hopf.LMinus
import Canon.Hopf.ThreeModular
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Lyubashenko's link invariant for a 3-modular Hopf algebra

Let `A` be a Hopf algebra over `k` with antipode `S`, a two-tensor `R` and an element `κ`; for a
ribbon Hopf algebra `(A, R, κ)` the two-tensor `R` is a universal R-matrix and `κ` is the
balancing group-like element, `κ x κ⁻¹ = S² x`.  A module `V` of `A` with a basis is given by a
matrix representation `ρ`.  A sliced tangle diagram whose strands are coloured by `V` then stands
for a linear map between tensor products of copies of `V` and of its dual, built from the
braiding, which is the action of `R` followed by the flip, and from the four evaluation and
coevaluation maps of `V`.

* `Hopf.strandWeight`, `Hopf.legPair`, `Hopf.pieceWeight`, `Hopf.rowWeight`: the matrix entries of
  the maps attached to the pieces and to the rows of a diagram.
* `Hopf.tangleForm ρ R κ w`: the linear form attached to a diagram `w` without upper ends, as a
  function on the basis of its source.
* `Hopf.dualCoeff ρ a b`: a matrix coefficient of the dual module.
* `Hopf.IsLyubashenkoValue k R κ α T m z`: for a 3-modular Hopf algebra `(A, R, κ)` and an
  invariant linear form `α` on `A` that the antipode of the coend fixes, the scalar `z` is the
  value at `α` of the form that a diagram `T` of a bottom tangle with `m` components induces on
  the `m`-th tensor power of the coend.

A state of a strand at a horizontal line is a pair of a direction (`true` for upwards) and a basis
index.  Diagrams are read from the bottom to the top.

## The number of a tangle

The definition of `Hopf.IsLyubashenkoValue` is written on the dual space of `A` and with matrices.
In detail:

* `(A, R, κ)` is 3-modular (`Hopf.IsThreeModular`); in particular it is a ribbon Hopf algebra, and
  the category `C` of its finite-dimensional modules is a ribbon category.  The dual space of `A`,
  with the matrix coefficients, is the coend `F` of `C` (`Hopf.FDRep.isDualCoend_modulesCoendLeg`).
* `α` is a linear form on `A` with `α (x y) = α (y S² x)` for all `x`, `y`: these are the invariant
  elements of `F`, the morphisms from the unit object to `F` (Proposition 3.7.1 of the cited paper).
* `α ∘ γ_U = α` for the antipode `γ_U = Hopf.dualBraidedAntipode R` of the braided Hopf algebra dual
  to `F`: the antipode `γ_F` of `F` fixes `α`, the hypothesis of Proposition 7.2.1.
* `T` is a sliced diagram of a bottom tangle `T_L` (`Diagram.Sliced.IsBottomTangle`): each component
  of a diagram of `L` is cut at one point and its two loose ends are moved to the bottom line, so
  that the diagram of `L`, with its blackboard framing, is the closure of `T`.  The `j`-th component
  runs from the end `2 j + 1` to the end `2 j`.  Every framed link is the closure of such a tangle
  (`Diagram.Sliced.IsClosureLink` relates a word to the link), and the link is not an argument.
* Colour the strands by a module `V` with a basis, given by a matrix representation `ρ`: the end
  `2 j` carries the dual module `X = V*` and the end `2 j + 1` carries `X∨ = V`.  The morphism
  `Φ(T_L; X, …, X)` from `(X ⊗ X∨)^{⊗ m}` to the unit object is the linear form
  `Hopf.tangleForm ρ R κ T` of the coloured diagram: these are the values of the ribbon functor on
  the tangle that `T` draws (`Hopf.exists_cutTangle_apply_eq_tangleForm`).
* The canonical map `i_X : X ⊗ X∨ → F` sends `eᵃ ⊗ e_b` to the matrix coefficient
  `Hopf.dualCoeff ρ a b` of `X`.  The forms `Φ(T_L; X, …, X)` factor through these maps, for every
  `V` at once: there is a multilinear form `Ψ` on `m` copies of `F` whose value at matrix
  coefficients is the value of `Hopf.tangleForm` at the corresponding basis vector.  The matrix
  coefficients span `F`, so `Ψ` is unique: it is the linear map of the morphism
  `Φ(T_L) : F^{⊗ m} → I`.  The number is `Ψ (α, …, α)`.

That the number depends on `L` and `α` only is Proposition 7.2.1 of the cited paper, which calls it
`τ(L, α)`; that independence is a theorem and not part of the definition.
-/

open TensorProduct

namespace Hopf

section Form

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-- The weight of a strand that crosses a row of a diagram and carries an element of the Hopf
algebra, as a linear form in that element.  The strand has the state `x` at its lower end and the
state `y` at its upper end.  If both are directed upwards the strand carries the module `V` of
`ρ`, and the weight of `a` is the entry of `ρ a` from the basis vector `x.2` to the basis vector
`y.2`.  If both are directed downwards it carries the dual module, on which `a` acts by the
transpose of `ρ (S a)`, and the weight of `a` is the entry of `ρ (S a)` from `y.2` to `x.2`.
Otherwise the weight is zero. -/
def strandWeight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (x y : Bool × Fin n) : A →ₗ[k] k :=
  if x.1 = true ∧ y.1 = true then Matrix.entryLinearMap k k y.2 x.2 ∘ₗ ρ.toLinearMap
  else if x.1 = false ∧ y.1 = false then
    Matrix.entryLinearMap k k x.2 y.2 ∘ₗ ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k
  else 0

/-- The value `(φ ⊗ ψ)(T) = ∑ φ (T') ψ (T'')` of a pair of linear forms on a two-tensor
`T = ∑ T' ⊗ T''`. -/
def legPair (φ ψ : A →ₗ[k] k) (T : A ⊗[k] A) : k :=
  LinearMap.mul' k k (TensorProduct.map φ ψ T)

/-- The matrix entry of the map attached to an elementary piece, for the states `l` of its lower
ends and `u` of its upper ends, listed from left to right.

* A vertical strand is the identity.
* At a crossing the two strands carry the two legs of `R`, at a `crossPos`, or of `R⁻¹`, at a
  `crossNeg`: the overpassing strand carries the first leg and the underpassing strand the second
  one.  For two strands directed upwards a `crossPos` is thus the action of `R` followed by the
  flip, and a `crossNeg` is the inverse of that map.
* A maximum is a pairing of its two lower ends: the evaluation of the dual module on the module
  when its left end is directed downwards, and `v ⊗ ξ ↦ ξ (κ v)` when it is directed upwards.
* A minimum is a copairing on its two upper ends: the canonical element `∑ eᵢ ⊗ eⁱ` when its left
  end is directed upwards, and `∑ eⁱ ⊗ κ⁻¹ eᵢ` when it is directed downwards.

All other combinations of directions, and lists of the wrong lengths, have entry zero. -/
noncomputable def pieceWeight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A) :
    Diagram.Elementary → List (Bool × Fin n) → List (Bool × Fin n) → k
  | Diagram.Elementary.id, [x], [y] => strandWeight ρ x y 1
  | Diagram.Elementary.crossPos, [x₀, x₁], [y₀, y₁] =>
    legPair (strandWeight ρ x₀ y₁) (strandWeight ρ x₁ y₀) R
  | Diagram.Elementary.crossNeg, [x₀, x₁], [y₀, y₁] =>
    legPair (strandWeight ρ x₁ y₀) (strandWeight ρ x₀ y₁) (Ring.inverse R)
  | Diagram.Elementary.max, [x₀, x₁], [] =>
    if x₀.1 = true ∧ x₁.1 = false then ρ κ x₁.2 x₀.2
    else if x₀.1 = false ∧ x₁.1 = true then (if x₀.2 = x₁.2 then 1 else 0)
    else 0
  | Diagram.Elementary.min, [], [y₀, y₁] =>
    if y₀.1 = true ∧ y₁.1 = false then (if y₀.2 = y₁.2 then 1 else 0)
    else if y₀.1 = false ∧ y₁.1 = true then ρ (HopfAlgebra.antipode k κ) y₁.2 y₀.2
    else 0
  | _, _, _ => 0

/-- The matrix entry of the map attached to a row of elementary pieces, the tensor product of the
maps of its pieces, for the states `l` of the lower ends and `u` of the upper ends of the row:
the product of the entries of the pieces, each taken at the states of its own ends. -/
noncomputable def rowWeight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A) :
    List Diagram.Elementary → List (Bool × Fin n) → List (Bool × Fin n) → k
  | [], l, u => if l = [] ∧ u = [] then 1 else 0
  | e :: s, l, u =>
    pieceWeight ρ R κ e (l.take (e.ends false)) (u.take (e.ends true)) *
      rowWeight ρ R κ s (l.drop (e.ends false)) (u.drop (e.ends true))

/-- The linear form attached to a sliced tangle diagram `w` without upper ends, whose strands are
coloured by the module `V` of the matrix representation `ρ` of a ribbon Hopf algebra: its value
on the basis vector given by the states `l` of the lower ends of `w`.  The diagram is read from
the bottom to the top.  A strand that is directed upwards stands for `V` and one that is directed
downwards for the dual module, on which `a` acts by the transpose of `ρ (S a)`; a `crossPos` is
the braiding, the action of `R` followed by the flip; maxima and minima are the evaluations and
coevaluations of `V`, in which the balancing element `κ` enters as prescribed by
`Hopf.pieceWeight`.  The value is the sum, over the states of all strands at all horizontal lines
between the rows, of the products of the entries of the rows; the empty diagram has the value `1`.
A state fixes the direction of a strand, so a closed component is summed over its two directions.

The form is written for any two-tensor `R` and any element `κ`.  Outside the ribbon Hopf algebras
it has these defaults: the inverse of `R` at a `crossNeg` is `Ring.inverse R`, which is `0` when
`R` is not invertible, and the inverse of `κ` at a minimum is `S κ`.  The value is `0` on a list
of states whose length is not the number of lower ends of `w`, and for a word with upper ends. -/
noncomputable def tangleForm (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Diagram.Elementary)) : List (Bool × Fin n) → k :=
  w.foldl
    (fun G s l => ∑ u : Fin (Diagram.simpleEnds s true) → Bool × Fin n,
      rowWeight ρ R κ s l (List.ofFn u) * G (List.ofFn u))
    (fun u => if u = [] then 1 else 0)

/-- The matrix coefficient `x ↦ ⟨x eᵃ, e_b⟩` of the dual of the module `V` of the matrix
representation `ρ`, where `(eᵃ)` is the basis dual to the basis `(e_b)` of `V`: it sends `x` to
the entry of `ρ (S x)` from `e_b` to `e_a`. -/
def dualCoeff (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin n) : A →ₗ[k] k :=
  Matrix.entryLinearMap k k a b ∘ₗ ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k

end Form

section Value

variable (k : Type*) {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The scalar `z` is the number `φ(T_L, α)` that the source attaches to a tangle `T_L` of a framed
link `L`, for the category `C` of finite-dimensional modules of a 3-modular Hopf algebra `(A, R, κ)`
and an invariant element `α` of the coend `F` of `C` with `γ_F(α) = α`.  The number depends only on
the framed link and on `α`: bottom tangles with isotopic closures have the same number
(`Hopf.isLyubashenkoValue_iff_of_isotopicB`).

That this is the construction of the source is `Hopf.isLyubashenkoValue_iff_exists_coendMorphism`:
the morphisms `Φ(T_L; X₁, …, X_m)` that the ribbon functor of `C` assigns to a tangle cut out of the
link that `T` draws factor through the maps `i_X : X ⊗ X∨ ⟶ F` as one morphism
`Φ(T_L) : F^{⊗ m} ⟶ 𝟙`, and `z` is `Φ(T_L) ∘ α^{⊗ m}`.

The definition takes the dual space of `A` for `F`, the matrix coefficients `Hopf.dualCoeff` for
`i_X`, and for `Φ(T_L)` the multilinear form `Ψ` whose values on them are those of
`Hopf.tangleForm`.  The diagram `T` is a sliced diagram of the bottom tangle `T_L`, whose closure is
`L`; its `j`-th component runs from the end `2 j + 1` to the end `2 j`.

See more: lyubashenko-invariants-mcg p.54
Convention: φ(T_L, α) as a relation on the tangle T_L itself, τ(L, α) being its value by 7.2.1; C = A-mod; T_L is a sliced diagram read upwards, crossPos the braiding; u₀^{2a} are κ, κ⁻¹ at maxima, minima; α invariant as in 3.7.1 (v); γ_F α = α is α ∘ γ_U = α on A*; Φ(T_L) is the unique multilinear Ψ on F = A*. -/
def IsLyubashenkoValue [Module.Finite k A] (R : A ⊗[k] A) (κ : A) (α : A →ₗ[k] k)
    (T : List (List Diagram.Elementary)) (m : ℕ) (z : k) : Prop :=
  IsThreeModular k R κ ∧
    (∀ x y : A, α (x * y) = α (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x))) ∧
    α ∘ₗ dualBraidedAntipode R = α ∧ Diagram.Sliced.IsBottomTangle T m ∧
    ∃ Ψ : MultilinearMap k (fun _ : Fin m => Module.Dual k A) k,
      (∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
        tangleForm ρ R κ T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
          Ψ fun j => dualCoeff ρ (a j) (b j)) ∧
      z = Ψ fun _ => α

end Value

end Hopf
