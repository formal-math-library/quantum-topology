/-
Framings of a linear map: bordered extensions that are bijective, the sign that compares two of
them, and their transport along a family of maps.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Framings of a linear map

Let `D` be a linear map of real vector spaces with kernel and cokernel of finite dimension.  A
border of level `(m, n)` adds `m` real unknowns and `n` real equations to `D`: it consists of
vectors `ψ₀, …, ψₘ₋₁` of the target, linear forms `Q₀, …, Qₙ₋₁` on the source and a real matrix
`M` with `n` rows and `m` columns, and it extends `D` to the map

`(u, p) ↦ (D u + ∑ pⱼ ψⱼ, Q u + M p)`

on pairs of a vector and `m` real numbers.  The border is a framing of `D` when the extended map
is bijective; then `n - m` is the index of `D`.  The extended maps of two framings of the same
level differ by a map of finite rank, and the quotient of the two has a determinant, a non-zero
real number, computed from a square matrix of size `m + n`.  Its sign is the relative sign of the
two framings.  Framings of different levels are compared after adding unknowns `pₘ, pₘ₊₁, …` and
equations `pₘ = yₙ, pₘ₊₁ = yₙ₊₁, …` at the end.  The framings of relative sign `1` to a given one
form one of the two orientations of the determinant line of `D`.

The spaces of the applications are spaces of sections, on which an operator `D` and the forms
`Q` are given by formulas that are linear only on a class of good sections.  So the definitions
take a map `D : U → T` of real vector spaces, a set `U0` of admitted unknowns in `U`, a set `T0`
of admitted right-hand sides in `T` and a set `Q0` of admitted forms on `U`; they have their
meaning when `U0` and `T0` are linear subspaces and `D` is linear on `U0`.  No topology on `U` or
`T` is used: continuity of a family of maps is expressed through the forms in `Q0`.  The transport
of orientations along a family asks that every map of the family is linear in this sense; then a
framing exists only when the kernel and cokernel are finite dimensional.

## Main definitions

* `SingularInstanton.Border U T`: borders of all levels.
* `SingularInstanton.Border.extend`: the extended map of a border.
* `SingularInstanton.Border.IsFraming`: the extended equation has exactly one admitted solution
  for every admitted right-hand side.
* `SingularInstanton.Border.padψ`, `SingularInstanton.Border.padQ`,
  `SingularInstanton.Border.padM`: unknowns and equations added at the end.
* `SingularInstanton.relSign`: the relative sign of two framings.
* `SingularInstanton.TransportSign`: the sign by which two framings, at the two ends of a family
  of maps, differ after transport along the family.
* `SingularInstanton.Border.ofComplex`: the real border of a complex border.
-/

namespace SingularInstanton

universe u v

/-- The borders, of all levels, for maps from `U` to `T`.  A border of level `(m, n)` consists of
vectors `ψ 0, …, ψ (m - 1)` of `T`, of real functions `Q · 0, …, Q · (n - 1)` on `U` and of a real
matrix `M` with `n` rows and `m` columns. -/
def Border (U : Type u) (T : Type v) : Type (max u v) :=
  Σ m n : ℕ, (Fin m → T) × (U → Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ

namespace Border

variable {U : Type u} {T : Type v}

/-- The number of unknowns that a border adds. -/
abbrev m (b : Border U T) : ℕ := b.1

/-- The number of equations that a border adds. -/
abbrev n (b : Border U T) : ℕ := b.2.1

/-- The vectors of a border, one for each added unknown. -/
def ψ (b : Border U T) : Fin b.m → T := b.2.2.1

/-- The functions of a border, one for each added equation. -/
def Q (b : Border U T) : U → Fin b.n → ℝ := b.2.2.2.1

/-- The matrix of a border: the coefficients of the added unknowns in the added equations. -/
def M (b : Border U T) : Matrix (Fin b.n) (Fin b.m) ℝ := b.2.2.2.2

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- The map `(u, p) ↦ (D u + ∑ pⱼ ψⱼ, Q u + M p)` from `U × ℝᵐ` to `T × ℝⁿ`, which extends the
map `D` by the vectors `ψ`, the functions `Q` and the matrix `M`. -/
def extend (D : U → T) {m n : ℕ} (ψ : Fin m → T) (Q : U → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (x : U × (Fin m → ℝ)) : T × (Fin n → ℝ) :=
  (D x.1 + ∑ j, x.2 j • ψ j, Q x.1 + M.mulVec x.2)

/-- The border `b` is a framing of the map `D`, for the set `U0` of admitted unknowns, the set
`T0` of admitted right-hand sides and the set `Q0` of admitted forms:

* the vectors of `b` lie in `T0`, and each of the functions of `b` lies in `Q0`;
* the functions of `b` are additive and homogeneous on `U0`;
* for every `f` in `T0` and every `y` in `ℝⁿ` the extended equation `D u + ∑ pⱼ ψⱼ = f`,
  `Q u + M p = y` has exactly one solution `(u, p)` with `u` in `U0`.

With `U0`, `T0` and `Q0` everything, this says that the functions of `b` are linear and that the
extended map is bijective. -/
def IsFraming (b : Border U T) (D : U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) : Prop :=
  (∀ j, b.ψ j ∈ T0) ∧ (∀ i, (fun u => b.Q u i) ∈ Q0) ∧
    (∀ u ∈ U0, ∀ v ∈ U0, b.Q (u + v) = b.Q u + b.Q v) ∧
    (∀ (c : ℝ), ∀ u ∈ U0, b.Q (c • u) = c • b.Q u) ∧
    ∀ f ∈ T0, ∀ y, ∃! x : U × (Fin b.m → ℝ), x.1 ∈ U0 ∧ extend D b.ψ b.Q b.M x = (f, y)

/-- A solution `(u, p)`, with `u` in `U0`, of the equation `D u + ∑ pⱼ ψⱼ = f`, `Q u + M p = y`
extended by the vectors `ψ`, the functions `Q` and the matrix `M`, for the right-hand side
`w = (f, y)`: the solution, when there is exactly one; some pair when there is none. -/
noncomputable def solve (D : U → T) (U0 : Set U) {m n : ℕ} (ψ : Fin m → T) (Q : U → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (w : T × (Fin n → ℝ)) : U × (Fin m → ℝ) :=
  Classical.epsilon fun x => x.1 ∈ U0 ∧ extend D ψ Q M x = w

/-- The vectors of the border `b` brought to `μ` unknowns: the vectors of `b`, followed by
zeros (cut after `μ` of them if `μ` is smaller than the number of unknowns of `b`). -/
def padψ (b : Border U T) (μ : ℕ) (j : Fin μ) : T :=
  if h : (j : ℕ) < b.m then b.ψ ⟨j, h⟩ else 0

/-- The functions of the border `b` brought to `ν` equations: the functions of `b`, followed by
zeros. -/
def padQ (b : Border U T) (ν : ℕ) (u : U) (i : Fin ν) : ℝ :=
  if h : (i : ℕ) < b.n then b.Q u ⟨i, h⟩ else 0

/-- The matrix of the border `b` brought to the level `(μ, ν)`: the matrix of `b`, with an
identity block in the new rows and columns.  The row `n + i` has the entry `1` in the column
`m + i` and zeros elsewhere, and the new columns are zero in the old rows. -/
def padM (b : Border U T) (μ ν : ℕ) : Matrix (Fin ν) (Fin μ) ℝ :=
  Matrix.of fun i j =>
    if hi : (i : ℕ) < b.n then if hj : (j : ℕ) < b.m then b.M ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if b.m ≤ (j : ℕ) ∧ (i : ℕ) - b.n = (j : ℕ) - b.m then 1 else 0

/-- The square matrix, of size `μ + ν`, that compares two borders of the same level `(μ, ν)` over
the map `D`.  Write `F` and `G` for the extended maps of the first border `(ψ, Q, M)` and of the
second border `(ψ', Q', M')`.  Their difference is the composite of
`V : (u, p) ↦ (p, (Q - Q') u + (M - M') p)` from `U × ℝ^μ` to `ℝ^μ × ℝ^ν` and of
`W : (p, y) ↦ (∑ pⱼ (ψⱼ - ψ'ⱼ), y)` from `ℝ^μ × ℝ^ν` to `T × ℝ^ν`.  The matrix is
`1 + V ∘ G⁻¹ ∘ W`, where `G⁻¹` of a right-hand side is the solution `Border.solve` of the second
extended equation.  Its determinant is the determinant of `F ∘ G⁻¹`, which is the identity plus a
map of finite rank. -/
noncomputable def compMatrix (D : U → T) (U0 : Set U) {μ ν : ℕ} (ψ ψ' : Fin μ → T)
    (Q Q' : U → Fin ν → ℝ) (M M' : Matrix (Fin ν) (Fin μ) ℝ) :
    Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ :=
  Matrix.of fun l k =>
    let x := solve D U0 ψ' Q' M'
      (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ))) (fun i => ((0 : T), Pi.single i (1 : ℝ)))
        k)
    (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k +
      Sum.elim x.2 (Q x.1 - Q' x.1 + (M - M').mulVec x.2) l

/-- The real border of a complex border.  A complex border of level `(a, b)` over a space `T`
with a complex structure `JT` consists of vectors `ψ 0, …, ψ (a - 1)` of `T`, of complex functions
`Q · 0, …, Q · (b - 1)` on `U` and of a complex matrix `M` with `b` rows and `a` columns.  Each
complex unknown `x + i y` gives the two real unknowns `x`, `y`, in this order, and each complex
equation gives its real and its imaginary part, in this order.  So the real border has level
`(2 a, 2 b)`; its vectors are `ψ 0, JT (ψ 0), ψ 1, JT (ψ 1), …`, its functions are
`re (Q · 0), im (Q · 0), re (Q · 1), …`, and its matrix has the block
`[[re z, -im z], [im z, re z]]` in place of each entry `z` of `M`. -/
def ofComplex (JT : T → T) (a b : ℕ) (ψ : Fin a → T) (Q : U → Fin b → ℂ)
    (M : Matrix (Fin b) (Fin a) ℂ) : Border U T :=
  ⟨a * 2, b * 2, fun j => if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat),
    fun u i => if (i.modNat : ℕ) = 0 then (Q u i.divNat).re else (Q u i.divNat).im,
    Matrix.of fun i j =>
      if (i.modNat : ℕ) = (j.modNat : ℕ) then (M i.divNat j.divNat).re
      else if (i.modNat : ℕ) = 0 then -(M i.divNat j.divNat).im else (M i.divNat j.divNat).im⟩

end Border

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- The map `D` is a linear operator with the admitted unknowns `U0` and right-hand sides `T0`:
both are linear subspaces and `D` is linear on `U0`.  As an operator its domain is the part of
`U0` that `D` carries into `T0`. -/
def IsLinearOn (D : U → T) (U0 : Set U) (T0 : Set T) : Prop :=
  (∃ E : Submodule ℝ U, (E : Set U) = U0 ∧ IsLinearMap ℝ fun u : E => D u) ∧
    ∃ F : Submodule ℝ T, (F : Set T) = T0

open Classical in
/-- The relative sign of two borders `f` and `g` over the map `D`, for the sets `U0`, `T0` and
`Q0` of admitted unknowns, right-hand sides and forms.  If `f` and `g` are framings of `D` of the
same index, that is with `f.n - f.m = g.n - g.m`, both are brought to the level
`(f.m + g.m, f.n + g.m)` by unknowns and equations added at the end, and the relative sign is the
sign of the determinant of the matrix `Border.compMatrix` of the two borders so obtained, which
is the determinant of `F ∘ G⁻¹` for their extended maps `F` and `G`.  In every other case the
value is `0`.

When `U0` and `T0` are linear subspaces and `D` is linear on `U0`, the value on two framings of
the same index is `1` or `-1`, and it is `1` exactly when the two framings give the same
orientation of the determinant line of `D`.

See more: standard textbooks
Convention: stabilisation adds an unknown and an equation at the end, joined by an identity block; the value is 0 unless both borders are framings of one index; it is used for `D` linear on subspaces `U0`, `T0`. -/
noncomputable def relSign (D : U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ))
    (f g : Border U T) : ℤ :=
  if f.IsFraming D U0 T0 Q0 ∧ g.IsFraming D U0 T0 Q0 ∧ f.n + g.m = g.n + f.m then
    (SignType.sign
      (Border.compMatrix D U0 (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m)) (f.padQ (f.n + g.m))
        (g.padQ (f.n + g.m)) (f.padM (f.m + g.m) (f.n + g.m))
        (g.padM (f.m + g.m) (f.n + g.m))).det : ℤ)
  else 0

/-- The framing `f0` of the map `D 0` and the framing `f1` of the map `D 1` differ by the sign `s`
after transport along the path of linear operators `D t`, `0 ≤ t ≤ 1`.  That is: every `D t` is
linear on the subspace `U0`, with right-hand sides in the subspace `T0`, and there are a
subdivision `0 = r₀ < r₁ < ⋯ < r_{N+1} = 1` and borders `g₀, …, g_N` such that

* `gᵢ` is a framing of `D t` for every `t` between `rᵢ` and `rᵢ₊₁`, so `D t` has a kernel and a
  cokernel of finite dimension;
* the path is continuous: for every admitted right-hand side `w`, the solution `(u, p)` of the
  equation extended by `gᵢ` over `D t` depends continuously on `t` between `rᵢ` and `rᵢ₊₁`, the
  numbers `p` as numbers and `u` as tested by the forms in `Q0`;
* `s` is the product of the relative signs of `f0` and `g₀` over `D 0`, of `gᵢ` and `gᵢ₊₁` over
  `D rᵢ₊₁` for `i < N`, and of `g_N` and `f1` over `D 1`.

The second condition makes the determinants that compare two such chains continuous in `t`, so
all chains give the same sign; it is `1` exactly when the orientation of the determinant line of
`D 0` given by `f0` is carried to that of `D 1` given by `f1`.  The sign is `0` if `f0` or `f1` is
not a framing of the index of the chain.  A norm continuous path of Fredholm operators of Banach
spaces is a special case, with the continuous linear forms as `Q0`.

See more: standard textbooks
Convention: orientations of the ends are data, the framings `f0`, `f1`; `s` is unique, 0 only if an end is no framing; wider than Banach Fredholm paths: linear maps on subspaces, framings giving finite kernel and cokernel, continuity of the bordered inverses tested by `Q0` (for `Q0` the dual, a special case). -/
def TransportSign (D : ℝ → U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ))
    (f0 f1 : Border U T) (s : ℤ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearOn (D t) U0 T0) ∧
  ∃ (N : ℕ) (r : Fin (N + 2) → ℝ) (g : Fin (N + 1) → Border U T),
    r 0 = 0 ∧ r (Fin.last (N + 1)) = 1 ∧ StrictMono r ∧
      (∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (r i.castSucc) (r i.succ),
        (g i).IsFraming (D t) U0 T0 Q0) ∧
      (∀ i : Fin (N + 1), ∀ f ∈ T0, ∀ y : Fin (g i).n → ℝ,
        ContinuousOn (fun t => (Border.solve (D t) U0 (g i).ψ (g i).Q (g i).M (f, y)).2)
            (Set.Icc (r i.castSucc) (r i.succ)) ∧
          ∀ q ∈ Q0,
            ContinuousOn (fun t => q (Border.solve (D t) U0 (g i).ψ (g i).Q (g i).M (f, y)).1)
              (Set.Icc (r i.castSucc) (r i.succ))) ∧
      relSign (D 0) U0 T0 Q0 f0 (g 0) *
          (∏ i : Fin N, relSign (D (r i.succ.castSucc)) U0 T0 Q0 (g i.castSucc) (g i.succ)) *
          relSign (D 1) U0 T0 Q0 (g (Fin.last N)) f1 = s

end SingularInstanton
