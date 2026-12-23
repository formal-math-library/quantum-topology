/-
The elliptic Hall algebra of Burban and Schiffmann, by generators and relations.
-/
import Canon.Lemmas.EllipticHall.Lattice
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Combinatorics.Enumerative.Composition

/-!
# The elliptic Hall algebra

The algebra has a generator `u_x` for every non-zero vector `x` of `ℤ²`, generators on one line
commute, and the commutator of two generators that span an empty triangle is an element of the
line through their sum.

## Main definitions

* `EllipticHall.HallAlgebra q t`: the algebra `E_{q,t}`, in the convention of Morton and Samuelson.
* `EllipticHall.DiagonalAlgebra s`: its specialisation at `q = t = s⁻²`, by relations.
* `EllipticHall.HallAlgebra.slAction`, `EllipticHall.DiagonalAlgebra.slAction`: the action of
  `SL₂(ℤ)` by algebra automorphisms.
-/

noncomputable section

namespace EllipticHall

open Matrix

variable {K : Type*} [Field K]

/-- The generator `u_x` of the free algebra. -/
def gen (x : Index) : FreeAlgebra K Index :=
  FreeAlgebra.ι K x

/-- The relations between generators, with right sides `T`: `a = b` says either that two
generators on one line commute or that `[u_y, u_x] = sign (det x y) T_{x + y}`, for `x` primitive
with no lattice point inside the triangle `0, x, x + y`. The two algebras below take for `T_z` the
terms `θ_z / α₁` and `[d(z)]² u_z`. -/
def IsHallRelation (T : Index → FreeAlgebra K Index) (a b : FreeAlgebra K Index) : Prop :=
  (∃ x y : Index, det x y = 0 ∧ a = gen x * gen y ∧ b = gen y * gen x) ∨
    ∃ x y z : Index, deg (x : ℤ × ℤ) = 1 ∧ IsEmptyTriangle x y ∧ (z : ℤ × ℤ) = x + y ∧
      a = gen y * gen x - gen x * gen y ∧ b = (Int.sign (det x y) : K) • T z

/-- Generators on one line are related by commutation. -/
theorem IsHallRelation.collinear {T : Index → FreeAlgebra K Index} (x y : Index)
    (h : det x y = 0) : IsHallRelation T (gen x * gen y) (gen y * gen x) :=
  Or.inl ⟨x, y, h, rfl, rfl⟩

/-- The commutator relation of an empty triangle. -/
theorem IsHallRelation.triangle {T : Index → FreeAlgebra K Index} (x y z : Index)
    (hx : deg (x : ℤ × ℤ) = 1) (h : IsEmptyTriangle x y) (hz : (z : ℤ × ℤ) = x + y) :
    IsHallRelation T (gen y * gen x - gen x * gen y) ((Int.sign (det x y) : K) • T z) :=
  Or.inr ⟨x, y, z, hx, h, hz, rfl, rfl⟩

/-- A property of all relations follows from the two kinds. -/
theorem IsHallRelation.elim {T : Index → FreeAlgebra K Index}
    {motive : ∀ a b, IsHallRelation T a b → Prop}
    (collinear : ∀ x y h, motive _ _ (IsHallRelation.collinear x y h))
    (triangle : ∀ x y z hx h hz, motive _ _ (IsHallRelation.triangle x y z hx h hz))
    {a b : FreeAlgebra K Index} (h : IsHallRelation T a b) : motive a b h := by
  obtain ⟨x, y, hd, rfl, rfl⟩ | ⟨x, y, z, hx, he, hz, rfl, rfl⟩ := h
  · exact collinear x y hd
  · exact triangle x y z hx he hz

/-- The multiple `r p` of a non-zero vector by a positive number. -/
def scale (p : Index) (r : ℕ) (hr : 0 < r) : Index :=
  ⟨(r : ℤ) • (p : ℤ × ℤ), smul_ne_zero (by exact_mod_cast hr.ne') p.2⟩

/-- The constant `α_i = (1 - q^i) (1 - t^(-i)) (1 - q^(-i) t^i) / i`. -/
def alpha (q t : K) (i : ℕ) : K :=
  (1 - q ^ i) * (1 - t⁻¹ ^ i) * (1 - (q⁻¹ * t) ^ i) / (i : K)

/-- The coefficient of `z^d` in `exp (∑ r, α_r u_(r p) z^r)`: the sum over the compositions
`d = r₁ + ⋯ + r_m` of `α_(r₁) u_(r₁ p) ⋯ α_(r_m) u_(r_m p) / m!`. -/
def expCoeff (q t : K) (p : Index) (d : ℕ) : FreeAlgebra K Index :=
  ∑ c : Composition d, (c.length.factorial : K)⁻¹ •
    (List.ofFn fun j => alpha q t (c.blocksFun j) •
      gen (scale p (c.blocksFun j) (c.one_le_blocksFun j))).prod

/-- The primitive vector in the direction of a non-zero vector. -/
def primitiveIndex (z : Index) : Index :=
  ⟨primitivePart z, primitivePart_ne_zero z.2⟩

/-- The element `θ_z` of Burban and Schiffmann. -/
def theta (q t : K) (z : Index) : FreeAlgebra K Index :=
  expCoeff q t (primitiveIndex z) (deg (z : ℤ × ℤ))

/-- The quotient `α_i / α₁` with `α₁` cancelled:
`(∑ q^j) (∑ t^(-j)) (∑ q^(-j) t^j) / i`, the sums over `j < i`. -/
def alphaRatio (q t : K) (i : ℕ) : K :=
  (∑ j ∈ Finset.range i, q ^ j) * (∑ j ∈ Finset.range i, t⁻¹ ^ j) *
    (∑ j ∈ Finset.range i, (q⁻¹ * t) ^ j) / (i : K)

open Classical in
/-- The term `θ_z / α₁` on the right of the commutation relation. Where `α₁ = 0`, as at `q = t`,
only the term of degree one of the exponential survives the division by `α₁`, and the term is
`(α_d / α₁) u_z` with `d` the degree of `z` and `α₁` cancelled in the quotient. -/
def hallTerm (q t : K) (z : Index) : FreeAlgebra K Index :=
  if alpha q t 1 = 0 then alphaRatio q t (deg (z : ℤ × ℤ)) • gen z
  else (alpha q t 1)⁻¹ • theta q t z

/-- Where `α₁ ≠ 0` the term is the quotient `θ_z / α₁`. -/
theorem hallTerm_of_ne (q t : K) (h : alpha q t 1 ≠ 0) (z : Index) :
    hallTerm q t z = (alpha q t 1)⁻¹ • theta q t z :=
  if_neg h

/-- Where `α₁ = 0` the term is the surviving multiple of the generator. -/
theorem hallTerm_of_eq (q t : K) (h : alpha q t 1 = 0) (z : Index) :
    hallTerm q t z = alphaRatio q t (deg (z : ℤ × ℤ)) • gen z :=
  if_pos h

/-- The elliptic Hall algebra `E_{q,t}`: generators `u_x`, `x ∈ ℤ² \ {0}`, where `[u_x, u_y] = 0`
for `x`, `y` on one line and `[u_y, u_x] = sign (det x y) θ_(x+y) / α₁` for primitive `x` such
that the triangle `0, x, x + y` has no interior lattice point; here
`α_i = (1 - q^i) (1 - t^(-i)) (1 - q^(-i) t^i) / i` and, for primitive `x₀`,
`1 + ∑ θ_(i x₀) z^i = exp (∑ α_r u_(r x₀) z^r)`.

See more: morton-samuelson-homflypt-skein-algebra p.25
See more: burban-schiffmann-hall-algebra-elliptic p.45
Convention: σ = q, σ̄ = t⁻¹ of Burban–Schiffmann; central elements 1; K any field, q, t any scalars, meant in characteristic 0 and non-zero, otherwise x/0 = 0; where α₁ = 0, as at q = t, θ_z/α₁ is read with α₁ cancelled: (α_d/α₁) u_z, d the gcd of z, so that E_(q,q) is `DiagonalAlgebra`. -/
def HallAlgebra (q t : K) : Type _ :=
  RingQuot (IsHallRelation (hallTerm q t))
deriving Ring, Algebra K

/-- The generator `u_x` of the elliptic Hall algebra. -/
def HallAlgebra.u (q t : K) (x : Index) : HallAlgebra q t :=
  RingQuot.mkAlgHom K (IsHallRelation (hallTerm q t)) (gen x)

/-- The term `([d(z)]_s)² u_z`, the value of `θ_z / α₁` at `q = t = s⁻²`. -/
def diagonalTerm (s : Kˣ) (z : Index) : FreeAlgebra K Index :=
  QuantumGroup.qInt s (deg (z : ℤ × ℤ) : ℤ) ^ 2 • gen z

/-- The elliptic Hall algebra specialised at `q = t = s⁻²`: generators `u_x`, `x ∈ ℤ² \ {0}`,
where `[u_x, u_y] = 0` for `x`, `y` on one line and
`[u_y, u_x] = sign (det x y) [d(x+y)]_s² u_(x+y)` for primitive `x` such that the triangle
`0, x, x + y` has no interior lattice point, `d` being the greatest common divisor.

See more: morton-samuelson-homflypt-skein-algebra p.26
Convention: q^(1/2) = s⁻¹, which gives the same balanced quantum integers as s; the central elements are 1. -/
def DiagonalAlgebra (s : Kˣ) : Type _ :=
  RingQuot (IsHallRelation (diagonalTerm s))
deriving Ring, Algebra K

/-- The generator `u_x` of the specialised algebra.

See more: morton-samuelson-homflypt-skein-algebra p.25 -/
def DiagonalAlgebra.u (s : Kˣ) (x : Index) : DiagonalAlgebra s :=
  RingQuot.mkAlgHom K (IsHallRelation (diagonalTerm s)) (gen x)

/-- The permutation of the non-zero vectors given by a matrix. -/
def moveIndex (γ : SpecialLinearGroup (Fin 2) ℤ) : Index ≃ Index where
  toFun x := ⟨moveVec γ x, moveVec_ne_zero γ x.2⟩
  invFun x := ⟨moveVec γ⁻¹ x, moveVec_ne_zero γ⁻¹ x.2⟩
  left_inv x := Subtype.ext (moveVec_inv_moveVec γ x)
  right_inv x := Subtype.ext (moveVec_moveVec_inv γ x)

/-- The automorphism `u_x ↦ u_(γ x)` of the free algebra. -/
def moveFree (γ : SpecialLinearGroup (Fin 2) ℤ) : FreeAlgebra K Index →ₐ[K] FreeAlgebra K Index :=
  FreeAlgebra.lift K fun x => gen (moveIndex γ x)

/-- The automorphism of the free algebra on a generator. -/
theorem moveFree_gen (γ : SpecialLinearGroup (Fin 2) ℤ) (x : Index) :
    moveFree (K := K) γ (gen x) = gen (moveIndex γ x) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Moves carry relations to relations for an equivariant family of terms. -/
theorem IsHallRelation.move {T : Index → FreeAlgebra K Index}
    (γ : SpecialLinearGroup (Fin 2) ℤ) (hT : ∀ z, moveFree γ (T z) = T (moveIndex γ z))
    {a b : FreeAlgebra K Index} (h : IsHallRelation T a b) :
    IsHallRelation T (moveFree γ a) (moveFree γ b) := by
  induction h using IsHallRelation.elim with
  | collinear x y h =>
    simp only [map_mul, moveFree_gen]
    exact .collinear _ _ (by rw [← h]; exact det_moveVec γ x y)
  | triangle x y z hx h hz =>
    simp only [map_sub, map_mul, map_smul, moveFree_gen, hT]
    rw [← det_moveVec γ x y]
    exact .triangle (moveIndex γ x) (moveIndex γ y) (moveIndex γ z)
      ((deg_moveVec γ x).trans hx) (h.moveVec γ)
      ((congrArg (moveVec γ) hz).trans (moveVec_add γ x y))

/-- An equivariant family of terms gives endomorphisms of the presented algebra. -/
def moveHom (T : Index → FreeAlgebra K Index)
    (hT : ∀ γ z, moveFree γ (T z) = T (moveIndex γ z)) (γ : SpecialLinearGroup (Fin 2) ℤ) :
    RingQuot (IsHallRelation T) →ₐ[K] RingQuot (IsHallRelation T) :=
  RingQuot.liftAlgHom K ⟨(RingQuot.mkAlgHom K (IsHallRelation T)).comp (moveFree γ),
    fun _ _ h => RingQuot.mkAlgHom_rel K (h.move γ (hT γ))⟩

/-- The endomorphism on a generator. -/
theorem moveHom_gen (T : Index → FreeAlgebra K Index)
    (hT : ∀ γ z, moveFree γ (T z) = T (moveIndex γ z)) (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x : Index) :
    moveHom T hT γ (RingQuot.mkAlgHom K (IsHallRelation T) (gen x)) =
      RingQuot.mkAlgHom K (IsHallRelation T) (gen (moveIndex γ x)) := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans
    (congrArg (RingQuot.mkAlgHom K (IsHallRelation T)) (moveFree_gen γ x))

/-- An equivariant family of terms gives automorphisms of the presented algebra. -/
def moveEquiv (T : Index → FreeAlgebra K Index)
    (hT : ∀ γ z, moveFree γ (T z) = T (moveIndex γ z)) (γ : SpecialLinearGroup (Fin 2) ℤ) :
    RingQuot (IsHallRelation T) ≃ₐ[K] RingQuot (IsHallRelation T) :=
  AlgEquiv.ofAlgHom (moveHom T hT γ) (moveHom T hT γ⁻¹)
    (RingQuot.ringQuot_ext' K _ _ (FreeAlgebra.hom_ext (funext fun x => by
      show moveHom T hT γ (moveHom T hT γ⁻¹ (RingQuot.mkAlgHom K _ (gen x))) =
        RingQuot.mkAlgHom K _ (gen x)
      rw [moveHom_gen, moveHom_gen]
      exact congrArg _ (congrArg gen (Subtype.ext (moveVec_moveVec_inv γ x))))))
    (RingQuot.ringQuot_ext' K _ _ (FreeAlgebra.hom_ext (funext fun x => by
      show moveHom T hT γ⁻¹ (moveHom T hT γ (RingQuot.mkAlgHom K _ (gen x))) =
        RingQuot.mkAlgHom K _ (gen x)
      rw [moveHom_gen, moveHom_gen]
      exact congrArg _ (congrArg gen (Subtype.ext (moveVec_inv_moveVec γ x))))))

/-- The automorphisms of a presented algebra given by an equivariant family of terms compose as
the matrices do. -/
theorem moveEquiv_mul (T : Index → FreeAlgebra K Index)
    (hT : ∀ γ z, moveFree γ (T z) = T (moveIndex γ z)) (γ γ' : SpecialLinearGroup (Fin 2) ℤ) :
    moveEquiv T hT (γ * γ') = moveEquiv T hT γ * moveEquiv T hT γ' :=
  AlgEquiv.coe_toAlgHom_injective <| RingQuot.ringQuot_ext' K _ _ <|
    FreeAlgebra.hom_ext <| funext fun x => by
      show moveHom T hT (γ * γ') (RingQuot.mkAlgHom K _ (gen x)) =
        moveHom T hT γ (moveHom T hT γ' (RingQuot.mkAlgHom K _ (gen x)))
      rw [moveHom_gen, moveHom_gen, moveHom_gen]
      exact congrArg _ (congrArg gen (Subtype.ext (moveVec_mul γ γ' x)))

/-- An equivariant family of terms gives an action of `SL₂(ℤ)` on the presented algebra by
automorphisms. -/
def moveAction (T : Index → FreeAlgebra K Index)
    (hT : ∀ γ z, moveFree γ (T z) = T (moveIndex γ z)) :
    SpecialLinearGroup (Fin 2) ℤ →*
      (RingQuot (IsHallRelation T) ≃ₐ[K] RingQuot (IsHallRelation T)) :=
  MonoidHom.mk' (moveEquiv T hT) (moveEquiv_mul T hT)

/-- The coefficients of the exponential move with their ray. -/
theorem moveFree_expCoeff (q t : K) (γ : SpecialLinearGroup (Fin 2) ℤ) (p : Index) (d : ℕ) :
    moveFree γ (expCoeff q t p d) = expCoeff q t (moveIndex γ p) d := by
  simp only [expCoeff, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def,
    moveFree_gen]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 3
  funext j
  exact congrArg _ (congrArg gen (Subtype.ext (moveVec_zsmul γ _ _)))

/-- The terms `θ_z / α₁` are equivariant. -/
theorem moveFree_hallTerm (q t : K) (γ : SpecialLinearGroup (Fin 2) ℤ) (z : Index) :
    moveFree γ (hallTerm q t z) = hallTerm q t (moveIndex γ z) := by
  by_cases h : alpha q t 1 = 0
  · rw [hallTerm_of_eq q t h, hallTerm_of_eq q t h, map_smul, moveFree_gen]
    exact congrArg (fun d => alphaRatio q t d • gen (moveIndex γ z)) (deg_moveVec γ z).symm
  rw [hallTerm_of_ne q t h, hallTerm_of_ne q t h, map_smul, theta, theta, moveFree_expCoeff]
  congr 2
  · exact Subtype.ext (primitivePart_moveVec γ z.2).symm
  · exact (deg_moveVec γ z).symm

/-- The terms `[d(z)]² u_z` are equivariant. -/
theorem moveFree_diagonalTerm (s : Kˣ) (γ : SpecialLinearGroup (Fin 2) ℤ) (z : Index) :
    moveFree γ (diagonalTerm s z) = diagonalTerm s (moveIndex γ z) := by
  rw [diagonalTerm, diagonalTerm, map_smul, moveFree_gen]
  show _ = QuantumGroup.qInt s (deg (moveVec γ z) : ℤ) ^ 2 • _
  rw [deg_moveVec]

/-- The action of `SL₂(ℤ)` on the elliptic Hall algebra `E_{q,t}` by algebra automorphisms,
`γ` sending `u_x` to `u_(γ x)`.

See more: morton-samuelson-homflypt-skein-algebra p.25
Convention: x is a column vector; an action is a homomorphism to the group of algebra automorphisms. -/
def HallAlgebra.slAction (q t : K) :
    SpecialLinearGroup (Fin 2) ℤ →* (HallAlgebra q t ≃ₐ[K] HallAlgebra q t) :=
  moveAction (hallTerm q t) (moveFree_hallTerm q t)

/-- The action of `SL₂(ℤ)` on the elliptic Hall algebra at `q = t = s⁻²` by algebra automorphisms,
`γ` sending `u_x` to `u_(γ x)`.

See more: morton-samuelson-homflypt-skein-algebra p.25
Convention: x is a column vector; an action is a homomorphism to the group of algebra automorphisms; this is the action at q = t, the algebra being `DiagonalAlgebra`, that for general q and t being `HallAlgebra.slAction`. -/
def DiagonalAlgebra.slAction (s : Kˣ) :
    SpecialLinearGroup (Fin 2) ℤ →* (DiagonalAlgebra s ≃ₐ[K] DiagonalAlgebra s) :=
  moveAction (diagonalTerm s) (moveFree_diagonalTerm s)

end EllipticHall
