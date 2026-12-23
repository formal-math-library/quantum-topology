/-
The presentation of Cherednik's double affine Hecke algebra of type A.
-/
import Canon.Lemmas.DAHA.TypeA.ExtendedWords
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# The double affine Hecke algebra of type A by generators and relations

`N = n + 1` is the number of variables and `v` is `t^(1/2)`.  The algebra is presented by
`T_1, …, T_n`, `π` and `X_1`; the other variables are the words `X_(i+1) = T_i X_i T_i`, and
`T_0` is the word `π T_n π⁻¹`.  The parameter `e` of `π X_1 = e X_2 π` is `1` for the form of `GL_N`; for
Cherednik's form on the weight lattice of `A_n` it is `q^(1/N)`.

## Main definitions

* `DAHA.TypeA.Gen`: the letters.
* `DAHA.TypeA.Relation`: the relations in the form of `GL_N`, the case `e = 1` of the auxiliary
  `DAHA.TypeA.ScaledRelation`.
* `DAHA.TypeA.Algebra n q v`: the algebra in the form of `GL_N`, the case `e = 1` of the auxiliary
  `DAHA.TypeA.ScaledAlgebra n q e v`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- The generators of the presentation: `T_1, …, T_n`, `X_1^±1` and `π^±1`.

See more: cherednik-jones-polynomials-torus p.7
See more: standard textbooks
Convention: X_2, …, X_N are words T_i X_i T_i, the Y_i words in π and the T_i, and T_0 = π T_n π⁻¹, so the letters are T_1, …, T_n and X_1, π with their inverses; these generate the algebras of GL_N and, in the quotient, of A_n. -/
inductive Gen (n : ℕ) : Type
  /-- The Hecke generator `T_(i+1)`. -/
  | hecke (i : Fin n)
  /-- The generator `X_1`. -/
  | x
  /-- The inverse of `X_1`. -/
  | xInv
  /-- The generator `π`. -/
  | pi
  /-- The inverse of `π`. -/
  | piInv

/-- The Hecke generator `T_(i+1)` of the free algebra, and `1` outside the range. -/
def freeT (n : ℕ) (i : ℕ) : FreeAlgebra K (Gen n) :=
  if h : i < n then FreeAlgebra.ι K (.hecke ⟨i, h⟩) else 1

/-- The generator `X_1` of the free algebra. -/
def freeX (n : ℕ) : FreeAlgebra K (Gen n) := FreeAlgebra.ι K .x

/-- The generator `π` of the free algebra. -/
def freePi (n : ℕ) : FreeAlgebra K (Gen n) := FreeAlgebra.ι K .pi

/-- The relations of the algebra: `X_1` and `π` are invertible; the Hecke relations
`(T_i - v) (T_i + v⁻¹) = 0` and the braid relations; `X_1` commutes with `T_j` for `j ≥ 2` and
with `X_2 = T_1 X_1 T_1`; `π T_i = T_(i+1) π` and `π² T_n = T_1 π²`; `π X_1 = e X_2 π` and
`π X_N = e q⁻¹ X_1 π`, where `X_(i+1) = T_i X_i T_i`.  The form of `GL_N` is the case `e = 1`; the
case `e^N = q` is the relation (v) of Cherednik that is used on the weight lattice of `A_n`. -/
def ScaledRelation (n : ℕ) (q e v : Kˣ) (a b : FreeAlgebra K (Gen n)) : Prop :=
  (a = freeX n * FreeAlgebra.ι K .xInv ∧
    b = 1) ∨
  (a = FreeAlgebra.ι K .xInv * freeX n ∧
    b = 1) ∨
  (a = freePi n * FreeAlgebra.ι K .piInv ∧
    b = 1) ∨
  (a = FreeAlgebra.ι K .piInv * freePi n ∧
    b = 1) ∨
  (∃ i : ℕ, ∃ _ : i < n,
    a = ((freeT n i - algebraMap K _ (v : K)) * (freeT n i + algebraMap K _ (↑v⁻¹ : K))) ∧
    b = 0) ∨
  (∃ i : ℕ, ∃ _ : i + 1 < n, a = (freeT n i * freeT n (i + 1) * freeT n i) ∧
    b = (freeT n (i + 1) * freeT n i * freeT n (i + 1))) ∨
  (∃ i : ℕ, ∃ j : ℕ, ∃ _ : i + 1 < j, ∃ _ : j < n, a = (freeT n i * freeT n j) ∧
    b = (freeT n j * freeT n i)) ∨
  (∃ j : ℕ, ∃ _ : 1 ≤ j, ∃ _ : j < n, a = (freeX n * freeT n j) ∧
    b = (freeT n j * freeX n)) ∨
  (∃ _ : 0 < n, a = (freeX n * (freeT n 0 * freeX n * freeT n 0)) ∧
    b = (freeT n 0 * freeX n * freeT n 0 * freeX n)) ∨
  (∃ i : ℕ, ∃ _ : i + 1 < n, a = (freePi n * freeT n i) ∧
    b = (freeT n (i + 1) * freePi n)) ∨
  (∃ m : ℕ, ∃ _ : n = m + 1, a = (freePi n * freePi n * freeT n m) ∧
    b = (freeT n 0 * (freePi n * freePi n))) ∨
  (∃ _ : 0 < n, a = (freePi n * freeX n) ∧
    b = ((e : K) • (freeT n 0 * freeX n * freeT n 0 * freePi n))) ∨
  (a = freePi n * Words.lift (freeT n) (freeX n) n ∧
    b = ((↑(e * q⁻¹) : K) • (freeX n * freePi n)))

namespace ScaledRelation

variable {n : ℕ} {q e v : Kˣ}

/-- `X_1 X_1⁻¹ = 1`. -/
theorem x_mul_inv : ScaledRelation n q e v
    (freeX n * FreeAlgebra.ι K .xInv)
    1 :=
  Or.inl ⟨rfl, rfl⟩

/-- `X_1⁻¹ X_1 = 1`. -/
theorem inv_mul_x : ScaledRelation n q e v
    (FreeAlgebra.ι K .xInv * freeX n)
    1 :=
  Or.inr <| Or.inl ⟨rfl, rfl⟩

/-- `π π⁻¹ = 1`. -/
theorem pi_mul_inv : ScaledRelation n q e v
    (freePi n * FreeAlgebra.ι K .piInv)
    1 :=
  Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩

/-- `π⁻¹ π = 1`. -/
theorem inv_mul_pi : ScaledRelation n q e v
    (FreeAlgebra.ι K .piInv * freePi n)
    1 :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩

/-- The Hecke relation `(T_i - v) (T_i + v⁻¹) = 0`. -/
theorem quadratic (i : ℕ) (h : i < n) : ScaledRelation n q e v
    ((freeT n i - algebraMap K _ (v : K)) * (freeT n i + algebraMap K _ (↑v⁻¹ : K)))
    0 :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, h, rfl, rfl⟩

/-- The braid relation of neighbours. -/
theorem braid (i : ℕ) (h : i + 1 < n) : ScaledRelation n q e v
    (freeT n i * freeT n (i + 1) * freeT n i)
    (freeT n (i + 1) * freeT n i * freeT n (i + 1)) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, h, rfl, rfl⟩

/-- Distant `T_i` commute. -/
theorem far (i j : ℕ) (h : i + 1 < j) (hj : j < n) : ScaledRelation n q e v
    (freeT n i * freeT n j)
    (freeT n j * freeT n i) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, h, hj, rfl, rfl⟩

/-- `X_1` commutes with `T_j` for `j ≥ 2`. -/
theorem x_far (j : ℕ) (h : 1 ≤ j) (hj : j < n) : ScaledRelation n q e v
    (freeX n * freeT n j)
    (freeT n j * freeX n) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨j, h, hj, rfl, rfl⟩

/-- `X_1` commutes with `X_2 = T_1 X_1 T_1`. -/
theorem x_braid (h : 0 < n) : ScaledRelation n q e v
    (freeX n * (freeT n 0 * freeX n * freeT n 0))
    (freeT n 0 * freeX n * freeT n 0 * freeX n) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨h, rfl, rfl⟩

/-- `π T_i = T_(i+1) π`. -/
theorem pi_shift (i : ℕ) (h : i + 1 < n) : ScaledRelation n q e v
    (freePi n * freeT n i)
    (freeT n (i + 1) * freePi n) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨i, h, rfl, rfl⟩

/-- `π² T_n = T_1 π²`. -/
theorem pi_sq (m : ℕ) (h : n = m + 1) : ScaledRelation n q e v
    (freePi n * freePi n * freeT n m)
    (freeT n 0 * (freePi n * freePi n)) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inl ⟨m, h, rfl, rfl⟩

/-- `π X_1 = e X_2 π`. -/
theorem pi_x (h : 0 < n) : ScaledRelation n q e v
    (freePi n * freeX n)
    ((e : K) • (freeT n 0 * freeX n * freeT n 0 * freePi n)) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inl ⟨h, rfl, rfl⟩

/-- `π X_N = e q⁻¹ X_1 π`. -/
theorem pi_last : ScaledRelation n q e v
    (freePi n * Words.lift (freeT n) (freeX n) n)
    ((↑(e * q⁻¹) : K) • (freeX n * freePi n)) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| ⟨rfl, rfl⟩

/-- A property of all relations follows from that of each of them. -/
theorem elim {motive : ∀ a b, ScaledRelation n q e v a b → Prop}
    (x_mul_inv : motive _ _ ScaledRelation.x_mul_inv)
    (inv_mul_x : motive _ _ ScaledRelation.inv_mul_x)
    (pi_mul_inv : motive _ _ ScaledRelation.pi_mul_inv)
    (inv_mul_pi : motive _ _ ScaledRelation.inv_mul_pi)
    (quadratic : ∀ (i : ℕ) (h : i < n), motive _ _ (ScaledRelation.quadratic i h))
    (braid : ∀ (i : ℕ) (h : i + 1 < n), motive _ _ (ScaledRelation.braid i h))
    (far : ∀ (i j : ℕ) (h : i + 1 < j) (hj : j < n), motive _ _ (ScaledRelation.far i j h hj))
    (x_far : ∀ (j : ℕ) (h : 1 ≤ j) (hj : j < n), motive _ _ (ScaledRelation.x_far j h hj))
    (x_braid : ∀ (h : 0 < n), motive _ _ (ScaledRelation.x_braid h))
    (pi_shift : ∀ (i : ℕ) (h : i + 1 < n), motive _ _ (ScaledRelation.pi_shift i h))
    (pi_sq : ∀ (m : ℕ) (h : n = m + 1), motive _ _ (ScaledRelation.pi_sq m h))
    (pi_x : ∀ (h : 0 < n), motive _ _ (ScaledRelation.pi_x h))
    (pi_last : motive _ _ ScaledRelation.pi_last)
    {a b : FreeAlgebra K (Gen n)} (h : ScaledRelation n q e v a b) : motive a b h := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨i, h, rfl, rfl⟩ | ⟨i, h, rfl, rfl⟩ | ⟨i, j, h, hj, rfl, rfl⟩ | ⟨j, h, hj, rfl, rfl⟩ |
    ⟨h, rfl, rfl⟩ | ⟨i, h, rfl, rfl⟩ | ⟨m, h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ |
    ⟨rfl, rfl⟩ := h
  · exact x_mul_inv
  · exact inv_mul_x
  · exact pi_mul_inv
  · exact inv_mul_pi
  · exact quadratic i h
  · exact braid i h
  · exact far i j h hj
  · exact x_far j h hj
  · exact x_braid h
  · exact pi_shift i h
  · exact pi_sq m h
  · exact pi_x h
  · exact pi_last

end ScaledRelation

/-- The algebra of the relations `ScaledRelation`, an auxiliary family that serves both forms: at
`e = 1` it is `DAHA.TypeA.Algebra`, and for `e^N = q` it has `DAHA.TypeA.WeightAlgebra` as a
quotient.  In general `π X_1 ⋯ X_N = e^N q⁻¹ X_1 ⋯ X_N π`. -/
def ScaledAlgebra (n : ℕ) (q e v : Kˣ) : Type _ :=
  RingQuot (ScaledRelation n q e v)
deriving Ring, _root_.Algebra K

/-- The relations of the algebra of `GL_N`, by which `DAHA.TypeA.Algebra` is presented: the
relations `ScaledRelation` at `e = 1`, so that `π X_i = X_(i+1) π` and `π X_N = q⁻¹ X_1 π`.

See more: gorsky-negut-refined-knot-invariants p.6
See more: cherednik-jones-polynomials-torus p.7
Convention: the GL_N form: (o)-(v) of Cherednik's A_n on ℤ^N with (ε_i, ε_j) = δ_ij, not on P (`WeightRelation`), in the letters T_i, X_1, π, π_r = π^r; with Y_1 = t^(n/2) T_1⋯T_n π⁻¹ they give Gorsky–Neguț's relations (`gorskyNegut_relations`). -/
abbrev Relation (n : ℕ) (q v : Kˣ) : FreeAlgebra K (Gen n) → FreeAlgebra K (Gen n) → Prop :=
  ScaledRelation n q 1 v

/-- Cherednik's double affine Hecke algebra of type A in the form of `GL_N`, `N = n + 1`, over the
field `K`, with parameters `q` and `v = t^(1/2)`.  It is generated by `X_1^±1`, `π^±1` and
`T_1, …, T_n`, and `π X_N = q⁻¹ X_1 π`.

See more: gorsky-negut-refined-knot-invariants p.6
See more: cherednik-jones-polynomials-torus p.7
Convention: the GL_N form: (o)-(v) on ℤ^N with (ε_i, ε_j) = δ_ij, Cherednik's HH on P being `WeightAlgebra`; letters T_i, X_1, π, X_(i+1) = T_i X_i T_i, π_r = π^r; with Y_1 = t^(n/2) T_1⋯T_n π⁻¹ they are equivalent to Gorsky–Neguț's relations (`gorskyNegut_relations`, `gorskyNegut_converse`). -/
abbrev Algebra (n : ℕ) (q v : Kˣ) : Type _ := ScaledAlgebra n q 1 v

variable {n : ℕ} {q e v : Kˣ}

/-- The quotient map from the free algebra. -/
def mk (n : ℕ) (q e v : Kˣ) : FreeAlgebra K (Gen n) →ₐ[K] ScaledAlgebra n q e v :=
  RingQuot.mkAlgHom K _

/-- A relation holds in the algebra. -/
theorem mk_rel {a b : FreeAlgebra K (Gen n)} (h : ScaledRelation n q e v a b) :
    mk n q e v a = mk n q e v b :=
  RingQuot.mkAlgHom_rel K h

end DAHA.TypeA
