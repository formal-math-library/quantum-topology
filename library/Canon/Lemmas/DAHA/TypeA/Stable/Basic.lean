/-
Families of Laurent polynomials that are given by one formula in every number of variables.
-/
import Canon.Lemmas.DAHA.TypeA.Symmetries
import Canon.Lemmas.DAHA.TypeA.StableDunkl
import Canon.DAHA.TypeA.Macdonald
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Stable families

A family assigns a Laurent polynomial in `N = n + 1` variables to every `n`.  It is stable from
length `ℓ` on with coefficients in a subring `A` if for `ℓ ≤ N` it is one polynomial in the first
`m` variables and in the coefficients `h_l` of `∏ (1 - t X_j z) / (1 - X_j z)`.

## Main definitions

* `DAHA.TypeA.Family`, `DAHA.TypeA.stableFamilies`, `DAHA.TypeA.IsStable`: the stable families.
* `DAHA.TypeA.rowEval`: the evaluation at `X_(j+1) = q^(-μ_j) t^j`.
* `DAHA.TypeA.spectralEval`: the evaluation at the eigenvalues `q^(-μ_j) t^(j - n/2)` of the `Y`.
* `DAHA.TypeA.twistScalar`, `DAHA.TypeA.boxNorm`, `DAHA.TypeA.boxValue`: products over boxes.
* `DAHA.TypeA.IsRankPolynomial`: functions of the rank that are polynomials in `a = t^N`.
* `DAHA.TypeA.yLaurent`: the map `f ↦ f(Y)`.
-/

noncomputable section

open PowerSeries

namespace DAHA.TypeA

variable {K : Type*} [Field K]

variable (K) in
/-- A Laurent polynomial in every number of variables. -/
abbrev Family : Type _ := ∀ n, Laurent K n

/-- The family of constants. -/
def familyConst : K →+* Family K := RingHom.pi fun n => algebraMap K (Laurent K n)

variable (K) in
/-- The family of the variable `X_(j+1)`. -/
def familyVar (j : ℕ) : Family K := fun n => laurentVar K n j

/-- The family of the coefficient `h_l` of `∏ (1 - t X_j z) / (1 - X_j z)`. -/
def familySeries (v : Kˣ) (l : ℕ) : Family K := fun n => coeff l (symmetricSeries n v)

/-- The families that are polynomials with coefficients in `A` in `X_1, …, X_m` and the `h_l`. -/
def stableFamilies (A : Subring K) (v : Kˣ) (m : ℕ) : Subring (Family K) :=
  Subring.closure (familyConst '' A ∪ Set.range (familySeries v) ∪ familyVar K '' {j | j < m})

/-- A family agrees with a member of `stableFamilies A v m` when `ℓ ≤ N`. -/
def IsStable (A : Subring K) (v : Kˣ) (ℓ m : ℕ) (φ : Family K) : Prop :=
  ∃ ψ ∈ stableFamilies A v m, ∀ n, ℓ ≤ n + 1 → φ n = ψ n

/-- A function of `n` agrees for `ℓ ≤ N` with a polynomial in `a = t^N` with coefficients in `A`,
`N = n + 1`. -/
def IsRankPolynomial (A : Subring K) (v : Kˣ) (ℓ : ℕ) (f : ℕ → K) : Prop :=
  ∃ Q : Polynomial K, (∀ i, Q.coeff i ∈ A) ∧
    ∀ n, ℓ ≤ n + 1 → f n = Q.eval (((v : K) ^ 2) ^ (n + 1))

variable {n : ℕ}

/-- The scalar `q^(-∑ μ_j b_j) t^(∑ j b_j)`. -/
def rowScalar (q v : Kˣ) (μ : ℕ → ℕ) (b : Exponent n) : Kˣ :=
  q ^ (-∑ j : Fin (n + 1), (μ j : ℤ) * b j) * v ^ (∑ j : Fin (n + 1), 2 * (j : ℤ) * b j)

/-- The evaluation at `X_(j+1) = q^(-μ_j) t^j`, with `t = v²`. -/
def rowEval (q v : Kˣ) (μ : ℕ → ℕ) : Laurent K n →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Exponent n)
    { toFun := fun a => (rowScalar q v μ a.toAdd : K)
      map_one' := by simp [rowScalar]
      map_mul' := fun a b => by
        simp only [rowScalar, toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add,
          zpow_add, Units.val_mul]
        ring }

/-- The scalar of a monomial at the point `q^(-μ_j) v^(2j - n)`. -/
def spectralScalar (q v : Kˣ) (μ : ℕ → ℕ) (b : Exponent n) : Kˣ :=
  q ^ (-∑ j : Fin (n + 1), (μ j : ℤ) * b j) * rhoScalar v b

/-- The evaluation at the point `q^(-μ_j) v^(2j - n)`, whose symmetric functions are the
eigenvalues of those of the `Y` on the Macdonald polynomial of `μ`. -/
def spectralEval (q v : Kˣ) (μ : ℕ → ℕ) : Laurent K n →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Exponent n)
    { toFun := fun a => (spectralScalar q v μ a.toAdd : K)
      map_one' := by simp [spectralScalar, rhoScalar]
      map_mul' := fun a b => by
        simp only [spectralScalar, rhoScalar, toAdd_mul, Pi.add_apply, mul_add,
          Finset.sum_add_distrib, neg_add, zpow_add, Units.val_mul]
        ring }

/-- The monomials in `q` and `v` are linearly independent over the integers. -/
def IndependentParameters (q v : Kˣ) : Prop :=
  LinearIndependent ℤ fun p : ℤ × ℤ => ((q ^ p.1 * v ^ p.2 : Kˣ) : K)

/-- Independent parameters satisfy no monomial relation. -/
theorem IndependentParameters.eq_zero {q v : Kˣ} (h : IndependentParameters q v) {a b : ℤ}
    (hab : q ^ a * v ^ b = 1) : a = 0 ∧ b = 0 := by
  have h' := h.injective (a₁ := (a, b)) (a₂ := (0, 0)) (by simp [hab])
  exact Prod.ext_iff.1 h'

/-- The scalar by which `τ₋` with scalar `c` acts on the Macdonald polynomial of `μ`. -/
def twistScalar (c v : Kˣ) (n : ℕ) (μ : YoungDiagram) : Kˣ :=
  ∏ b ∈ μ.cells, c ^ (-(2 * (b.2 : ℤ) + 1)) * v ^ (2 * (b.1 : ℤ) - n)

/-- The product of `q^(-arm) - t^(leg + 1)` over the boxes. -/
def boxNorm (q v : Kˣ) (μ : YoungDiagram) : K :=
  ∏ b ∈ μ.cells, (((q ^ (-((μ.rowLen b.1 : ℤ) - b.2 - 1)) : Kˣ) : K) -
    ((v : K) ^ 2) ^ (μ.colLen b.2 - b.1))

/-- The polynomial `∏ (q^(-j) t^i - a)` over the boxes `(i, j)`. -/
def boxValue (q v : Kˣ) (μ : YoungDiagram) : Polynomial K :=
  ∏ b ∈ μ.cells, (Polynomial.C (((q ^ (-(b.2 : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ b.1) - Polynomial.X)

/-- The substitution `X ↦ X⁻¹`. -/
def invertVars : Laurent K n ≃ₐ[K] Laurent K n :=
  AddMonoidAlgebra.domCongr K K (AddEquiv.neg (Exponent n))

variable {q e v : Kˣ}

/-- The map `f ↦ f(Y)` into the algebra, through the anti-involution that sends `X_i` to
`Y_i⁻¹`. -/
def yLaurent : Laurent K n →ₐ[K] ScaledAlgebra n q e v :=
  AlgHom.unop ((reverseHom.comp (scaledOfLaurent.comp (invertVars (K := K) (n := n)).toAlgHom)).comp
    (AlgEquiv.toOpposite K (Laurent K n)).symm.toAlgHom)

/-- The value of `f(Y)` through the anti-involution. -/
theorem yLaurent_apply (f : Laurent K n) :
    (yLaurent f : ScaledAlgebra n q e v) = (reverseHom (scaledOfLaurent (invertVars f))).unop :=
  rfl

/-- The monomial of a variable goes to `Y_(j+1)`. -/
theorem yLaurent_mon_eps (j : Fin (n + 1)) :
    (yLaurent (mon (eps j)) : ScaledAlgebra n q e v) = (y j : (ScaledAlgebra n q e v)ˣ) := by
  obtain ⟨hx, -, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  have key : ∀ k, Units.map ((reverseHom : ScaledAlgebra n q e v →ₐ[K] _) :
      ScaledAlgebra n q e v →* (ScaledAlgebra n q e v)ᵐᵒᵖ) (x k)⁻¹ = opUnit (MulOpposite.op (y k)) := by
    intro k
    induction k with
    | zero => rw [map_inv, x, Words.lift_zero, hx, ← map_inv, ← MulOpposite.op_inv, inv_inv]
    | succ k ih =>
      rw [x, Words.lift_succ, mul_inv_rev, mul_inv_rev, ← x, map_mul, map_mul, ih, map_inv, ht,
        ← map_inv, ← MulOpposite.op_inv, ← map_mul, ← map_mul, ← MulOpposite.op_mul,
        ← MulOpposite.op_mul, y, mul_assoc]
  have hinv : (scaledOfLaurent (invertVars (mon (eps j))) : ScaledAlgebra n q e v) =
      ((x j : (ScaledAlgebra n q e v)ˣ)⁻¹ : (ScaledAlgebra n q e v)ˣ) := by
    rw [show invertVars (mon (eps j) : Laurent K n) = mon (-eps j) by simp [invertVars, mon]]
    refine left_inv_eq_right_inv (a := ((x j : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) ?_
      (Units.mul_inv _)
    rw [← ofLaurent_mon_eps, ← map_mul, mon_mul, neg_add_cancel, mon_zero, map_one]
  rw [yLaurent_apply, hinv]
  exact congrArg MulOpposite.unop (congrArg Units.val (key j))

/-- The `h_l` are stable. -/
theorem familySeries_mem (A : Subring K) (v : Kˣ) (m l : ℕ) :
    familySeries v l ∈ stableFamilies A v m :=
  Subring.subset_closure (Or.inl (Or.inr ⟨l, rfl⟩))

/-- A constant of `A` is stable. -/
theorem familyConst_mem {A : Subring K} (v : Kˣ) (m : ℕ) {c : K} (hc : c ∈ A) :
    familyConst c ∈ stableFamilies A v m :=
  Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))

/-- One of the first `m` variables is stable. -/
theorem familyVar_mem (A : Subring K) (v : Kˣ) {m j : ℕ} (hj : j < m) :
    familyVar K j ∈ stableFamilies A v m :=
  Subring.subset_closure (Or.inr ⟨j, hj, rfl⟩)

/-- More coefficients and more variables give more families. -/
theorem stableFamilies_mono {A B : Subring K} (hAB : A ≤ B) (v : Kˣ) {m m' : ℕ} (hm : m ≤ m') :
    stableFamilies A v m ≤ stableFamilies B v m' :=
  Subring.closure_mono (Set.union_subset_union
    (Set.union_subset_union (Set.image_mono hAB) le_rfl)
    (Set.image_mono fun _ hj => lt_of_lt_of_le hj hm))

end DAHA.TypeA
