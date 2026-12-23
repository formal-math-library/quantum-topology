/-
The zero modes of the stress tensors of the two Ising models in the orbifold at radius one.
-/
import Canon.Algebra.Vertex.FreeBoson.ZTwoOrbifold
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The two Ising models at the decoupling point

At `R = 1` the stress tensor of the boson on the orbifold of the circle is the sum of the stress
tensors `¼ :J²: ± ¼ (V_{1,2} + V_{-1,-2})` of two Ising models. This file writes down their zero
modes on the untwisted and on the twisted states, and their values on the states that are products
of primary fields of the two models.

## Main definitions

* `ComplementaryLemmas.IsingDecoupling.vertexMode`, `twistedVertexMode`: the modes of the vertex operators
  of the states `V_{1,2}` and `V_{-1,-2}`;
* `ComplementaryLemmas.IsingDecoupling.bosonEnergy`: the zero mode of the stress tensor of the boson;
* `ComplementaryLemmas.IsingDecoupling.isingEnergy`: the zero modes of the two Ising stress tensors.

## Main statements

* `isingEnergy_vacuum`, `isingEnergy_cos_add`, `isingEnergy_cos_sub`, `isingEnergy_spin`,
  `isingEnergy_pair`, `isingEnergy_twistField`, `isingEnergy_twistPartner`: the values;
* `isingEnergy_add`: their sum is the zero mode of the stress tensor of the boson.
-/

open FreeBoson FreeBoson.ZTwoOrbifold MvPolynomial

noncomputable section

namespace ComplementaryLemmas.IsingDecoupling

/-! ### Vertex operators -/

/-- The **annihilating half** of a vertex operator of charge `c` on the Fock space, a polynomial in
`y`: it shifts the creation operator number `k` by `-c y^(o k)`. For integer modes
`exp(-c ∑ aₖ z⁻ᵏ/k)` is such a shift, with `y = z⁻¹` and `o k = k + 1`. -/
def annihilation (c : ℂ) (o : ℕ → ℕ) : Fock →ₐ[ℂ] Polynomial Fock :=
  aeval (Sum.elim
    (fun k => Polynomial.C (X (Sum.inl k)) - Polynomial.monomial (o k) (C c))
    fun k => Polynomial.C (X (Sum.inr k)))

/-- The **creating half** of a vertex operator: the coefficient of `xʲ` in `exp(∑ pₖ xᵏ/k)`. The
list `p` begins with `p₁`. -/
def creation (p : ℕ → Fock) (j : ℤ) : Fock :=
  if j < 0 then 0 else aeval p (completeHomog j.toNat)

/-- The coefficient of `xᵈ` in the product of the two halves of a vertex operator, where
`y = x⁻¹`. -/
def vertexCoeff (c : ℂ) (o : ℕ → ℕ) (p : ℕ → Fock) (d : ℤ) : Fock →ₗ[ℂ] Fock :=
  (Polynomial.lsum fun i => LinearMap.mulRight ℂ (creation p (i + d))) ∘ₗ
    (annihilation c o).toLinearMap

/-- The mode `n`, the coefficient of `z⁻ⁿ⁻²`, of the field `e^{2eiφ(z)}` of the state `V_{e, 2e}` at
`R = 1`, for `e = 1` and `e = -1`, on the untwisted states. On the sector `(n', m')` the field is
`z^{e(2n' + m')} exp(2e ∑ a₋ₖ zᵏ/k) exp(-2e ∑ aₖ z⁻ᵏ/k)`. -/
def vertexMode (e n : ℤ) : Module.End ℂ StateSpace :=
  Finsupp.lsum ℂ fun nm => Finsupp.lsingle (nm + (e, 2 * e)) ∘ₗ
    vertexCoeff (2 * e) (fun k => k + 1) (fun k => (2 * e : ℂ) • X (Sum.inl k))
      (-n - 2 - e * (2 * nm.1 + nm.2))

/-- The mode `n`, the coefficient of `z⁻ⁿ⁻²`, of the field `e^{2eiφ(z)}` on the twisted states. Over
the fixed point number `i` it is `(-1)ⁱ (4z)⁻² exp(2e ∑ a₋ᵣ zʳ/r) exp(-2e ∑ aᵣ z⁻ʳ/r)`, with
`r = 1/2, 3/2, …`; here `x` is the square root of `z`. -/
def twistedVertexMode (e n : ℤ) : Module.End ℂ TwistedStateSpace :=
  Finsupp.lsum ℂ fun i => ((-1) ^ (i : ℕ) / 16 : ℂ) • Finsupp.lsingle i ∘ₗ
    vertexCoeff (2 * e) (fun k => 2 * k + 1)
      (fun k => if Even k then (4 * e : ℂ) • X (Sum.inl (k / 2)) else 0) (-2 * n)

/-- The creating half has no negative powers. -/
theorem creation_of_neg (p : ℕ → Fock) {j : ℤ} (hj : j < 0) : creation p j = 0 := if_pos hj

/-- The creating half begins with one. -/
theorem creation_zero (p : ℕ → Fock) : creation p 0 = 1 := by
  simp [creation, completeHomog]

/-- The linear coefficient of the creating half. -/
theorem creation_one (p : ℕ → Fock) : creation p 1 = p 0 := by
  simp [creation, completeHomog]

private theorem lsum_monomial (f : ℕ → Fock →ₗ[ℂ] Fock) (i : ℕ) (a : Fock) :
    Polynomial.lsum f (Polynomial.monomial i a) = f i a :=
  Polynomial.sum_monomial_index a _ (map_zero _)

/-- On a state without oscillators a vertex operator is its creating half. -/
theorem vertexCoeff_one (c : ℂ) (o : ℕ → ℕ) (p : ℕ → Fock) (d : ℤ) :
    vertexCoeff c o p d 1 = creation p d := by
  have h : annihilation c o 1 = Polynomial.monomial 0 1 := by simp
  change Polynomial.lsum _ (annihilation c o 1) = _
  rw [h, lsum_monomial]
  simp

private theorem vertexCoeff_pair (c : ℂ) (o : ℕ → ℕ) (p : ℕ → Fock) (d : ℤ) :
    vertexCoeff c o p d (X (Sum.inl 0) * X (Sum.inr 0)) =
      X (Sum.inl 0) * X (Sum.inr 0) * creation p d -
        C c * X (Sum.inr 0) * creation p (o 0 + d) := by
  have h : annihilation c o (X (Sum.inl 0) * X (Sum.inr 0)) =
      Polynomial.monomial 0 (X (Sum.inl 0) * X (Sum.inr 0)) -
        Polynomial.monomial (o 0) (C c * X (Sum.inr 0)) := by
    simp [annihilation, sub_mul]
  change Polynomial.lsum _ (annihilation c o _) = _
  rw [h, map_sub, lsum_monomial, lsum_monomial]
  simp

private theorem vertexMode_vertexState (e n : ℤ) (nm : ℤ × ℤ) :
    vertexMode e n (vertexState nm) = Finsupp.single (nm + (e, 2 * e))
      (creation (fun k => (2 * e : ℂ) • X (Sum.inl k)) (-n - 2 - e * (2 * nm.1 + nm.2))) := by
  rw [vertexMode, vertexState, Finsupp.lsum_single, LinearMap.comp_apply, vertexCoeff_one,
    Finsupp.lsingle_apply]

/-- The powers of `z` below the leading one do not occur on a vertex state. -/
theorem vertexMode_vertexState_of_neg {e n : ℤ} {nm : ℤ × ℤ}
    (h : -n - 2 - e * (2 * nm.1 + nm.2) < 0) : vertexMode e n (vertexState nm) = 0 := by
  rw [vertexMode_vertexState, creation_of_neg _ h, Finsupp.single_zero]

/-- The leading coefficient on a vertex state is the vertex state of the sum of the charges. -/
theorem vertexMode_vertexState_of_eq {e n : ℤ} {nm nm' : ℤ × ℤ}
    (h : -n - 2 - e * (2 * nm.1 + nm.2) = 0) (h' : nm + (e, 2 * e) = nm') :
    vertexMode e n (vertexState nm) = vertexState nm' := by
  rw [vertexMode_vertexState, h, creation_zero, h', vertexState]

/-- The field of the state `V_{e, 2e}` gives this state back: it is regular on the vacuum, and its
value there at `z = 0` is the state. -/
theorem vertexMode_vacuum (e : ℤ) {n : ℤ} (hn : -2 ≤ n) :
    vertexMode e n (vertexState 0) = if n = -2 then vertexState (e, 2 * e) else 0 := by
  split_ifs with h
  · exact vertexMode_vertexState_of_eq (by simp [h]) (zero_add _)
  · exact vertexMode_vertexState_of_neg (by simp; omega)

private theorem twistedVertexMode_single (e n : ℤ) (i : Fin 2) (q : Fock) :
    twistedVertexMode e n (Finsupp.single i q) = ((-1) ^ (i : ℕ) / 16 : ℂ) • Finsupp.single i
      (vertexCoeff (2 * e) (fun k => 2 * k + 1)
        (fun k => if Even k then (4 * e : ℂ) • X (Sum.inl (k / 2)) else 0) (-2 * n) q) := by
  rw [twistedVertexMode, Finsupp.lsum_single]
  rfl

private theorem twistedVertexMode_twistField (e : ℤ) (j : Fin 2) :
    twistedVertexMode e 0 (twistField j) = ((-1) ^ (j : ℕ) / 16 : ℂ) • twistField j := by
  rw [twistField, twistedVertexMode_single, vertexCoeff_one, mul_zero, creation_zero]

private theorem twistedVertexMode_twistPartner {e : ℤ} (he : e ^ 2 = 1) (j : Fin 2) :
    twistedVertexMode e 0 (twistPartner j) = (-7 * (-1) ^ (j : ℕ) / 16 : ℂ) • twistPartner j := by
  have h : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
  rw [twistPartner, twistedVertexMode_single, vertexCoeff_pair, mul_zero, creation_zero]
  simp only [mul_zero, zero_add, Nat.cast_one, add_zero, creation_one, Even.zero, if_true,
    Nat.zero_div]
  have h1 : X (Sum.inl 0) * X (Sum.inr 0) * 1 - C (2 * (e : ℂ)) * X (Sum.inr 0) *
      (4 * (e : ℂ)) • X (Sum.inl 0) = (-7 : ℂ) • (X (Sum.inl 0) * X (Sum.inr 0) : Fock) := by
    have h2 : (C (2 * (e : ℂ)) : Fock) * C (4 * (e : ℂ)) = C 8 := by
      rw [← C_mul]
      congr 1
      linear_combination 8 * h
    have h3 : (C (-7) : Fock) = 1 - C 8 := by
      rw [← C_1, ← C_sub]
      norm_num
    rw [smul_eq_C_mul, smul_eq_C_mul, h3]
    linear_combination -(X (Sum.inl 0) * X (Sum.inr 0) : Fock) * h2
  rw [h1, ← Finsupp.smul_single, smul_smul]
  congr 1
  ring

/-! ### The zero modes of the stress tensors -/

/-- `∑ a₋ₖ aₖ` over the positive modes on the Fock space, the creation operator number `k` having
the mode `-(k + o)`. -/
def oscillatorEnergy (o : ℂ) : Fock →ₗ[ℂ] Fock :=
  (mkDerivation ℂ (Sum.elim (fun k : ℕ => ((k : ℂ) + o) • X (Sum.inl k)) fun _ => 0)).toLinearMap

/-- The zero mode `L₀` of the stress tensor `½ :J²:` of the boson at `R = 1`: `½ a₀² + ∑ a₋ₖ aₖ` on
the untwisted states and `1/16 + ∑ a₋ᵣ aᵣ` on the twisted ones. -/
def bosonEnergy : Module.End ℂ (StateSpace × TwistedStateSpace) :=
  (Finsupp.lsum ℂ fun nm => Finsupp.lsingle nm ∘ₗ
      (oscillatorEnergy 1 + ((conformalWeight 1 nm).1 : ℂ) • LinearMap.id)).prodMap
    (Finsupp.mapRange.linearMap (oscillatorEnergy (1 / 2) + (1 / 16 : ℂ) • LinearMap.id))

/-- The zero mode `L₀` of the stress tensor `¼ :J²: + ((-1)ⁱ/4) (V_{1,2} + V_{-1,-2})` of the Ising
model number `i`, for `i = 0, 1`. -/
def isingEnergy (i : Fin 2) : Module.End ℂ (StateSpace × TwistedStateSpace) :=
  (2⁻¹ : ℂ) • bosonEnergy + ((-1) ^ (i : ℕ) / 4 : ℂ) •
    (vertexMode 1 0 + vertexMode (-1) 0).prodMap (twistedVertexMode 1 0 + twistedVertexMode (-1) 0)

/-- The two zero modes add up to that of the boson. -/
theorem isingEnergy_add : isingEnergy 0 + isingEnergy 1 = bosonEnergy := by
  simp only [isingEnergy, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  module

private theorem oscillatorEnergy_one (o : ℂ) : oscillatorEnergy o 1 = 0 := by
  simp [oscillatorEnergy]

private theorem oscillatorEnergy_pair (o : ℂ) :
    oscillatorEnergy o (X (Sum.inl 0) * X (Sum.inr 0)) =
      o • (X (Sum.inl 0) * X (Sum.inr 0)) := by
  simp [oscillatorEnergy, mkDerivation_X, mul_comm]

/-- A vertex state has the weight `p²/2` for the boson. -/
theorem bosonEnergy_vertexState (nm : ℤ × ℤ) : bosonEnergy (vertexState nm, 0) =
    ((conformalWeight 1 nm).1 : ℂ) • (vertexState nm, 0) := by
  simp [bosonEnergy, vertexState, oscillatorEnergy_one]

private theorem isingEnergy_apply (i : Fin 2) (ψ : StateSpace) (χ : TwistedStateSpace) :
    isingEnergy i (ψ, χ) = (2⁻¹ : ℂ) • bosonEnergy (ψ, χ) + ((-1) ^ (i : ℕ) / 4 : ℂ) •
      (vertexMode 1 0 ψ + vertexMode (-1) 0 ψ,
        twistedVertexMode 1 0 χ + twistedVertexMode (-1) 0 χ) := rfl

/-! ### The values on the products of primary fields -/

/-- The vacuum has weight zero in both models. -/
theorem isingEnergy_vacuum (i : Fin 2) : isingEnergy i (vertexState 0, 0) = 0 := by
  rw [isingEnergy_apply, bosonEnergy_vertexState, vertexMode_vertexState, vertexMode_vertexState,
    creation_of_neg _ (by simp), creation_of_neg _ (by simp)]
  simp [conformalWeight, momentumWinding]

/-- The vertex states of the momenta `1` and `-1`. The vertex operators exchange `V_{1,0}` with
`V_{0,-2}` and `V_{-1,0}` with `V_{0,2}`. -/
theorem isingEnergy_vertexState (i : Fin 2) {nm nm' : ℤ × ℤ}
    (h : (2 * nm.1 + nm.2 = 2 ∧ nm' = nm - (1, 2)) ∨ (2 * nm.1 + nm.2 = -2 ∧ nm' = nm + (1, 2))) :
    isingEnergy i (vertexState nm, 0) =
      (4⁻¹ : ℂ) • (vertexState nm + (-1 : ℂ) ^ (i : ℕ) • vertexState nm', 0) := by
  have hw : ((conformalWeight 1 nm).1 : ℂ) = 1 / 2 := by
    have h1 : (nm.1 : ℝ) + nm.2 / 2 = 1 ∨ (nm.1 : ℝ) + nm.2 / 2 = -1 := by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · left
        have : (2 * nm.1 + nm.2 : ℝ) = 2 := by exact_mod_cast h
        linarith
      · right
        have : (2 * nm.1 + nm.2 : ℝ) = -2 := by exact_mod_cast h
        linarith
    have h2 : (conformalWeight 1 nm).1 = 1 / 2 := by
      simp only [conformalWeight, momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk, div_one,
        mul_one]
      rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
    rw [h2]
    norm_num
  have hv : vertexMode 1 0 (vertexState nm) + vertexMode (-1) 0 (vertexState nm) =
      vertexState nm' := by
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [vertexMode_vertexState_of_neg (by rw [h]; norm_num),
        vertexMode_vertexState_of_eq (by rw [h]; norm_num) rfl, zero_add, sub_eq_add_neg]
      rfl
    · rw [vertexMode_vertexState_of_neg (e := -1) (by rw [h]; norm_num),
        vertexMode_vertexState_of_eq (by rw [h]; norm_num) rfl, add_zero]
      rfl
  rw [isingEnergy_apply, bosonEnergy_vertexState, hw, hv, map_zero, map_zero, add_zero]
  ext <;> simp
  ring

private theorem isingEnergy_cos (i : Fin 2) (s : ℂ) :
    isingEnergy i (vertexState (1, 0) + vertexState (-1, 0) + s • vertexState (0, 2) +
      s • vertexState (0, -2), 0) =
        (4⁻¹ : ℂ) • ((1 + (-1) ^ (i : ℕ) * s) • vertexState (1, 0) +
          (1 + (-1) ^ (i : ℕ) * s) • vertexState (-1, 0) +
            (s + (-1) ^ (i : ℕ)) • vertexState (0, 2) +
              (s + (-1) ^ (i : ℕ)) • vertexState (0, -2), 0) := by
  have h : ∀ a b c d : StateSpace, ((a + b + s • c + s • d, 0) : StateSpace × TwistedStateSpace) =
      (a, 0) + (b, 0) + s • (c, 0) + s • (d, 0) := fun a b c d => by simp
  rw [h, map_add, map_add, map_add, map_smul, map_smul,
    isingEnergy_vertexState i (nm := (1, 0)) (nm' := (0, -2)) (by simp),
    isingEnergy_vertexState i (nm := (-1, 0)) (nm' := (0, 2)) (by simp),
    isingEnergy_vertexState i (nm := (0, 2)) (nm' := (-1, 0)) (by simp),
    isingEnergy_vertexState i (nm := (0, -2)) (nm' := (1, 0)) (by simp)]
  ext1
  · simp only [Prod.fst_add, Prod.smul_fst]
    module
  · simp

/-- `2 (cos(φ + φ̄) + cos(φ - φ̄))` has the weight `1/2` in the first model and `0` in the
second. -/
theorem isingEnergy_cos_add (i : Fin 2) :
    isingEnergy i (vertexState (1, 0) + vertexState (-1, 0) + vertexState (0, 2) +
      vertexState (0, -2), 0) = (if i = 0 then 1 / 2 else 0 : ℂ) •
        (vertexState (1, 0) + vertexState (-1, 0) + vertexState (0, 2) +
          vertexState (0, -2), 0) := by
  have h := isingEnergy_cos i 1
  rw [one_smul, one_smul] at h
  rw [h]
  fin_cases i <;> ext1 <;> simp
  module

/-- `2 (cos(φ + φ̄) - cos(φ - φ̄))` has the weight `0` in the first model and `1/2` in the
second. -/
theorem isingEnergy_cos_sub (i : Fin 2) :
    isingEnergy i (vertexState (1, 0) + vertexState (-1, 0) - vertexState (0, 2) -
      vertexState (0, -2), 0) = (if i = 0 then 0 else 1 / 2 : ℂ) •
        (vertexState (1, 0) + vertexState (-1, 0) - vertexState (0, 2) -
          vertexState (0, -2), 0) := by
  have h := isingEnergy_cos i (-1)
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  rw [h]
  fin_cases i <;> ext1 <;> simp
  module

/-- The vertex states that no vertex operator meets have half of the weight of the boson in each
model. -/
theorem isingEnergy_vertexState_of_abs_lt (i : Fin 2) {nm : ℤ × ℤ} (h : |2 * nm.1 + nm.2| < 2) :
    isingEnergy i (vertexState nm, 0) =
      (((conformalWeight 1 nm).1 / 2 : ℝ) : ℂ) • (vertexState nm, 0) := by
  rw [abs_lt] at h
  rw [isingEnergy_apply, bosonEnergy_vertexState, vertexMode_vertexState_of_neg (by linarith),
    vertexMode_vertexState_of_neg (by linarith), map_zero, map_zero, add_zero, add_zero, smul_smul]
  simp [div_eq_inv_mul]

/-- `√2 cos ½(φ - φ̄)`, the product of the two spin fields, has the weight `1/16` in each model. -/
theorem isingEnergy_spin (i : Fin 2) :
    isingEnergy i (vertexStatePlus (0, 1), 0) = (1 / 16 : ℂ) • (vertexStatePlus (0, 1), 0) := by
  have h : ∀ s : ℤ, |s| = 1 → isingEnergy i (vertexState (0, s), 0) =
      (1 / 16 : ℂ) • (vertexState (0, s), 0) := fun s hs => by
    rw [isingEnergy_vertexState_of_abs_lt i (by simp [hs])]
    congr 1
    have : (s : ℝ) ^ 2 = 1 := by
      rw [← sq_abs, show |(s : ℝ)| = 1 by exact_mod_cast hs, one_pow]
    simp only [conformalWeight, momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk, div_one,
      mul_one, Int.cast_zero, zero_add, div_pow, this]
    norm_num
  have h1 : (vertexStatePlus (0, 1), (0 : TwistedStateSpace)) =
      ((Real.sqrt 2 : ℂ))⁻¹ • ((vertexState (0, 1), 0) + (vertexState (0, -1), 0)) := by
    simp [vertexStatePlus]
  rw [h1, map_smul, map_add, h 1 (by simp), h (-1) (by simp), ← smul_add, smul_comm]

/-- `a₋₁ ā₋₁ |0⟩`, the product of the two energy fields, has the weight `1/2` in each model. -/
theorem isingEnergy_pair (i : Fin 2) :
    isingEnergy i (Finsupp.single 0 (X (Sum.inl 0) * X (Sum.inr 0)), 0) =
      (1 / 2 : ℂ) • (Finsupp.single 0 (X (Sum.inl 0) * X (Sum.inr 0)), 0) := by
  have h1 : ∀ e : ℤ, vertexMode e 0 (Finsupp.single 0 (X (Sum.inl 0) * X (Sum.inr 0))) = 0 :=
    fun e => by
      rw [vertexMode, Finsupp.lsum_single, LinearMap.comp_apply, vertexCoeff_pair,
        creation_of_neg _ (by simp), creation_of_neg _ (by simp)]
      simp
  have h2 : bosonEnergy (Finsupp.single 0 (X (Sum.inl 0) * X (Sum.inr 0)), 0) =
      (Finsupp.single 0 (X (Sum.inl 0) * X (Sum.inr 0)), 0) := by
    simp [bosonEnergy, oscillatorEnergy_pair, conformalWeight, momentumWinding]
  rw [isingEnergy_apply, h1, h1, h2, map_zero, map_zero, add_zero, add_zero]
  simp

/-- The twist field over a fixed point is the spin field of one of the models: it has the weight
`1/16` there and `0` in the other one. -/
theorem isingEnergy_twistField (i j : Fin 2) : isingEnergy i (0, twistField j) =
    (if i = j then 1 / 16 else 0 : ℂ) • (0, twistField j) := by
  have h : bosonEnergy (0, twistField j) = (1 / 16 : ℂ) • (0, twistField j) := by
    simp [bosonEnergy, twistField, oscillatorEnergy_one]
  rw [isingEnergy_apply, h, twistedVertexMode_twistField, twistedVertexMode_twistField]
  fin_cases i <;> fin_cases j <;> ext <;> simp <;> ring

/-- The partner of a twist field is the product of the spin field of one model and the energy field
of the other: it has the weights `1/16` and `1/2`. -/
theorem isingEnergy_twistPartner (i j : Fin 2) : isingEnergy i (0, twistPartner j) =
    (if i = j then 1 / 16 else 1 / 2 : ℂ) • (0, twistPartner j) := by
  have h : bosonEnergy (0, twistPartner j) = (9 / 16 : ℂ) • (0, twistPartner j) := by
    simp only [bosonEnergy, twistPartner, LinearMap.prodMap_apply, map_zero,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, oscillatorEnergy_pair, ← add_smul, Prod.smul_mk,
      smul_zero, Finsupp.smul_single]
    norm_num
  rw [isingEnergy_apply, h, twistedVertexMode_twistPartner (by norm_num),
    twistedVertexMode_twistPartner (by norm_num)]
  fin_cases i <;> fin_cases j <;> ext <;> simp <;> ring

end ComplementaryLemmas.IsingDecoupling
