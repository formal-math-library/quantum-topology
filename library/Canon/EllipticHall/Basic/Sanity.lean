/-
Tests for the elliptic Hall algebra.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.EllipticHall.Bracket
import Canon.Lemmas.EllipticHall.EmptyTriangle
import Canon.Lemmas.EllipticHall.QuantumTorus
import Canon.Lemmas.FurtherTheory.EllipticHall.Generators
import Canon.Lemmas.FurtherTheory.EllipticHall.TorusRepresentation
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for `EllipticHall.HallAlgebra` and `EllipticHall.DiagonalAlgebra`

* The two families of relations, and their first instances `[u₀₁, u₁₀] = u₁₁` and
  `[u₁₂, u₁₀] = [2]² u₂₂`.
* Which triangles are empty.
* The terms `θ_z / α₁` in degrees one and two, the constants in the notation of Burban and
  Schiffmann, their limit at `q = t`, and the equality of `E_(q,q)` with the specialised algebra.
* For general `q` and `t`: the commutator of `u₁₂` and `u₁₀`, the exponential series through its
  differential equation, the symmetry in `q`, `t⁻¹`, `q⁻¹ t`, the four elements that generate the
  algebra, its action on functions on the lattice, which shows that the `u_x` are linearly
  independent and commute on one line only, and the action of one half on symmetric functions.
* The action of `SL₂(ℤ)`.
* The quantum torus is a quotient of the specialised algebra, so no generator is zero, crossing
  generators do not commute.
* The normalised generators satisfy `[w_x, w_y] = (s^D - s^(-D)) w_(x+y)` for all `x` and `y`, in
  the specialised algebra and in the quantum torus.
-/

noncomputable section

namespace EllipticHall.Tests

open Matrix FreeAlgebra

variable {K : Type*} [Field K]

/-- The vector `(a, b)`, when it is not the origin. -/
abbrev vec (a b : ℤ) (h : (a, b) ≠ (0 : ℤ × ℤ) := by decide) : Index := ⟨(a, b), h⟩

/-! ### Triangles -/

/-- The standard triangle is empty. -/
theorem isEmptyTriangle_standard : IsEmptyTriangle (1, 0) (0, 1) := by
  refine ⟨by decide, fun z ⟨h1, h2, h3⟩ => ?_⟩
  simp [det] at h1 h2 h3
  omega

/-- The triangle `0, (1,0), (2,2)` is empty, although its last side contains a lattice point. -/
theorem isEmptyTriangle_two : IsEmptyTriangle (1, 0) (1, 2) := by
  refine ⟨by decide, fun z ⟨h1, h2, h3⟩ => ?_⟩
  simp [det] at h1 h2 h3
  omega

/-- The same triangle run the other way round is empty too: the sign of the determinant does not
matter. -/
theorem isEmptyTriangle_reversed : IsEmptyTriangle (0, 1) (1, 0) := by
  refine ⟨by decide, fun z ⟨h1, h2, h3⟩ => ?_⟩
  simp [det] at h1 h2 h3
  omega

/-- The triangle `0, (1,0), (5,3)` contains `(2,1)`. -/
theorem not_isEmptyTriangle : ¬ IsEmptyTriangle (1, 0) (4, 3) := fun h =>
  h.2 (2, 1) (by decide)

/-- A segment is not a triangle. -/
theorem not_isEmptyTriangle_segment : ¬ IsEmptyTriangle (1, 0) (2, 0) := fun h =>
  h.1 (by decide)

/-- The triangle `0, (2,0), (0,2)` is empty; it is excluded from the relations by `deg = 2`. -/
theorem deg_two : deg (2, 0) = 2 ∧ deg (0, 3) = 3 ∧ deg (4, 6) = 2 ∧ deg (-3, 5) = 1 := by
  decide

/-! ### Terms -/

/-- A composition of one has one block, of size one. -/
theorem hallTerm_primitive (q t : K) (z : Index) (hz : deg (z : ℤ × ℤ) = 1)
    (hα : alpha q t 1 ≠ 0) : hallTerm q t z = gen z := by
  have hp : ∀ (r : ℕ) (hr : 0 < r), r = 1 → scale (primitiveIndex z) r hr = z := by
    rintro r hr rfl
    apply Subtype.ext
    show ((1 : ℕ) : ℤ) • primitivePart (z : ℤ × ℤ) = _
    rw [← hz]
    exact deg_zsmul_primitivePart _
  have : Subsingleton (Composition 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [composition_card]; norm_num)
  rw [hallTerm_of_ne q t hα, theta, expCoeff, hz, Fintype.sum_subsingleton _ (Composition.ones 1)]
  have hl : (Composition.ones 1).length = 1 := Composition.ones_length 1
  have hb : ∀ j, (Composition.ones 1).blocksFun j = 1 := Composition.ones_blocksFun 1
  rw [List.ofFn_congr hl, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
    hp _ _ (hb _), hb]
  simp [hl, smul_smul, inv_mul_cancel₀ hα]

/-- In degree two the exponential gives `θ = α₂ u_(2p) + α₁² u_p² / 2`. -/
theorem expCoeff_two (q t : K) (p : Index) :
    expCoeff q t p 2 = alpha q t 2 • gen (scale p 2 two_pos) +
      ((2 : K)⁻¹ * alpha q t 1 * alpha q t 1) • (gen (scale p 1 one_pos) * gen (scale p 1 one_pos)) := by
  have hu : (Finset.univ : Finset (Composition 2)) =
      {Composition.single 2 two_pos, Composition.ones 2} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair (by decide), composition_card]; rfl)).symm
  rw [expCoeff, hu, Finset.sum_pair (by decide)]
  congr 1
  · have hl : (Composition.single 2 two_pos).length = 1 := rfl
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, hl,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    rfl
  · change ((2).factorial : K)⁻¹ • ([alpha q t 1 • gen (scale p 1 one_pos),
      alpha q t 1 • gen (scale p 1 one_pos)] : List (FreeAlgebra K Index)).prod = _
    rw [Nat.factorial_two, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
      smul_mul_smul_comm, smul_smul, Nat.cast_ofNat, mul_assoc]

/-- The constants are those of Burban and Schiffmann at `σ = q`, `σ̄ = t⁻¹`. -/
theorem alpha_eq_burbanSchiffmann (σ σ' : K) (i : ℕ) :
    alpha σ σ'⁻¹ i = (1 - σ ^ i) * (1 - σ' ^ i) * (1 - (σ * σ')⁻¹ ^ i) / i := by
  rw [alpha, inv_inv, mul_inv]

/-- The two Frobenius parameters may be exchanged. -/
theorem alpha_swap (q t : K) (i : ℕ) : alpha t⁻¹ q⁻¹ i = alpha q t i := by
  rw [alpha, alpha, inv_inv, inv_inv, mul_comm t q⁻¹]
  ring

/-- The constant `α_i` has a simple zero at `q = t`, and the ratio `α_i / α₁` tends to
`([i]_s)²` for `q = t = s⁻²`: the ratio is a product of geometric sums. -/
theorem alpha_div_alpha_one (q t : K) (i : ℕ) (h : alpha q t 1 ≠ 0) :
    alpha q t i / alpha q t 1 =
      (∑ j ∈ Finset.range i, q ^ j) * (∑ j ∈ Finset.range i, t⁻¹ ^ j) *
        (∑ j ∈ Finset.range i, (q⁻¹ * t) ^ j) / i := by
  rw [div_eq_iff h, alpha, alpha, ← mul_neg_geom_sum q i, ← mul_neg_geom_sum t⁻¹ i,
    ← mul_neg_geom_sum (q⁻¹ * t) i, pow_one, pow_one, pow_one, Nat.cast_one, div_one]
  ring

/-- At `q = t = s⁻²` the value of the ratio is `([2]_s)²` in degree two. -/
theorem diagonal_value_two [CharZero K] (s : Kˣ) :
    let q : K := ((s⁻¹ : Kˣ) : K) ^ 2
    (∑ j ∈ Finset.range 2, q ^ j) * (∑ j ∈ Finset.range 2, q⁻¹ ^ j) *
        (∑ j ∈ Finset.range 2, (q⁻¹ * q) ^ j) / (2 : ℕ) =
      QuantumGroup.qInt s 2 ^ 2 := by
  simp [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
  field_simp
  ring

/-- At `q = t = s⁻²` the ratio `α_d / α₁` has the value `([d]_s)²` in every degree `d`: the
coefficient of `u_z` in `DiagonalAlgebra`. -/
theorem diagonal_value [CharZero K] (s : Kˣ) (d : ℕ) :
    let q : K := ((s⁻¹ : Kˣ) : K) ^ 2
    (∑ j ∈ Finset.range d, q ^ j) * (∑ j ∈ Finset.range d, q⁻¹ ^ j) *
        (∑ j ∈ Finset.range d, (q⁻¹ * q) ^ j) / d =
      QuantumGroup.qInt s d ^ 2 := by
  intro q
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [QuantumGroup.qInt]
  have h1 : ∀ (u : Kˣ) (e : ℤ), (∀ k : ℕ, ((u : K) ^ 2) ^ k = ((u ^ (2 * (k : ℤ)) : Kˣ) : K)) →
      ((u ^ e : Kˣ) : K) * ∑ j ∈ Finset.range d, ((u : K) ^ 2) ^ j =
        ∑ j ∈ Finset.range d, ((u ^ (e + 2 * (j : ℤ)) : Kˣ) : K) := fun u e h => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h j, ← Units.val_mul, ← _root_.zpow_add]
  have h2 : ∀ (u : Kˣ) (k : ℕ), ((u : K) ^ 2) ^ k = ((u ^ (2 * (k : ℤ)) : Kˣ) : K) := fun u k => by
    rw [← pow_mul, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      Units.val_pow_eq_pow_val]
  have hS : QuantumGroup.qInt s d =
      ∑ j ∈ Finset.range d, ((s ^ ((d : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K) := by
    rw [QuantumGroup.qInt, Int.natAbs_natCast, Int.sign_natCast_of_ne_zero hd.ne', Int.cast_one,
      one_mul]
  have hA : ((s ^ ((d : ℤ) - 1) : Kˣ) : K) * ∑ j ∈ Finset.range d, q ^ j =
      QuantumGroup.qInt s d := by
    have := h1 s⁻¹ (-((d : ℤ) - 1)) (h2 _)
    rw [hS]
    refine (Eq.trans ?_ this).trans (Finset.sum_congr rfl fun j _ => ?_)
    · rw [inv_zpow', neg_neg]
    · rw [inv_zpow']; ring_nf
  have hB : ((s ^ (-((d : ℤ) - 1)) : Kˣ) : K) * ∑ j ∈ Finset.range d, q⁻¹ ^ j =
      QuantumGroup.qInt s d := by
    have hq : q⁻¹ = (s : K) ^ 2 := by simp [q]
    rw [hq, h1 s _ (h2 _), hS, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : ((d - 1 - j : ℕ) : ℤ) = (d : ℤ) - 1 - j := by
      have := Finset.mem_range.1 hj; omega
    rw [this]; ring_nf
  have hC : (∑ j ∈ Finset.range d, (q⁻¹ * q) ^ j) = (d : K) := by
    simp [inv_mul_cancel₀ (show q ≠ 0 by simp [q])]
  have hs : ((s ^ ((d : ℤ) - 1) : Kˣ) : K) * ((s ^ (-((d : ℤ) - 1)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [hC, mul_div_assoc, div_self (Nat.cast_ne_zero.2 hd.ne'), mul_one, sq]
  nth_rewrite 1 [← hA]
  rw [← hB, mul_mul_mul_comm, hs, one_mul]

/-- Where `α₁ ≠ 0` the cancelled quotient is `α_i / α₁`. -/
theorem alphaRatio_eq_div (q t : K) (i : ℕ) (h : alpha q t 1 ≠ 0) :
    alphaRatio q t i = alpha q t i / alpha q t 1 :=
  (alpha_div_alpha_one q t i h).symm

/-- In degree two the term is `(α₂ / α₁) u_(2p) + α₁ u_p² / 2` for all parameters, those with
`α₁ = 0` too: no value jumps where `α₁` vanishes. -/
theorem hallTerm_two (q t : K) (z : Index) (hz : deg (z : ℤ × ℤ) = 2) :
    hallTerm q t z = alphaRatio q t 2 • gen z + ((2 : K)⁻¹ * alpha q t 1) •
      (gen (scale (primitiveIndex z) 1 one_pos) * gen (scale (primitiveIndex z) 1 one_pos)) := by
  by_cases h : alpha q t 1 = 0
  · rw [hallTerm_of_eq q t h, h, mul_zero, zero_smul, add_zero, hz]
  have hp : scale (primitiveIndex z) 2 two_pos = z := by
    apply Subtype.ext
    show ((2 : ℕ) : ℤ) • primitivePart (z : ℤ × ℤ) = _
    rw [← hz]
    exact deg_zsmul_primitivePart _
  rw [hallTerm_of_ne q t h, theta, hz, expCoeff_two, hp, smul_add, smul_smul, smul_smul,
    alphaRatio_eq_div q t 2 h]
  congr 2
  · rw [div_eq_inv_mul]
  · field_simp

/-- At `q = t = s⁻²` the term is `([d]_s)² u_z`. -/
theorem hallTerm_diagonal [CharZero K] (s : Kˣ) (z : Index) :
    hallTerm (((s⁻¹ : Kˣ) : K) ^ 2) (((s⁻¹ : Kˣ) : K) ^ 2) z = diagonalTerm s z := by
  have h : alpha (((s⁻¹ : Kˣ) : K) ^ 2) (((s⁻¹ : Kˣ) : K) ^ 2) 1 = 0 := by
    simp [alpha]
  rw [hallTerm_of_eq _ _ h, diagonalTerm]
  exact congrArg (fun c : K => c • gen z) (diagonal_value s _)

/-- At `q = t = 1` the term of `(2, 2)` is `2² u_(2,2)`, not zero. -/
theorem hallTerm_one_two :
    hallTerm (1 : ℚ) 1 ⟨(2, 2), by decide⟩ = (4 : ℚ) • gen ⟨(2, 2), by decide⟩ := by
  rw [hallTerm_of_eq _ _ (by norm_num [alpha]), show deg (2, 2) = 2 by decide]
  congr 1
  norm_num [alphaRatio, Finset.sum_range_succ]

/-- At `q = t = s⁻²` the elliptic Hall algebra is the specialised algebra, generator to
generator. -/
theorem exists_algEquiv_diagonal [CharZero K] (s : Kˣ) :
    ∃ e : HallAlgebra (((s⁻¹ : Kˣ) : K) ^ 2) (((s⁻¹ : Kˣ) : K) ^ 2) ≃ₐ[K] DiagonalAlgebra s,
      ∀ x, e (HallAlgebra.u _ _ x) = DiagonalAlgebra.u s x := by
  have key : ∀ T : Index → FreeAlgebra K Index, T = diagonalTerm s →
      ∃ e : RingQuot (IsHallRelation T) ≃ₐ[K] DiagonalAlgebra s,
        ∀ x, e (RingQuot.mkAlgHom K (IsHallRelation T) (gen x)) = DiagonalAlgebra.u s x := by
    rintro T rfl
    exact ⟨AlgEquiv.refl, fun _ => rfl⟩
  exact key _ (funext (hallTerm_diagonal s))

/-! ### Relations -/

/-- Generators on one line commute. -/
theorem hall_collinear (q t : K) (x y : Index) (h : det (x : ℤ × ℤ) y = 0) :
    Commute (HallAlgebra.u q t x) (HallAlgebra.u q t y) := by
  have h1 := RingQuot.mkAlgHom_rel K (IsHallRelation.collinear (T := hallTerm q t) x y h)
  rw [map_mul, map_mul] at h1
  exact h1

/-- The commutator of the two basic generators is `u₁₁`. -/
theorem hall_commutator_basic (q t : K) (hα : alpha q t 1 ≠ 0) :
    HallAlgebra.u q t (vec 0 1) * HallAlgebra.u q t (vec 1 0) -
        HallAlgebra.u q t (vec 1 0) * HallAlgebra.u q t (vec 0 1) =
      HallAlgebra.u q t (vec 1 1) := by
  have h := RingQuot.mkAlgHom_rel K (IsHallRelation.triangle (T := hallTerm q t) (vec 1 0) (vec 0 1)
    (vec 1 1) (by decide) isEmptyTriangle_standard rfl)
  rw [map_sub, map_mul, map_mul, map_smul, hallTerm_primitive q t (vec 1 1) (by decide) hα] at h
  rw [show Int.sign (det (1, 0) (0, 1)) = 1 by decide, Int.cast_one, one_smul] at h
  exact h

/-- In the specialised algebra generators on one line commute. -/
theorem diagonal_collinear (s : Kˣ) (x y : Index) (h : det (x : ℤ × ℤ) y = 0) :
    Commute (DiagonalAlgebra.u s x) (DiagonalAlgebra.u s y) := by
  have h1 := RingQuot.mkAlgHom_rel K (IsHallRelation.collinear (T := diagonalTerm s) x y h)
  rw [map_mul, map_mul] at h1
  exact h1

/-- The commutator of the two basic generators of the specialised algebra is `u₁₁`. -/
theorem diagonal_commutator_basic (s : Kˣ) :
    DiagonalAlgebra.u s (vec 0 1) * DiagonalAlgebra.u s (vec 1 0) -
        DiagonalAlgebra.u s (vec 1 0) * DiagonalAlgebra.u s (vec 0 1) =
      DiagonalAlgebra.u s (vec 1 1) := by
  have h := RingQuot.mkAlgHom_rel K
    (IsHallRelation.triangle (T := diagonalTerm s) (vec 1 0) (vec 0 1)
    (vec 1 1) (by decide) isEmptyTriangle_standard rfl)
  rw [map_sub, map_mul, map_mul, map_smul, diagonalTerm, map_smul] at h
  rw [show Int.sign (det (1, 0) (0, 1)) = 1 by decide, show deg (1, 1) = 1 by decide,
    Int.cast_one, one_smul] at h
  simp [QuantumGroup.qInt] at h
  exact h

/-- The squared quantum integer appears when the sum is not primitive. -/
theorem diagonal_commutator_two (s : Kˣ) :
    DiagonalAlgebra.u s (vec 1 2) * DiagonalAlgebra.u s (vec 1 0) -
        DiagonalAlgebra.u s (vec 1 0) * DiagonalAlgebra.u s (vec 1 2) =
      ((s : K) + ((s⁻¹ : Kˣ) : K)) ^ 2 • DiagonalAlgebra.u s (vec 2 2) := by
  have h := RingQuot.mkAlgHom_rel K
    (IsHallRelation.triangle (T := diagonalTerm s) (vec 1 0) (vec 1 2)
    (vec 2 2) (by decide) isEmptyTriangle_two rfl)
  rw [map_sub, map_mul, map_mul, map_smul, diagonalTerm, map_smul] at h
  rw [show Int.sign (det (1, 0) (1, 2)) = 1 by decide, show deg (2, 2) = 2 by decide,
    Int.cast_one, one_smul] at h
  simp [QuantumGroup.qInt, Finset.sum_range_succ] at h
  exact h.trans (by simp [show Int.sign 2 = 1 from rfl]; rfl)

/-! ### General parameters -/

/-- For all parameters `[u_(1,2), u_(1,0)] = (α₂ / α₁) u_(2,2) + (α₁ / 2) u_(1,1)²`. -/
theorem hall_commutator_two [CharZero K] (q t : K) :
    HallAlgebra.u q t ⟨(1, 2), by decide⟩ * HallAlgebra.u q t ⟨(1, 0), by decide⟩ -
        HallAlgebra.u q t ⟨(1, 0), by decide⟩ * HallAlgebra.u q t ⟨(1, 2), by decide⟩ =
      ((1 + q) * (1 + t⁻¹) * (1 + q⁻¹ * t) / 2) • HallAlgebra.u q t ⟨(2, 2), by decide⟩ +
        ((1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t) / 2) •
          HallAlgebra.u q t ⟨(1, 1), by decide⟩ ^ 2 := by
  rw [FurtherTheory.u_commutator q t (vec 1 0) (vec 1 2) (vec 2 2) (by decide) isEmptyTriangle_two
    rfl, hallTerm_two q t (vec 2 2) (by decide), show Int.sign (det (1, 0) (1, 2)) = 1 by decide,
    Int.cast_one, one_smul, map_add, map_smul, map_smul, map_mul, sq,
    show scale (primitiveIndex (vec 2 2)) 1 one_pos = vec 1 1 from Subtype.ext (by decide)]
  congr 2
  · simp [alphaRatio, Finset.sum_range_succ]
  · simp [alpha, div_eq_inv_mul]

/-- **The exponential series.**  On the ray of a primitive vector `p` there are elements `θ_d` with
`θ₀ = 1` and `z θ'(z) = (∑ r α_r u_(r p) z^r) θ(z)`, the differential equation of the exponential,
such that `α₁ [u_y, u_x] = sign (det x y) θ_d` for every empty triangle with `x + y = d p`. -/
theorem hall_exponential [CharZero K] (q t : K) (p : Index) (hp : deg (p : ℤ × ℤ) = 1) :
    ∃ θ : ℕ → HallAlgebra q t, θ 0 = 1 ∧
      (∀ d : ℕ, ((d : K) + 1) • θ (d + 1) = ∑ r ∈ Finset.range (d + 1),
        ((1 - q ^ (r + 1)) * (1 - t⁻¹ ^ (r + 1)) * (1 - (q⁻¹ * t) ^ (r + 1))) •
          (HallAlgebra.u q t (scale p (r + 1) r.succ_pos) * θ (d - r))) ∧
      ∀ (x y : Index) (d : ℕ), deg (x : ℤ × ℤ) = 1 → IsEmptyTriangle x y →
        (x : ℤ × ℤ) + y = (d : ℤ) • (p : ℤ × ℤ) →
          ((1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t)) •
              (HallAlgebra.u q t y * HallAlgebra.u q t x -
                HallAlgebra.u q t x * HallAlgebra.u q t y) =
            (Int.sign (det x y) : K) • θ d :=
  FurtherTheory.exists_exponentialSeries q t p hp

/-- Parameters with the same constants give the same algebra. -/
theorem exists_algEquiv_of_alpha {q t q' t' : K} (h : ∀ i, alpha q t i = alpha q' t' i)
    (h' : ∀ i, alphaRatio q t i = alphaRatio q' t' i) :
    ∃ e : HallAlgebra q t ≃ₐ[K] HallAlgebra q' t',
      ∀ x, e (HallAlgebra.u q t x) = HallAlgebra.u q' t' x := by
  have key : ∀ T : Index → FreeAlgebra K Index, T = hallTerm q' t' →
      ∃ e : RingQuot (IsHallRelation T) ≃ₐ[K] HallAlgebra q' t',
        ∀ x, e (RingQuot.mkAlgHom K (IsHallRelation T) (gen x)) = HallAlgebra.u q' t' x := by
    rintro T rfl
    exact ⟨AlgEquiv.refl, fun _ => rfl⟩
  refine key _ (funext fun z => ?_)
  by_cases hα : alpha q t 1 = 0
  · rw [hallTerm_of_eq _ _ hα, hallTerm_of_eq _ _ ((h 1).symm.trans hα), h']
  · rw [hallTerm_of_ne _ _ hα, hallTerm_of_ne _ _ fun e => hα ((h 1).trans e)]
    simp only [theta, expCoeff, h]

/-- **The symmetry in the parameters** `q`, `t⁻¹` and `q⁻¹ t`: when two of them are exchanged the
algebra stays the same, generator by generator. -/
theorem hall_symmetric {q t : K} (hq : q ≠ 0) :
    (∃ e : HallAlgebra t⁻¹ q⁻¹ ≃ₐ[K] HallAlgebra q t,
      ∀ x, e (HallAlgebra.u t⁻¹ q⁻¹ x) = HallAlgebra.u q t x) ∧
    ∃ e : HallAlgebra q (q * t⁻¹) ≃ₐ[K] HallAlgebra q t,
      ∀ x, e (HallAlgebra.u q (q * t⁻¹) x) = HallAlgebra.u q t x := by
  constructor <;> refine exists_algEquiv_of_alpha (fun i => ?_) fun i => ?_
  · exact alpha_swap q t i
  · rw [alphaRatio, alphaRatio, inv_inv, inv_inv, mul_comm t q⁻¹]
    ring
  · rw [alpha, alpha, inv_mul_cancel_left₀ hq, mul_inv, inv_inv]
    ring
  · rw [alphaRatio, alphaRatio, inv_mul_cancel_left₀ hq, mul_inv, inv_inv]
    ring

/-- **Four elements generate the algebra** when `q`, `t` and `q t⁻¹` are not roots of unity. -/
theorem hall_generators [CharZero K] {q t : K} (hq : q ≠ 0)
    (h : ∀ i : ℕ, 0 < i → q ^ i ≠ 1 ∧ t ^ i ≠ 1 ∧ q ^ i ≠ t ^ i) :
    Algebra.adjoin K {HallAlgebra.u q t (vec 1 0), HallAlgebra.u q t (vec 0 1),
      HallAlgebra.u q t (vec (-1) 0), HallAlgebra.u q t (vec 0 (-1))} = ⊤ := by
  refine top_unique ((FurtherTheory.unitSubalgebra_eq_top (q := q) (t := t) fun i hi => ?_).ge.trans
    (Algebra.adjoin_mono ?_))
  · obtain ⟨h1, h2, h3⟩ := h i hi
    simp only [alpha, inv_pow, mul_pow, ne_eq, div_eq_zero_iff, mul_eq_zero, sub_eq_zero,
      Nat.cast_eq_zero, hi.ne', or_false]
    rintro ((e | e) | e)
    · exact h1 e.symm
    · exact h2 (inv_eq_one.1 e.symm)
    · exact h3 ((inv_mul_eq_one₀ (pow_ne_zero i hq)).1 e.symm)
  · rintro _ ⟨⟨⟨a, b⟩, h0⟩, hx, rfl⟩
    have hx' : a.natAbs + b.natAbs = 1 := hx
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
      (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) := by omega
    all_goals simp

/-- The relations at `q = t = s⁻²` beside the first axis: for `k ≠ 0`,
`[u_(1,0), u_(-1,k)] = -sign(k) [k]² u_(0,k)` and `[u_(1,0), u_(0,k)] = -sign(k) u_(1,k)`. -/
theorem hall_relations_diagonal [CharZero K] (s : Kˣ) (k : ℤ) (hk : (0, k) ≠ (0 : ℤ × ℤ)) :
    let u := HallAlgebra.u (((s⁻¹ : Kˣ) : K) ^ 2) (((s⁻¹ : Kˣ) : K) ^ 2)
    let x : Index := ⟨(1, 0), by simp⟩
    let y : Index := ⟨(-1, k), by simp⟩
    let z : Index := ⟨(1, k), by simp⟩
    u x * u y - u y * u x = -((Int.sign k : K) * QuantumGroup.qInt s k ^ 2) • u ⟨(0, k), hk⟩ ∧
      u x * u ⟨(0, k), hk⟩ - u ⟨(0, k), hk⟩ * u x = -(Int.sign k : K) • u z := by
  have hk' : k ≠ 0 := fun h => hk (by rw [h]; rfl)
  intro u x y z
  have hsq : QuantumGroup.qInt s (k.natAbs : ℤ) ^ 2 = QuantumGroup.qInt s k ^ 2 := by
    have hs : (Int.sign k : K) ^ 2 = 1 := by
      rw [← Int.cast_pow, sq, ← Int.sign_mul, Int.sign_eq_one_of_pos (mul_self_pos.2 hk'),
        Int.cast_one]
    rw [QuantumGroup.qInt, QuantumGroup.qInt, Int.natAbs_natCast, mul_pow, mul_pow, hs,
      Int.sign_natCast_of_ne_zero (Int.natAbs_ne_zero.2 hk'), Int.cast_one, one_pow]
  have hone : QuantumGroup.qInt s ((1 : ℕ) : ℤ) = 1 := by simp [QuantumGroup.qInt]
  have h1 := FurtherTheory.u_commutator (((s⁻¹ : Kˣ) : K) ^ 2) (((s⁻¹ : Kˣ) : K) ^ 2) x y
    ⟨(0, k), hk⟩ (by decide) ⟨by simpa [det, x, y] using hk', ?_⟩ (by simp [x, y])
  · have h2 := FurtherTheory.u_commutator (((s⁻¹ : Kˣ) : K) ^ 2) (((s⁻¹ : Kˣ) : K) ^ 2) x
      ⟨(0, k), hk⟩ z (by decide) ⟨by simpa [det, x] using hk', ?_⟩ (by simp [x, z])
    · rw [hallTerm_diagonal, diagonalTerm, map_smul, FurtherTheory.hallMap_gen] at h1 h2
      rw [show det x y = k by simp [det, x, y], show deg (0, k) = k.natAbs by simp [deg], hsq,
        smul_smul] at h1
      rw [show det x (0, k) = k by simp [det, x], show deg (z : ℤ × ℤ) = 1 by simp [deg, z], hone,
        one_pow, one_smul] at h2
      exact ⟨by rw [← neg_sub, h1, neg_smul], by rw [← neg_sub, h2, neg_smul]⟩
    · rintro ⟨a, b⟩ ⟨e1, e2, e3⟩
      simp only [det, x, Prod.mk_add_mk] at e1 e2 e3
      have hk2 : 0 < k * k := mul_self_pos.2 hk'
      have ha : a < 1 := lt_of_mul_lt_mul_right (by linarith : a * (k * k) < 1 * (k * k)) hk2.le
      nlinarith [mul_le_mul_of_nonneg_right (by omega : a ≤ 0) hk2.le]
  · rintro ⟨a, b⟩ ⟨e1, e2, e3⟩
    simp only [det, x, y, Prod.mk_add_mk] at e1 e2 e3
    have hk2 : 0 < k * k := mul_self_pos.2 hk'
    have ha : 0 < a := pos_of_mul_pos_left (by linarith : 0 < a * (k * k)) hk2.le
    nlinarith [mul_le_mul_of_nonneg_right (Int.add_one_le_iff.2 ha) hk2.le]

/-- **The quantum torus is a representation.**  For `q = r²`, `r` not a root of unity, and every
`t ≠ 0` the algebra acts on functions on the lattice, `u_x` as `(r^(-d) - r^d)⁻¹` times the
translation by `x` twisted by `r^(det x p)`, with `d` the degree of `x`. -/
theorem hall_torus [CharZero K] {r t : K} (hr : r ≠ 0) (hr' : ∀ n : ℕ, 0 < n → r ^ n ≠ 1)
    (ht : t ≠ 0) :
    ∃ φ : HallAlgebra (r ^ 2) t →ₐ[K] Module.End K (ℤ × ℤ → K),
      ∀ (x : Index) (f : ℤ × ℤ → K) (p : ℤ × ℤ), φ (HallAlgebra.u (r ^ 2) t x) f p =
        (r⁻¹ ^ deg (x : ℤ × ℤ) - r ^ deg (x : ℤ × ℤ))⁻¹ * (r ^ det x p * f (p - x)) := by
  have hq : ∀ n : ℕ, 0 < n → qDiff (Units.mk0 r hr) n ≠ 0 := fun n hn h =>
    hr' (n + n) (by omega) (by
      rw [pow_add, mul_eq_one_iff_eq_inv₀ (pow_ne_zero n hr)]
      simpa [qDiff, sub_eq_zero] using h)
  obtain ⟨φ, hφ⟩ := FurtherTheory.exists_hallRepresentation_of_shifts (Units.mk0 r hr)
    (torusShift_mul (Units.mk0 r hr)) hq ht
  refine ⟨φ, fun x f p => (congrFun (LinearMap.congr_fun (hφ x) f) p).trans ?_⟩
  simp [torusScalar, torusShift, qDiff]

/-- For such parameters the generators are linearly independent, and two of them commute only when
their vectors lie on one line. -/
theorem hall_independent [CharZero K] {r t : K} (hr : r ≠ 0) (hr' : ∀ n : ℕ, 0 < n → r ^ n ≠ 1)
    (ht : t ≠ 0) :
    LinearIndependent K (HallAlgebra.u (r ^ 2) t) ∧ ∀ x y : Index,
      Commute (HallAlgebra.u (r ^ 2) t x) (HallAlgebra.u (r ^ 2) t y) ↔ det (x : ℤ × ℤ) y = 0 := by
  obtain ⟨φ, hφ⟩ := hall_torus hr hr' ht
  have hc : ∀ n : ℕ, 0 < n → r⁻¹ ^ n - r ^ n ≠ 0 := fun n hn h => hr' (n + n) (by omega) (by
    rw [pow_add, mul_eq_one_iff_inv_eq₀ (pow_ne_zero n hr), ← inv_pow, sub_eq_zero.1 h])
  refine ⟨linearIndependent_iff'.2 fun s g hg y hy => ?_, fun x y =>
    ⟨fun h => by_contra fun hd => ?_, hall_collinear _ _ x y⟩⟩
  · have h := congrFun (LinearMap.congr_fun (congrArg φ hg) (Pi.single 0 1)) (y : ℤ × ℤ)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, hφ] at h
    rw [Finset.sum_eq_single y (fun x _ hxy => ?_) fun h => absurd hy h, sub_self,
      Pi.single_eq_same, mul_one, map_zero, LinearMap.zero_apply, Pi.zero_apply, smul_eq_zero,
      mul_eq_zero, inv_eq_zero] at h
    · exact h.resolve_right (not_or.2 ⟨hc _ (deg_pos y.2), zpow_ne_zero _ hr⟩)
    · rw [Pi.single_eq_of_ne (sub_ne_zero.2 fun h => hxy (Subtype.ext h.symm)), mul_zero, mul_zero,
        smul_zero]
  · have h' := congrFun (LinearMap.congr_fun (congrArg φ h.eq) fun _ => 1) (0 : ℤ × ℤ)
    simp only [map_mul, Module.End.mul_apply, hφ] at h'
    rw [show det (y : ℤ × ℤ) (0 - x) = det (x : ℤ × ℤ) y by simp [det]; ring,
      show det (x : ℤ × ℤ) (0 - y) = -det (x : ℤ × ℤ) y by simp [det]; ring,
      show det (x : ℤ × ℤ) 0 = 0 by simp [det], show det (y : ℤ × ℤ) 0 = 0 by simp [det],
      zpow_zero, one_mul, one_mul, mul_one, mul_one, mul_left_comm] at h'
    have h2 := mul_left_cancel₀ (inv_ne_zero (hc _ (deg_pos x.2)))
      (mul_left_cancel₀ (inv_ne_zero (hc _ (deg_pos y.2))) h')
    have h3 : r ^ (det (x : ℤ × ℤ) y).natAbs = (r ^ (det (x : ℤ × ℤ) y).natAbs)⁻¹ := by
      rcases Int.natAbs_eq (det (x : ℤ × ℤ) y) with e | e
      · rw [e, zpow_neg, zpow_natCast] at h2
        exact h2
      · rw [e, neg_neg, zpow_neg, zpow_natCast] at h2
        exact h2.symm
    exact hr' _ (Nat.add_pos_left (Int.natAbs_pos.2 hd) _)
      (by rw [pow_add, mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hr)]; exact h3)

/-- **The action on symmetric functions.**  Over `ℚ(r, v)` the half of the algebra at `q = r²`,
`t = v²` that the `u_(m,n)` with `m ≥ 0` generate has the representation of Schiffmann and Vasserot,
with `u_(1,0)` acting as a multiple of `p₁` and the `u_(0,k)` diagonal on Macdonald functions. -/
theorem hall_symmetricFunctions :
    let F := FractionRing (MvPolynomial (Fin 2) ℚ)
    let r : F := algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0)
    let v : F := algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1)
    ∃ ρ : HallAlgebra.nonnegative (r ^ 2) (v ^ 2) →ₐ[F] Module.End F (MvPolynomial ℕ F),
      HallAlgebra.IsMacdonaldRepresentation (r ^ 2) (v ^ 2) ρ := by
  intro F r v
  have hX : ∀ i, algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
  exact SkeinStructure.Deformation.exists_isMacdonaldRepresentation (RingHom.id F)
    (r := Units.mk0 _ (hX 0)) (v := Units.mk0 _ (hX 1)) rfl rfl

/-! ### The action of `SL₂(ℤ)` -/

/-- The action permutes the generators. -/
theorem hall_slAction_u (q t : K) (γ : SpecialLinearGroup (Fin 2) ℤ) (x : Index) :
    HallAlgebra.slAction q t γ (HallAlgebra.u q t x) = HallAlgebra.u q t (moveIndex γ x) :=
  moveHom_gen _ _ γ x

/-- The action permutes the generators of the specialised algebra. -/
theorem diagonal_slAction_u (s : Kˣ) (γ : SpecialLinearGroup (Fin 2) ℤ) (x : Index) :
    DiagonalAlgebra.slAction s γ (DiagonalAlgebra.u s x) =
      DiagonalAlgebra.u s (moveIndex γ x) :=
  moveHom_gen _ _ γ x

/-- The action is one: the unit matrix acts trivially and products compose, on every element. -/
theorem diagonal_slAction_hom (s : Kˣ) (γ γ' : SpecialLinearGroup (Fin 2) ℤ)
    (e : DiagonalAlgebra s) :
    DiagonalAlgebra.slAction s 1 e = e ∧
      DiagonalAlgebra.slAction s (γ * γ') e =
        DiagonalAlgebra.slAction s γ (DiagonalAlgebra.slAction s γ' e) := by
  rw [map_one, map_mul]
  exact ⟨rfl, rfl⟩

/-- The generators `u_x` determine the action. -/
theorem diagonal_slAction_unique (s : Kˣ) (γ : SpecialLinearGroup (Fin 2) ℤ)
    (f : DiagonalAlgebra s →ₐ[K] DiagonalAlgebra s)
    (hf : ∀ x, f (DiagonalAlgebra.u s x) = DiagonalAlgebra.u s (moveIndex γ x)) :
    f = (DiagonalAlgebra.slAction s γ).toAlgHom :=
  RingQuot.ringQuot_ext' K _ _ <| FreeAlgebra.hom_ext <| funext fun x =>
    (hf x).trans (diagonal_slAction_u s γ x).symm

/-- It is an action on the generators. -/
theorem diagonal_slAction_mul (s : Kˣ) (γ γ' : SpecialLinearGroup (Fin 2) ℤ) (x : Index) :
    DiagonalAlgebra.slAction s (γ * γ') (DiagonalAlgebra.u s x) =
      DiagonalAlgebra.slAction s γ (DiagonalAlgebra.slAction s γ' (DiagonalAlgebra.u s x)) := by
  rw [diagonal_slAction_u, diagonal_slAction_u, diagonal_slAction_u]
  exact congrArg _ (Subtype.ext (moveVec_mul γ γ' x))

/-- The quarter turn `(0 -1; 1 0)` sends `u_(2,0)` to `u_(0,2)`, here at `q = t = -1`, where
`α₂ / α₁` vanishes. -/
theorem hall_slAction_rotation :
    HallAlgebra.slAction (-1 : ℚ) (-1) ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
        (HallAlgebra.u (-1) (-1) ⟨(2, 0), by decide⟩) =
      HallAlgebra.u (-1) (-1) ⟨(0, 2), by decide⟩ :=
  (hall_slAction_u _ _ _ _).trans
    (congrArg _ (Subtype.ext (by simp [moveIndex, moveVec])))

/-- The quarter turn sends `u_(2,0)` to `u_(0,2)`, here at `s = i`, where `[2] = 0`. -/
theorem diagonal_slAction_rotation :
    DiagonalAlgebra.slAction (Units.mk0 Complex.I Complex.I_ne_zero)
        ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
        (DiagonalAlgebra.u (Units.mk0 Complex.I Complex.I_ne_zero) ⟨(2, 0), by decide⟩) =
      DiagonalAlgebra.u (Units.mk0 Complex.I Complex.I_ne_zero) ⟨(0, 2), by decide⟩ :=
  (diagonal_slAction_u _ _ _).trans
    (congrArg _ (Subtype.ext (by simp [moveIndex, moveVec])))

/-- The action is by matrices on columns: `(1 1; 0 1)` sends `(0, 1)` to `(1, 1)`. -/
theorem moveVec_shear (γ : SpecialLinearGroup (Fin 2) ℤ)
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) :
    moveVec γ (0, 1) = (1, 1) ∧ moveVec γ (1, 0) = (1, 0) := by
  simp [moveVec, h]

/-- The action permutes the normalised generators `w_x = (s^(-d) - s^d) u_x`: their scalar
depends only on the degree, which every matrix of determinant one keeps. -/
theorem diagonal_slAction_normalised (s : Kˣ) (γ : SpecialLinearGroup (Fin 2) ℤ) (x : Index) :
    DiagonalAlgebra.slAction s γ
        ((((s ^ (-(deg x.1 : ℤ)) : Kˣ) : K) - ((s ^ (deg x.1 : ℤ) : Kˣ) : K)) •
          DiagonalAlgebra.u s x) =
      (((s ^ (-(deg (moveVec γ x.1) : ℤ)) : Kˣ) : K) -
          ((s ^ (deg (moveVec γ x.1) : ℤ) : Kˣ) : K)) •
        DiagonalAlgebra.u s (moveIndex γ x) := by
  rw [map_smul, diagonal_slAction_u, deg_moveVec]

/-- The shear fixes `u_(1,0)` and sends `u_(0,1)` to `u_(1,1)`: matrices act on columns. -/
theorem diagonal_slAction_shear (s : Kˣ) :
    DiagonalAlgebra.slAction s ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
        (DiagonalAlgebra.u s (vec 0 1)) = DiagonalAlgebra.u s (vec 1 1) ∧
      DiagonalAlgebra.slAction s ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
        (DiagonalAlgebra.u s (vec 1 0)) = DiagonalAlgebra.u s (vec 1 0) :=
  ⟨(diagonal_slAction_u _ _ _).trans (congrArg _ (Subtype.ext (moveVec_shear _ rfl).1)),
    (diagonal_slAction_u _ _ _).trans (congrArg _ (Subtype.ext (moveVec_shear _ rfl).2))⟩

/-- The shear fixes `u_(2,0)` and sends `u_(0,2)` to `u_(2,2)`, here at `s = i`: the matrix
itself acts on columns, not its inverse transpose, which agrees with it on the quarter turn. -/
theorem diagonal_slAction_shear_two :
    DiagonalAlgebra.slAction (Units.mk0 Complex.I Complex.I_ne_zero)
        ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
        (DiagonalAlgebra.u (Units.mk0 Complex.I Complex.I_ne_zero) ⟨(2, 0), by decide⟩) =
      DiagonalAlgebra.u (Units.mk0 Complex.I Complex.I_ne_zero) ⟨(2, 0), by decide⟩ :=
  (diagonal_slAction_u _ _ _).trans
    (congrArg _ (Subtype.ext (by simp [moveIndex, moveVec])))

/-- The reflection `(a, b) ↦ (b, a)` of determinant `-1` is outside the action: it is an
anti-automorphism, a homomorphism to the opposite algebra. -/
theorem diagonal_reflection (s : Kˣ) :
    ∃ f : DiagonalAlgebra s →ₐ[K] (DiagonalAlgebra s)ᵐᵒᵖ, ∀ x : Index,
      f (DiagonalAlgebra.u s x) = MulOpposite.op (DiagonalAlgebra.u s
        ⟨(x : ℤ × ℤ).swap, fun h => x.2 (by simpa using congrArg Prod.swap h)⟩) := by
  let σ : Index → Index := fun x =>
    ⟨(x : ℤ × ℤ).swap, fun h => x.2 (by simpa using congrArg Prod.swap h)⟩
  let g : FreeAlgebra K Index →ₐ[K] (DiagonalAlgebra s)ᵐᵒᵖ :=
    FreeAlgebra.lift K fun x => MulOpposite.op (DiagonalAlgebra.u s (σ x))
  have hg : ∀ x, g (gen x) = MulOpposite.op (DiagonalAlgebra.u s (σ x)) := fun x =>
    FreeAlgebra.lift_ι_apply _ _
  have hdet : ∀ x y : ℤ × ℤ, det x.swap y.swap = -det x y := fun x y => by
    simp only [det, Prod.fst_swap, Prod.snd_swap]
    ring
  have hdeg : ∀ x : ℤ × ℤ, deg x.swap = deg x := fun x => Int.gcd_comm _ _
  refine ⟨RingQuot.liftAlgHom K ⟨g, fun a b hr => ?_⟩,
    fun x => (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (hg x)⟩
  induction hr using IsHallRelation.elim with
  | collinear x y h =>
    rw [map_mul, map_mul, hg, hg, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
    exact congrArg _ (diagonal_collinear s (σ x) (σ y) (by rw [hdet, h, neg_zero])).eq.symm
  | triangle x y z hx he hz =>
    have he' : IsEmptyTriangle ((σ x : Index) : ℤ × ℤ) (σ y : Index) := by
      refine ⟨by rw [hdet]; exact neg_ne_zero.2 he.1, fun w hw => he.2 w.swap ?_⟩
      have e : ((σ x : Index) : ℤ × ℤ) + (σ y : Index) = ((x : ℤ × ℤ) + y).swap := rfl
      rw [e, hdet] at hw
      have h1 := hdet w.swap ((x : ℤ × ℤ) + y)
      have h2 := hdet x w.swap
      rw [Prod.swap_swap] at h1 h2
      rw [show ((σ x : Index) : ℤ × ℤ) = (x : ℤ × ℤ).swap from rfl, h1, h2] at hw
      simp only [← neg_add, neg_mul_neg] at hw
      exact hw
    have h := RingQuot.mkAlgHom_rel K (IsHallRelation.triangle (T := diagonalTerm s) (σ x) (σ y)
      (σ z) ((hdeg x).trans hx) he' (congrArg Prod.swap hz))
    rw [map_sub, map_mul, map_mul, map_smul, diagonalTerm, map_smul, hdeg,
      hdet, Int.sign_neg, Int.cast_neg] at h
    rw [map_sub, map_mul, map_mul, map_smul, hg, hg, diagonalTerm, map_smul, hg,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul,
      ← MulOpposite.op_smul]
    refine congrArg MulOpposite.op ?_
    rw [← neg_sub]
    refine (congrArg Neg.neg h).trans ?_
    exact ((congrArg Neg.neg (neg_smul ((Int.sign (det x y) : K))
      (QuantumGroup.qInt s (deg (z : ℤ × ℤ) : ℤ) ^ 2 •
        RingQuot.mkAlgHom K (IsHallRelation (diagonalTerm s)) (gen (σ z))))).trans (neg_neg _))

/-! ### The quantum torus -/

/-- The indeterminate of `ℚ(X)`. -/
def indeterminate : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- No power of the indeterminate is one. -/
theorem qDiff_indeterminate (n : ℕ) (hn : 0 < n) : qDiff indeterminate n ≠ 0 := by
  intro h
  rw [qDiff, sub_eq_zero, Units.val_inj, zpow_neg, zpow_natCast, eq_inv_iff_mul_eq_one,
    ← pow_add] at h
  have h1 := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
  change (RatFunc.X : RatFunc ℚ) ^ (n + n) = 1 at h1
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h1
  have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h1)
  simp at h2
  omega

/-- No generator of the specialised algebra is zero, and the algebra is not commutative. -/
theorem diagonal_nontrivial :
    (∀ x, DiagonalAlgebra.u indeterminate x ≠ 0) ∧
      DiagonalAlgebra.u indeterminate (vec 0 1) * DiagonalAlgebra.u indeterminate (vec 1 0) ≠
        DiagonalAlgebra.u indeterminate (vec 1 0) * DiagonalAlgebra.u indeterminate (vec 0 1) := by
  obtain ⟨φ, hφ⟩ := exists_torusRepresentation indeterminate qDiff_indeterminate
  have hne : ∀ x, DiagonalAlgebra.u indeterminate x ≠ 0 := fun x h => by
    have h1 := congrArg φ h
    rw [hφ, map_zero, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [torusScalar, inv_eq_zero, qDiff_neg, neg_eq_zero] at h1
      exact qDiff_indeterminate _ (deg_pos x.2) h1
    · exact torusShift_ne_zero _ _ h1
  refine ⟨hne, fun h => hne (vec 1 1) ?_⟩
  rw [← diagonal_commutator_basic, h, sub_self]

/-- The quantum torus in coordinates: `u_x` acts on functions on the lattice as
`(s^(-d) - s^d)⁻¹` times the translation by `x` twisted by `s^(det x p)`. -/
theorem diagonal_torus (s : Kˣ) (hs : ∀ n : ℕ, 0 < n → (s : K) ^ n ≠ 1) :
    ∃ φ : DiagonalAlgebra s →ₐ[K] Module.End K (ℤ × ℤ → K),
      ∀ (x : Index) (f : ℤ × ℤ → K) (p : ℤ × ℤ), φ (DiagonalAlgebra.u s x) f p =
        ((s : K)⁻¹ ^ deg (x : ℤ × ℤ) - (s : K) ^ deg (x : ℤ × ℤ))⁻¹ *
          ((s : K) ^ det x p * f (p - x)) := by
  obtain ⟨φ, hφ⟩ := exists_torusRepresentation s fun n hn h => hs (n + n) (by omega) (by
    rw [pow_add, mul_eq_one_iff_eq_inv₀ (pow_ne_zero n s.ne_zero)]
    simpa [qDiff, sub_eq_zero] using h)
  refine ⟨φ, fun x f p => (congrFun (LinearMap.congr_fun (hφ x) f) p).trans ?_⟩
  simp [torusScalar, torusShift, qDiff]

/-- In the quantum torus the normalised generators `w_x = (s^(-d) - s^d) u_x` are the shifts,
with `[w_x, w_y] = (s^D - s^(-D)) w_(x+y)` for every pair. -/
theorem diagonal_normalised (s : Kˣ) (hs : ∀ n : ℕ, 0 < n → qDiff s n ≠ 0) :
    ∃ φ : DiagonalAlgebra s →ₐ[K] Module.End K (ℤ × ℤ → K),
      (∀ x : Index, φ ((((s ^ (-(deg x.1 : ℤ)) : Kˣ) : K) - ((s ^ (deg x.1 : ℤ) : Kˣ) : K)) •
        DiagonalAlgebra.u s x) = torusShift s x) ∧
      ∀ x y : ℤ × ℤ, torusShift s x * torusShift s y - torusShift s y * torusShift s x =
        qDiff s (det x y) • torusShift s (x + y) := by
  obtain ⟨φ, hφ⟩ := exists_torusRepresentation s hs
  refine ⟨φ, fun x => ?_, fun x y => ?_⟩
  · rw [map_smul, hφ, smul_smul, torusScalar]
    have h : (((s ^ (-(deg x.1 : ℤ)) : Kˣ) : K) - ((s ^ (deg x.1 : ℤ) : Kˣ) : K)) =
        qDiff s (-(deg x.1 : ℤ)) := by simp [qDiff]
    rw [h, mul_inv_cancel₀ (by rw [qDiff_neg]; exact neg_ne_zero.2 (hs _ (deg_pos x.2))),
      one_smul]
  · rw [← neg_sub, torusShift_commutator]
    refine (neg_smul _ _).symm.trans ?_
    simp [qDiff]

/-- The commutator law in the algebra itself, for every pair of vectors: the normalised generators
`w_x = (s^(-d) - s^d) u_x`, `d` the degree of `x`, with `w_0 = 0`, satisfy
`[w_x, w_y] = (s^D - s^(-D)) w_(x+y)`, `D = det x y`. -/
theorem diagonal_bracket (s : Kˣ) (hs : ∀ n : ℕ, 0 < n → (s : K) ^ n ≠ 1)
    (w : ℤ × ℤ → DiagonalAlgebra s) (h0 : w 0 = 0)
    (hw : ∀ x : Index, w x =
      ((s : K)⁻¹ ^ deg (x : ℤ × ℤ) - (s : K) ^ deg (x : ℤ × ℤ)) • DiagonalAlgebra.u s x)
    (x y : ℤ × ℤ) :
    w x * w y - w y * w x = ((s : K) ^ det x y - (s : K)⁻¹ ^ det x y) • w (x + y) := by
  obtain rfl : w = DiagonalAlgebra.wVec s := by
    funext x
    by_cases h : x = 0
    · simp [DiagonalAlgebra.wVec, h, h0]
    · simp [DiagonalAlgebra.wVec, h, hw ⟨x, h⟩, qDiff]
  have hs' (n : ℤ) (hn : n ≠ 0) : s ^ n ≠ 1 := fun h => hs n.natAbs (Int.natAbs_pos.2 hn) (by
    simpa using congrArg Units.val (pow_natAbs_eq_one.2 h))
  have := DiagonalAlgebra.w_mul_w_sub s hs' x y
  simpa [DiagonalAlgebra.HasBracket, SatisfiesBracket, qDiff] using this

/-- Explicit values of the constants. -/
theorem alpha_values :
    alpha (2 : ℚ) 3 1 = 1 / 3 ∧ alpha (2 : ℚ) 3 2 = 5 / 3 := by
  constructor <;> norm_num [alpha]

/-- Values of the cancelled quotient on the diagonal and where only `q = 1`. -/
theorem alphaRatio_values :
    alphaRatio (2 : ℚ) 2 2 = 9 / 2 ∧ alphaRatio (1 : ℚ) 2 2 = 9 / 2 := by
  norm_num [alphaRatio, Finset.sum_range_succ]

/-- The relation of the standard triangle, with its sign in both orders, for any terms. -/
theorem relation_standard (T : Index → FreeAlgebra K Index) :
    IsHallRelation T (gen (vec 0 1) * gen (vec 1 0) - gen (vec 1 0) * gen (vec 0 1)) (T (vec 1 1)) ∧
      IsHallRelation T (gen (vec 1 0) * gen (vec 0 1) - gen (vec 0 1) * gen (vec 1 0))
        (-T (vec 1 1)) := by
  constructor
  · have h := IsHallRelation.triangle (T := T) (vec 1 0) (vec 0 1) (vec 1 1) (by decide)
      isEmptyTriangle_standard rfl
    rwa [show Int.sign (det (1, 0) (0, 1)) = 1 by decide, Int.cast_one, one_smul] at h
  · have h := IsHallRelation.triangle (T := T) (vec 0 1) (vec 1 0) (vec 1 1) (by decide)
      isEmptyTriangle_reversed rfl
    rwa [show Int.sign (det (0, 1) (1, 0)) = -1 by decide, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul] at h

/-- The same over the rationals: `[u_(0,1), u_(1,0)]` is the term of `(1, 1)`. -/
theorem relation_standard_rat : ∀ T : Index → FreeAlgebra ℚ Index,
    IsHallRelation T (gen ⟨(0, 1), by decide⟩ * gen ⟨(1, 0), by decide⟩ -
        gen ⟨(1, 0), by decide⟩ * gen ⟨(0, 1), by decide⟩) (T ⟨(1, 1), by decide⟩) ∧
      IsHallRelation T (gen ⟨(1, 0), by decide⟩ * gen ⟨(0, 1), by decide⟩ -
        gen ⟨(0, 1), by decide⟩ * gen ⟨(1, 0), by decide⟩) (-T ⟨(1, 1), by decide⟩) :=
  relation_standard

/-- At `s = 1` the coefficient of `u_(2,2)` is `2²`. -/
theorem diagonalTerm_one_two :
    diagonalTerm (1 : ℚˣ) ⟨(2, 2), by decide⟩ = (4 : ℚ) • gen ⟨(2, 2), by decide⟩ := by
  rw [diagonalTerm, show deg (2, 2) = 2 by decide]
  congr 1
  simp [QuantumGroup.qInt, show Int.sign 2 = 1 from rfl]
  norm_num

/-- Crossing generators are not related by commutation. -/
theorem not_relation_commute :
    ¬ IsHallRelation (diagonalTerm indeterminate) (gen (vec 0 1) * gen (vec 1 0))
      (gen (vec 1 0) * gen (vec 0 1)) := by
  intro h
  have h1 := RingQuot.mkAlgHom_rel (RatFunc ℚ) h
  rw [map_mul, map_mul] at h1
  exact diagonal_nontrivial.2 h1

end EllipticHall.Tests

end
