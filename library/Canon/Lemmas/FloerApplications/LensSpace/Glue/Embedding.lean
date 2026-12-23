/-
The embedding of a lattice with surgery shifts as an orthogonal complement in a cubic lattice.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Shifts
import Canon.Lemmas.QuadraticForm.Elkies.Basis
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fintype.Sum

/-!
# The glued lattice is cubic

With `m = ν G⁻¹ ν + 1 / p`, the matrix `fromBlocks G ν ν m` is unimodular, and the vector `σ` with
image `(0, 1)` has norm `p` and orthogonal complement the lattice of `G`.  The surgery shifts say
that every characteristic vector has norm at least the rank, so by Elkies' theorem the lattice is
`ℤ^(n+1)`: this is the algebraic form of Greene's use of Donaldson's theorem.

## Main results

* `FarFloer.LensSpace.HasShifts.exists_embedding`.
-/

open Matrix Finset Greene

namespace FarFloer.LensSpace

variable {n : ℕ}

/-- The matrix of the lattice glued from `G` along the covector `ν` with corner `m`. -/
def glueMatrix (G : Matrix (Fin n) (Fin n) ℤ) (ν : Fin n → ℤ) (m : ℤ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℤ :=
  fromBlocks G (Matrix.of fun i _ => ν i) (Matrix.of fun _ j => ν j) (Matrix.of fun _ _ => m)

variable {G : Matrix (Fin n) (Fin n) ℤ} {p : ℕ} {ν : Fin n → ℤ} {m : ℤ}

/-- The two parts of the image of a vector. -/
theorem glueMatrix_mulVec (x : Fin n ⊕ Unit → ℤ) :
    glueMatrix G ν m *ᵥ x = Sum.elim (G *ᵥ (x ∘ Sum.inl) + x (Sum.inr ()) • ν)
      fun _ => ν ⬝ᵥ (x ∘ Sum.inl) + m * x (Sum.inr ()) := by
  funext i
  rcases i with i | i <;>
    simp [glueMatrix, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

/-- The glued matrix is symmetric. -/
theorem isSymm_glueMatrix (hG : G.IsSymm) : (glueMatrix G ν m).IsSymm := by
  refine IsSymm.fromBlocks hG ?_ ?_ <;> ext i j <;> simp

/-- A vector pairs with another through their images. -/
theorem glueMatrix_dotProduct (hG : G.IsSymm) (x y : Fin n ⊕ Unit → ℤ) :
    x ⬝ᵥ glueMatrix G ν m *ᵥ y = y ⬝ᵥ glueMatrix G ν m *ᵥ x := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, (isSymm_glueMatrix hG).eq]

variable (hG : G.IsSymm) (hdet : G.det = (p : ℤ)) (hp : 0 < p)
  (hm : invPairing G ν ν + 1 / (p : ℚ) = m)

include hdet hp hm in
/-- The glued matrix has determinant one. -/
theorem det_glueMatrix : (glueMatrix G ν m).det = 1 := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hu : IsUnit (G.map (Int.cast : ℤ → ℚ)).det := by
    rw [← Int.cast_det, hdet, isUnit_iff_ne_zero]
    simpa using hp'
  let := invertibleOfIsUnitDet _ hu
  have h : ((glueMatrix G ν m).det : ℚ) = 1 := by
    rw [Int.cast_det, glueMatrix, fromBlocks_map, det_fromBlocks₁₁, ← Int.cast_det, hdet,
      det_unique, invOf_eq_nonsing_inv]
    have e : ((Matrix.of fun (_ : Unit) j => ν j).map (Int.cast : ℤ → ℚ) *
        (G.map (Int.cast : ℤ → ℚ))⁻¹ *
        (Matrix.of fun i (_ : Unit) => ν i).map (Int.cast : ℤ → ℚ)) default default =
        invPairing G ν ν := by
      rw [Matrix.mul_assoc]
      simp [invPairing, Matrix.mul_apply, mulVec, dotProduct]
    rw [Matrix.sub_apply, e, show invPairing G ν ν = m - 1 / (p : ℚ) by linarith]
    simp only [Matrix.map_apply, Matrix.of_apply, sub_sub_cancel, Int.cast_natCast]
    field_simp
  exact_mod_cast h

include hG hdet hp hm in
/-- The norm and the pairing with `ν` of a vector, from its image. -/
theorem glue_square {x : Fin n ⊕ Unit → ℤ} {ξ : Fin n → ℤ} {s : ℤ}
    (hx : glueMatrix G ν m *ᵥ x = Sum.elim ξ fun _ => s) :
    ((x ⬝ᵥ glueMatrix G ν m *ᵥ x : ℤ) : ℚ) =
        invPairing G ξ ξ + (x (Sum.inr ()) : ℚ) ^ 2 / p ∧
      invPairing G ξ ν = s - (x (Sum.inr ()) : ℚ) / p := by
  have hd : G.det ≠ 0 := by rw [hdet]; exact_mod_cast hp.ne'
  set z := x ∘ Sum.inl with hz
  set t := x (Sum.inr ()) with ht
  rw [glueMatrix_mulVec] at hx
  have hξ : G *ᵥ z + t • ν = ξ := funext fun i => congrFun hx (Sum.inl i)
  have hs : ν ⬝ᵥ z + m * t = s := congrFun hx (Sum.inr ())
  constructor
  · rw [glueMatrix_mulVec, ← hξ, invPairing_add_smul_self hG, invPairing_mulVec_right hd,
      invPairing_comm hG (G *ᵥ z), invPairing_mulVec_right hd, dotProduct_comm (G *ᵥ z),
      show invPairing G ν ν = m - 1 / (p : ℚ) by linarith]
    have e : ∀ f g, x ⬝ᵥ Sum.elim f g = z ⬝ᵥ f + t * g () := fun f g => by
      simp [dotProduct, Fintype.sum_sum_type, z, t]
    rw [e, dotProduct_add, dotProduct_smul, dotProduct_comm z ν]
    simp only [Int.cast_add, Int.cast_mul, smul_eq_mul]
    ring
  · rw [← hξ, ← hs, invPairing_comm hG, invPairing_add_right, invPairing_smul_right,
      invPairing_mulVec_right hd, show invPairing G ν ν = m - 1 / (p : ℚ) by linarith]
    push_cast
    ring

include hG hdet hp hm in
/-- The vector with image `(0, 1)`. -/
theorem exists_glue_normal :
    ∃ σ : Fin n ⊕ Unit → ℤ, glueMatrix G ν m *ᵥ σ = Sum.elim (0 : Fin n → ℤ) (fun _ => (1 : ℤ)) ∧
      σ (Sum.inr ()) = p ∧ (p : ℤ) • ν = G *ᵥ -(σ ∘ Sum.inl) := by
  have hu : IsUnit (glueMatrix G ν m).det := by rw [det_glueMatrix hdet hp hm]; exact isUnit_one
  refine ⟨(glueMatrix G ν m)⁻¹ *ᵥ Sum.elim (0 : Fin n → ℤ) fun _ => (1 : ℤ), ?_⟩
  have hx : glueMatrix G ν m *ᵥ ((glueMatrix G ν m)⁻¹ *ᵥ Sum.elim (0 : Fin n → ℤ) fun _ => (1 : ℤ)) =
      Sum.elim (0 : Fin n → ℤ) fun _ => (1 : ℤ) := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h2 := (glue_square hG hdet hp hm hx).2
  have h0 : invPairing G 0 ν = 0 := by simp [invPairing]
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [h0] at h2
  have ht : ((glueMatrix G ν m)⁻¹ *ᵥ Sum.elim (0 : Fin n → ℤ) fun _ => (1 : ℤ)) (Sum.inr ()) = (p : ℤ) := by
    qify
    field_simp at h2
    push_cast at h2
    linarith
  refine ⟨hx, ht, funext fun i => ?_⟩
  have e := congrFun ((glueMatrix_mulVec _).symm.trans hx) (Sum.inl i)
  simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, ht, Pi.zero_apply] at e
  simp only [Pi.smul_apply, mulVec_neg, Pi.neg_apply]
  linarith

include hG hdet hp hm in
/-- The glued lattice is positive definite. -/
theorem glue_pos (hpos : ∀ z, z ≠ 0 → 0 < z ⬝ᵥ G *ᵥ z) {x : Fin n ⊕ Unit → ℤ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ glueMatrix G ν m *ᵥ x := by
  obtain ⟨σ, hσ, hσp, -⟩ := exists_glue_normal hG hdet hp hm
  have hσσ : σ ⬝ᵥ glueMatrix G ν m *ᵥ σ = p := by
    rw [hσ]; simp [dotProduct, Fintype.sum_sum_type, hσp]
  have hxσ : x ⬝ᵥ glueMatrix G ν m *ᵥ σ = x (Sum.inr ()) := by
    rw [hσ]; simp [dotProduct, Fintype.sum_sum_type]
  set t := x (Sum.inr ()) with ht
  let y : Fin n ⊕ Unit → ℤ := (p : ℤ) • x - t • σ
  have hyt : y (Sum.inr ()) = 0 := by simp [y, hσp, t, mul_comm]
  have hyy : y ⬝ᵥ glueMatrix G ν m *ᵥ y = (y ∘ Sum.inl) ⬝ᵥ G *ᵥ (y ∘ Sum.inl) := by
    rw [glueMatrix_mulVec, hyt]
    simp [dotProduct, Fintype.sum_sum_type, hyt]
  have hexp : y ⬝ᵥ glueMatrix G ν m *ᵥ y =
      (p : ℤ) ^ 2 * (x ⬝ᵥ glueMatrix G ν m *ᵥ x) - (p : ℤ) * t ^ 2 := by
    simp only [y, sub_dotProduct, mulVec_sub, dotProduct_sub, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, glueMatrix_dotProduct hG σ x, hσσ, hxσ]
    ring
  have hp' : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  by_cases hz : y ∘ Sum.inl = 0
  · rcases eq_or_ne t 0 with h0 | h0
    · refine absurd (funext fun i => ?_) hx
      rcases i with i | i
      · have := congrFun hz i
        simpa [y, h0, hp.ne'] using this
      · exact h0
    · rw [hz, zero_dotProduct] at hyy
      have : 0 < (p : ℤ) * t ^ 2 := by positivity
      nlinarith
  · have := hpos _ hz
    have : 0 ≤ (p : ℤ) * t ^ 2 := by positivity
    nlinarith

variable {ξ₀ : Fin n → ℤ} {V : ℕ → ℕ}

/-- **The glued lattice is cubic.**  A lattice with surgery shifts along a line of classes is the
orthogonal complement of a vector `σ` of norm `p` in `ℤ^(n+1)`, so that `ν` is the pairing with
any unit vector, up to the coefficient of `σ`, and the greatest shifts of the classes `p + 2 i`
are those of the surgery. -/
theorem HasShifts.exists_embedding (h : HasShifts G p ν ξ₀ V) (hG : G.IsSymm)
    (hdet : G.det = (p : ℤ)) (hp : 2 ≤ p) (hpos : ∀ z, z ≠ 0 → 0 < z ⬝ᵥ G *ᵥ z) :
    ∃ (σ : Fin (n + 1) → ℤ) (w : Fin n → perp σ), σ ⬝ᵥ σ = (p : ℤ) ∧
      (∀ a b, perpForm σ (w a) (w b) = G a b) ∧
      (∀ j, ∃ z : Fin n → ℤ, ∀ a, (w a : Fin (n + 1) → ℤ) j = (G *ᵥ z) a + σ j * ν a) ∧
      ∀ i : ℕ, i ≤ p → IsGreatest {r : ℚ | ∃ c : Fin (n + 1) → ℤ, (∀ j, Odd (c j)) ∧
          c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ r = ((n : ℚ) - restrictedSquare w c) / 4}
        (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V (min i (p - i))) := by
  have hd : G.det ≠ 0 := by rw [hdet]; exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨m, s, hm, hs, hsm⟩ := h.exists_glueInt hG hd hp
  have hp0 : 0 < p := by omega
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
  obtain ⟨σ, hσ, hσp, hpν⟩ := exists_glue_normal hG hdet hp0 hm
  have hu : IsUnit (glueMatrix G ν m).det := by rw [det_glueMatrix hdet hp0 hm]; exact isUnit_one
  set U := glueMatrix G ν m with hU
  have hsolve : ∀ y, U *ᵥ (U⁻¹ *ᵥ y) = y := fun y => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hinv : ∀ x, U⁻¹ *ᵥ (U *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  let B : LinearMap.BilinForm ℤ (Fin n ⊕ Unit → ℤ) := U.toBilin'
  have hB : ∀ x y, B x y = x ⬝ᵥ U *ᵥ y := toBilin'_apply' U
  have hBσ : ∀ x, B x σ = x (Sum.inr ()) := fun x => by
    rw [hB, hσ]; simp [dotProduct, Fintype.sum_sum_type]
  have hBsingle : ∀ x j, B x (Pi.single j 1) = (U *ᵥ x) j := fun x j => by
    rw [hB, hU, glueMatrix_dotProduct hG, single_dotProduct, one_mul]
  let w₀ := U⁻¹ *ᵥ Sum.elim ξ₀ fun _ => s
  have hw₀ : U *ᵥ w₀ = Sum.elim ξ₀ fun _ => s := hsolve _
  have ht₀ : w₀ (Sum.inr ()) = -(p : ℤ) := by
    have := (glue_square hG hdet hp0 hm hw₀).2
    rw [hs] at this
    qify
    field_simp at this
    linarith
  have heven₀ : ∀ j, Even ((U *ᵥ w₀) j + U j j) := by
    rw [hw₀]
    rintro (j | j)
    · exact h.even_add_diag j
    · exact hsm
  have hchar : ∀ x, (∀ y, Even (B x y + B y y)) ↔ ∀ j, Even ((U *ᵥ x) j + U j j) := fun x => by
    constructor
    · intro hx j
      have := hx (Pi.single j 1)
      rw [hBsingle, hBsingle, mulVec_single_one] at this
      exact this
    · intro hx y
      rw [hB, hB, glueMatrix_dotProduct hG x]
      rw [dotProduct_comm y (U *ᵥ x)]
      obtain ⟨φ⟩ : Nonempty (Fin n ⊕ Unit ≃ Fin (n + 1)) := ⟨Fintype.equivOfCardEq (by simp)⟩
      have key := even_dotProduct_add_dotProduct_mulVec (G := U.submatrix φ.symm φ.symm)
        (isSymm_glueMatrix hG |>.submatrix φ.symm) (ξ := (U *ᵥ x) ∘ φ.symm)
        (fun j => by simpa using hx (φ.symm j)) (y ∘ φ.symm)
      rwa [submatrix_mulVec_equiv, show (y ∘ φ.symm) ∘ φ.symm.symm = y by ext; simp,
        comp_equiv_dotProduct_comp_equiv, comp_equiv_dotProduct_comp_equiv] at key
  -- a characteristic vector is a vector of one of the classes
  have hclass : ∀ x, (∀ y, Even (B x y + B y y)) → ∃ (i : ℕ) (k : ℤ) (z : Fin n → ℤ), i < p ∧
      x (Sum.inr ()) = 2 * (i : ℤ) - p + 2 * p * k ∧
      (fun a => (U *ᵥ x) (Sum.inl a)) = ξ₀ + (2 * (i : ℤ)) • ν + (2 : ℤ) • (G *ᵥ z) := by
    intro x hx
    have hy : ∀ j, ∃ y : ℤ, (U *ᵥ x) j - (U *ᵥ w₀) j = y + y := fun j => by
      have := ((hchar x).1 hx j).sub (heven₀ j)
      rwa [add_sub_add_right_eq_sub] at this
    choose y hy using hy
    have hx' : x = w₀ + (2 : ℤ) • (U⁻¹ *ᵥ y) := by
      rw [← hinv x, ← hinv w₀, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext j
      have := hy j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    set u := U⁻¹ *ᵥ y with hu'
    set t := u (Sum.inr ()) with ht
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp0
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = t % p :=
      ⟨(t % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')⟩
    have hti : t = i + p * (t / p) := by rw [hi, Int.emod_add_mul_ediv]
    refine ⟨i, t / p, (u ∘ Sum.inl) + (t / p) • -(σ ∘ Sum.inl), ?_, ?_, ?_⟩
    · have := Int.emod_lt_of_pos t hp'
      omega
    · rw [hx']
      simp only [Pi.add_apply, Pi.smul_apply, ht₀, ← ht, smul_eq_mul]
      linear_combination 2 * hti
    · funext a
      rw [hx', mulVec_add, mulVec_smul, hw₀, glueMatrix_mulVec, mulVec_add, mulVec_smul, ← hpν,
        ← ht]
      simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
      linear_combination 2 * ν a * hti
  have hrank : Module.finrank ℤ (Fin n ⊕ Unit → ℤ) = n + 1 := by simp
  -- every characteristic vector has norm at least the rank
  have hnorm : ∀ x, (∀ y, Even (B x y + B y y)) →
      (Module.finrank ℤ (Fin n ⊕ Unit → ℤ) : ℤ) ≤ B x x := by
    intro x hx
    obtain ⟨i, k, z, hip, ht, hξ⟩ := hclass x hx
    have hle := (h.isGreatest i hip.le).2 ⟨z, rfl⟩
    have hUx : U *ᵥ x = Sum.elim (fun a => (U *ᵥ x) (Sum.inl a))
        fun _ => (U *ᵥ x) (Sum.inr ()) := by
      funext j; rcases j with j | j <;> rfl
    have hsq := (glue_square hG hdet hp0 hm hUx).1
    rw [hξ, ht] at hsq
    have hge : (2 * (i : ℚ) - p) ^ 2 / p ≤ ((2 * (i : ℤ) - p + 2 * p * k : ℤ) : ℚ) ^ 2 / p := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
      have : (2 * (i : ℤ) - p) ^ 2 ≤ (2 * (i : ℤ) - p + 2 * p * k) ^ 2 := by
        have h1 : 0 ≤ k * ((2 * (i : ℤ) - p) + p * k) := by
          rcases le_or_gt k 0 with hk | hk
          · rcases hk.eq_or_lt with rfl | hk
            · simp
            · exact mul_nonneg_of_nonpos_of_nonpos hk.le (by nlinarith)
          · exact mul_nonneg hk.le (by nlinarith)
        nlinarith
      qify at this
      push_cast
      exact this
    have hV : (0 : ℚ) ≤ V (min i (p - i)) := Nat.cast_nonneg _
    rw [hrank, hB]
    qify
    rw [hsq]
    push_cast at hle hge ⊢
    linarith
  have hbij : Function.Bijective B := by
    constructor
    · intro x x' e
      have e' : U *ᵥ x = U *ᵥ x' := funext fun j => by
        have := LinearMap.congr_fun e (Pi.single j 1)
        rwa [hBsingle, hBsingle] at this
      rw [← hinv x, e', hinv x']
    · intro φ
      refine ⟨U⁻¹ *ᵥ fun j => φ (Pi.single j 1), ?_⟩
      ext j
      simp only [LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply]
      rw [hB, glueMatrix_dotProduct hG, hsolve]
      simp [single_dotProduct]
  obtain ⟨N, b₀, hb₀⟩ := QuadraticForm.Elkies.exists_orthonormal_basis (B := B)
    (fun x y => by rw [hB, hB, glueMatrix_dotProduct hG])
    (fun x hx => by rw [hB]; exact glue_pos hG hdet hp0 hm hpos hx) hbij hnorm
  obtain rfl : N = n + 1 := by
    rw [← hrank, Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  let φ := b₀.equivFun
  have hφ : ∀ x j, φ x j = B x (b₀ j) := fun x j => by
    conv_rhs => rw [← b₀.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb₀, smul_eq_mul]
    simp [φ]
  have hdot : ∀ x y, φ x ⬝ᵥ φ y = B x y := fun x y => by
    conv_rhs => rw [← b₀.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, ← hφ, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  let e : Fin n → (Fin n ⊕ Unit → ℤ) := fun a => Pi.single (Sum.inl a) 1
  let w : Fin n → perp (φ σ) := fun a => ⟨φ (e a), by rw [mem_perp, hdot, hBσ]; simp [e]⟩
  have hBe : ∀ x a, B x (e a) = (U *ᵥ x) (Sum.inl a) := fun x a => by
    rw [hB, glueMatrix_dotProduct hG]; simp [e, U, single_dotProduct]
  have hgram : ∀ a c, perpForm (φ σ) (w a) (w c) = G a c := fun a c => by
    rw [perpForm_apply, hdot, hB]
    simp [e, U, glueMatrix, single_dotProduct]
  have hres : ∀ x, restrictedSquare w (φ x) = invPairing G (fun a => (U *ᵥ x) (Sum.inl a))
      (fun a => (U *ᵥ x) (Sum.inl a)) := fun x => by
    rw [restrictedSquare, invPairing,
      show (Matrix.of fun a c => perpForm (φ σ) (w a) (w c)) = G from
        Matrix.ext fun a c => hgram a c]
    simp only [w, hdot, hBe]
  refine ⟨φ σ, w, by rw [hdot, hBσ, hσp], hgram, fun j => ⟨b₀ j ∘ Sum.inl, fun a => ?_⟩,
    fun i hi => ⟨?_, ?_⟩⟩
  · have h1 : φ σ j = b₀ j (Sum.inr ()) := by rw [hφ, hB, glueMatrix_dotProduct hG, ← hB, hBσ]
    change φ (e a) j = _
    rw [hφ, hB, glueMatrix_dotProduct hG, ← hB, hBe, glueMatrix_mulVec, h1]
    simp
  · obtain ⟨z, hz⟩ := (h.isGreatest i hi).1
    let v : Fin n ⊕ Unit → ℤ := Sum.elim z fun _ => (i : ℤ)
    let x := w₀ + (2 : ℤ) • v
    have hxc : ∀ y, Even (B x y + B y y) := (hchar x).2 fun j => by
      simp only [x, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_right_comm]
      exact (heven₀ j).add (even_two_mul _)
    refine ⟨φ x, fun j => ?_, ?_, ?_⟩
    · have := hxc (b₀ j)
      rw [← hφ, hb₀, if_pos rfl, Int.even_add_one] at this
      exact Int.not_even_iff_odd.1 this
    · rw [hdot, hBσ]
      simp only [x, v, Pi.add_apply, Pi.smul_apply, ht₀, Sum.elim_inr, smul_eq_mul]
      exact Int.modEq_iff_dvd.2 ⟨1, by ring⟩
    · rw [hres, hz]
      have e1 : (fun a => (U *ᵥ x) (Sum.inl a)) =
          ξ₀ + (2 * (i : ℤ)) • ν + (2 : ℤ) • (G *ᵥ z) := by
        funext a
        have hv : U *ᵥ v = Sum.elim (G *ᵥ z + (i : ℤ) • ν) fun _ => ν ⬝ᵥ z + m * i :=
          glueMatrix_mulVec v
        simp only [x, mulVec_add, mulVec_smul, hw₀, hv, Pi.add_apply, Pi.smul_apply,
          Sum.elim_inl, smul_eq_mul]
        ring
      rw [e1]
  · rintro r ⟨c, hc, hmod, rfl⟩
    let x := φ.symm c
    have hxc : ∀ y, Even (B x y + B y y) := fun y => by
      rw [← hdot, ← hdot, LinearEquiv.apply_symm_apply]
      simp only [dotProduct, ← sum_add_distrib]
      refine sum_induction _ Even (fun _ _ => Even.add) Even.zero fun j _ => ?_
      rw [← add_mul]
      rcases Int.even_or_odd (φ y j) with hy | hy
      · exact hy.mul_left _
      · exact ((hc j).add_odd hy).mul_right _
    obtain ⟨i', k, z, -, ht, hξ⟩ := hclass x hxc
    have hi' : ∃ l : ℤ, (i' : ℤ) = i + p * l := by
      obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.1 hmod
      refine ⟨1 - k - l, ?_⟩
      rw [← LinearEquiv.apply_symm_apply φ c, hdot, hBσ, show φ.symm c (Sum.inr ()) = _ from ht] at hl
      linarith
    obtain ⟨l, hl⟩ := hi'
    refine (h.isGreatest i hi).2 ⟨z + l • -(σ ∘ Sum.inl), ?_⟩
    rw [← LinearEquiv.apply_symm_apply φ c, hres, hξ]
    have e1 : ξ₀ + (2 * (i : ℤ)) • ν + (2 : ℤ) • (G *ᵥ (z + l • -(σ ∘ Sum.inl))) =
        ξ₀ + (2 * (i' : ℤ)) • ν + (2 : ℤ) • (G *ᵥ z) := by
      rw [mulVec_add, mulVec_smul, ← hpν]
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -2 * ν a * hl
    rw [e1]

end FarFloer.LensSpace
