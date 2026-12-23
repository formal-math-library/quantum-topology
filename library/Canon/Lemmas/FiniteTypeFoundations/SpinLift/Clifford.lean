/-
The Clifford algebra of the Hermitian triples as matrices of size four, with `SL(2, ℂ)` as spins.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.HalfSpace
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic

/-!
# Spins of the Lorentzian space

A triple gives a matrix of size four that squares to minus its determinant. A matrix of
`SL(2, ℂ)`, put on the diagonal with its conjugate, conjugates these matrices by its congruence.
Products of an even number of unit spacelike vectors are on the diagonal, and only the two
signs among these commute with all vectors. So an element that carries one frame to another is
determined up to sign.

## Main results

* `FiniteTypeFoundations.SpinLift.vec_mul_add_vec_mul`: the Clifford relation.
* `FiniteTypeFoundations.SpinLift.diag_mul_vec`: the diagonal acts by congruence.
* `FiniteTypeFoundations.SpinLift.Transports.eq_or_eq_neg`: uniqueness up to sign.
-/

noncomputable section

open Complex ComplexConjugate Matrix
open Hyperbolic Hyperbolic.SiteCells
open scoped MatrixGroups

namespace FiniteTypeFoundations.SpinLift

/-- The matrices of size four that hold the Clifford algebra. -/
abbrev Cl : Type := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-- The upper block of a vector. -/
def vecBlock : Space →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![-(I * x.2.2), I * x.1; -(I * x.2.1), I * conj x.2.2]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The matrix of a vector. -/
def vec : Space →ₗ[ℝ] Cl where
  toFun x := fromBlocks 0 (vecBlock x) ((vecBlock x).map conj) 0
  map_add' x y := by ext (i | i) (j | j) <;> simp
  map_smul' c x := by ext (i | i) (j | j) <;> simp

/-- The matrix of a vector determines it. -/
theorem vec_injective : Function.Injective vec := fun x y h => by
  have h1 := congrArg (fun A : Cl => A (Sum.inl 0) (Sum.inr 1)) h
  have h2 := congrArg (fun A : Cl => A (Sum.inl 1) (Sum.inr 0)) h
  have h3 := congrArg (fun A : Cl => A (Sum.inl 0) (Sum.inr 0)) h
  simp [vec, vecBlock] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The upper blocks multiply with their conjugates to minus the determinant. -/
theorem vecBlock_mul_map_conj (x : Space) :
    vecBlock x * (vecBlock x).map conj = ((-quad x : ℝ) : ℂ) • 1 ∧
      (vecBlock x).map conj * vecBlock x = ((-quad x : ℝ) : ℂ) • 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vecBlock, quad, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [Complex.ext_iff, normSq_apply] <;> (try constructor) <;> ring

/-- A vector squares to minus its determinant. -/
theorem vec_mul_self (x : Space) : vec x * vec x = (-quad x) • (1 : Cl) := by
  show fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = _
  rw [fromBlocks_multiply, (vecBlock_mul_map_conj x).1, (vecBlock_mul_map_conj x).2,
    ← fromBlocks_one, fromBlocks_smul]
  simp

/-- **The Clifford relation.** -/
theorem vec_mul_add_vec_mul (x y : Space) :
    vec x * vec y + vec y * vec x = (-polar x y) • (1 : Cl) := by
  have h := vec_mul_self (x + y)
  rw [map_add, add_mul, mul_add, mul_add, vec_mul_self, vec_mul_self, quad_add] at h
  rw [show (-(quad x + quad y + polar x y)) = -quad x + -quad y + -polar x y by ring, add_smul,
    add_smul] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- The reflection in a spacelike unit vector. -/
def reflect (n x : Space) : Space := x + polar x n • n

/-- Conjugation by a vector is minus the reflection. -/
theorem vec_mul_vec_eq_neg {n : Space} (hn : quad n = -1) (x : Space) :
    vec n * vec x = -(vec (reflect n x) * vec n) := by
  rw [reflect, map_add, map_smul, add_mul, smul_mul_assoc, vec_mul_self, hn, neg_neg, one_smul,
    eq_neg_iff_add_eq_zero, ← add_assoc, vec_mul_add_vec_mul, polar_comm n x, ← add_smul,
    neg_add_cancel, zero_smul]

/-- The diagonal matrix of a spin. -/
def diag : SL(2, ℂ) →* Cl where
  toFun M := fromBlocks (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    ((M : Matrix (Fin 2) (Fin 2) ℂ).map conj)
  map_one' := by simp
  map_mul' M N := by simp [fromBlocks_multiply, Matrix.map_mul]

/-- A spin is determined by its diagonal matrix. -/
theorem diag_injective : Function.Injective diag := fun M N h => by
  have := (fromBlocks_inj.1 h).1
  exact Subtype.ext this

/-- The diagonal of the opposite spin. -/
theorem diag_neg (M : SL(2, ℂ)) : diag (-M) = -diag M := by
  show fromBlocks _ _ _ _ = -fromBlocks _ _ _ _
  rw [fromBlocks_neg, SpecialLinearGroup.coe_neg]
  simp [Matrix.map_neg]

/-- **The diagonal acts by congruence.** -/
theorem diag_mul_vec (M : SL(2, ℂ)) (x : Space) :
    diag M * vec x = vec (congruence M x) * diag M := by
  have hd := HalfSpaceAux.det_entries M
  have hd' := congrArg conj hd
  simp only [map_sub, map_mul, map_one] at hd'
  have key : (M : Matrix (Fin 2) (Fin 2) ℂ) * vecBlock x =
      vecBlock (congruence M x) * (M : Matrix (Fin 2) (Fin 2) ℂ).map conj := by
    have hN : ∀ y, vecBlock y = I • (toMatrix y * !![0, 1; -1, 0]) := fun y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [vecBlock, toMatrix]
    have hJ : (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, 1; -1, 0] *
        (M : Matrix (Fin 2) (Fin 2) ℂ).map conj = !![0, 1; -1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination hd'
      · linear_combination -hd'
      · ring
    rw [hN, hN, toMatrix_congruence, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc] at hJ ⊢
    rw [hJ]
  have key' : (M : Matrix (Fin 2) (Fin 2) ℂ).map conj * (vecBlock x).map conj =
      (vecBlock (congruence M x)).map conj * (M : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.map conj) key
    simp only [Matrix.map_mul] at h
    rw [h]
    congr 1
    ext i j
    simp
  show fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
  simp [fromBlocks_multiply, key, key']

/-- Two unit spacelike vectors multiply to a diagonal matrix. -/
theorem exists_diag_eq_vec_mul_vec {v w : Space} (hv : quad v = -1) (hw : quad w = -1) :
    ∃ M, diag M = vec v * vec w := by
  have hdet : ∀ x, (vecBlock x).det = ((-quad x : ℝ) : ℂ) := fun x => by
    simp [vecBlock, Matrix.det_fin_two, quad, Complex.ext_iff, normSq_apply]
    constructor <;> ring
  refine ⟨⟨vecBlock v * (vecBlock w).map conj, ?_⟩, ?_⟩
  · rw [det_mul, show ((vecBlock w).map conj).det = conj (vecBlock w).det from
      (RingHom.map_det conj (vecBlock w)).symm, hdet, hdet, hv, hw]
    simp
  · show fromBlocks _ _ _ _ = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
    simp only [fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero, Matrix.map_mul]
    congr 2
    ext i j
    simp

/-- The sign of a parity. -/
def sgn (ε : ZMod 2) : ℝ := if ε = 0 then 1 else -1

/-- Signs multiply as parities add. -/
theorem sgn_add (ε δ : ZMod 2) : sgn (ε + δ) = sgn ε * sgn δ := by
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) ε with rfl | rfl <;>
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) δ with rfl | rfl <;>
    simp [sgn, CharTwo.add_self_eq_zero]

/-- A spin of a parity: a diagonal matrix, or a unit spacelike vector times one. -/
def IsPin (ε : ZMod 2) (X : Cl) : Prop :=
  if ε = 0 then ∃ M, diag M = X else ∃ v M, quad v = -1 ∧ vec v * diag M = X

/-- A unit spacelike vector is odd. -/
theorem isPin_vec {v : Space} (hv : quad v = -1) : IsPin 1 (vec v) :=
  ⟨v, 1, hv, by rw [map_one, mul_one]⟩

/-- The identity is even. -/
theorem isPin_one : IsPin 0 (1 : Cl) := ⟨1, map_one diag⟩

/-- Products of spins are spins. -/
theorem IsPin.mul {ε δ : ZMod 2} {X Y : Cl} (hX : IsPin ε X) (hY : IsPin δ Y) :
    IsPin (ε + δ) (X * Y) := by
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) ε with rfl | rfl <;>
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) δ with rfl | rfl <;>
    simp only [IsPin, zero_add, add_zero, CharTwo.add_self_eq_zero, if_true, one_ne_zero,
      if_false] at hX hY ⊢
  · obtain ⟨M, rfl⟩ := hX
    obtain ⟨N, rfl⟩ := hY
    exact ⟨M * N, map_mul diag M N⟩
  · obtain ⟨M, rfl⟩ := hX
    obtain ⟨w, N, hw, rfl⟩ := hY
    exact ⟨congruence M w, M * N, (quad_congruence M w).trans hw, by
      rw [map_mul, ← mul_assoc, ← mul_assoc, diag_mul_vec]⟩
  · obtain ⟨v, M, hv, rfl⟩ := hX
    obtain ⟨N, rfl⟩ := hY
    exact ⟨v, M * N, hv, by rw [map_mul, mul_assoc]⟩
  · obtain ⟨v, M, hv, rfl⟩ := hX
    obtain ⟨w, N, hw, rfl⟩ := hY
    obtain ⟨P, hP⟩ := exists_diag_eq_vec_mul_vec hv ((quad_congruence M w).trans hw)
    exact ⟨P * (M * N), by
      rw [map_mul, map_mul, hP, mul_assoc (vec v) (diag M), ← mul_assoc (diag M), diag_mul_vec,
        mul_assoc (vec (congruence M w)), ← mul_assoc]
      simp only [mul_assoc]⟩

/-- A spin has an inverse of the same parity. -/
theorem IsPin.exists_inverse {ε : ZMod 2} {X : Cl} (hX : IsPin ε X) :
    ∃ Y, IsPin ε Y ∧ Y * X = 1 ∧ X * Y = 1 := by
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) ε with rfl | rfl <;>
    simp only [IsPin, if_true, one_ne_zero, if_false] at hX ⊢
  · obtain ⟨M, rfl⟩ := hX
    exact ⟨diag M⁻¹, ⟨_, rfl⟩, by rw [← map_mul, inv_mul_cancel, map_one],
      by rw [← map_mul, mul_inv_cancel, map_one]⟩
  · obtain ⟨v, M, hv, rfl⟩ := hX
    have hsq : vec v * vec v = 1 := by rw [vec_mul_self, hv, neg_neg, one_smul]
    refine ⟨diag M⁻¹ * vec v, ⟨congruence M⁻¹ v, M⁻¹, (quad_congruence _ v).trans hv,
      (diag_mul_vec _ _).symm⟩, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (vec v), hsq, one_mul, ← map_mul, inv_mul_cancel, map_one]
    · rw [mul_assoc, ← mul_assoc (diag M), ← map_mul, mul_inv_cancel, map_one, one_mul, hsq]

/-- An element carries a frame to another: it is a spin and conjugates the vectors of the first
to those of the second, with the sign of its parity. -/
structure Transports (ε : ZMod 2) (X : Cl) (f g : Fin 4 → Space) : Prop where
  isPin : IsPin ε X
  mul_vec : ∀ i, X * vec (f i) = sgn ε • (vec (g i) * X)

/-- The identity carries a frame to itself. -/
theorem transports_one (f : Fin 4 → Space) : Transports 0 1 f f :=
  ⟨isPin_one, fun i => by simp [sgn]⟩

/-- A unit spacelike vector carries a frame to its reflection. -/
theorem transports_vec {n : Space} (hn : quad n = -1) (f : Fin 4 → Space) :
    Transports 1 (vec n) f fun i => reflect n (f i) :=
  ⟨isPin_vec hn, fun i => by rw [vec_mul_vec_eq_neg hn, sgn, if_neg one_ne_zero, neg_one_smul]⟩

/-- Carrying composes. -/
theorem Transports.trans {ε δ : ZMod 2} {X Y : Cl} {f g h : Fin 4 → Space}
    (hX : Transports ε X f g) (hY : Transports δ Y g h) : Transports (δ + ε) (Y * X) f h :=
  ⟨hY.isPin.mul hX.isPin, fun i => by
    rw [mul_assoc, hX.mul_vec, mul_smul_comm, ← mul_assoc, hY.mul_vec, smul_mul_assoc, smul_smul,
      mul_assoc, sgn_add, mul_comm (sgn ε)]⟩

/-- A spin that commutes with all vectors is a sign. -/
theorem eq_one_or_eq_neg_one {M : SL(2, ℂ)} (h : ∀ x, diag M * vec x = vec x * diag M) :
    diag M = 1 ∨ diag M = -1 := by
  obtain ⟨Y, -, -, hY⟩ := IsPin.exists_inverse (ε := 0) ⟨M, rfl⟩
  have hfix : ∀ x, congruence M x = x := fun x => vec_injective (by
    have := (diag_mul_vec M x).symm.trans (h x)
    calc vec (congruence M x) = vec (congruence M x) * diag M * Y := by
          rw [mul_assoc, hY, mul_one]
      _ = vec x := by rw [this, mul_assoc, hY, mul_one])
  have hm : moebius M = 1 := IsometryEquiv.ext fun p => ofPoint_injective (by
    show ofPoint (M • p) = ofPoint p
    rw [← congruence_ofPoint, hfix])
  rcases (moebius_eq_one_iff M).1 hm with rfl | rfl
  · exact Or.inl (map_one diag)
  · exact Or.inr (by rw [diag_neg, map_one])

/-- **An element that carries a basis to given vectors is determined up to sign.** -/
theorem Transports.eq_or_eq_neg {ε : ZMod 2} {X Y : Cl} {f g : Fin 4 → Space}
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (hX : Transports ε X f g)
    (hY : Transports ε Y f g) : Y = X ∨ Y = -X := by
  obtain ⟨X', hpin, hl, hr⟩ := hX.isPin.exists_inverse
  have hs : sgn ε * sgn ε = 1 := by rw [← sgn_add, CharTwo.add_self_eq_zero]; exact if_pos rfl
  have hX' : ∀ i, X' * vec (g i) = sgn ε • (vec (f i) * X') := fun i => by
    calc X' * vec (g i) = (sgn ε * sgn ε) • (X' * (vec (g i) * X) * X') := by
          rw [hs, one_smul, mul_assoc, mul_assoc, hr, mul_one]
      _ = sgn ε • (X' * (X * vec (f i)) * X') := by
          rw [hX.mul_vec, mul_smul_comm, smul_mul_assoc, smul_smul]
      _ = sgn ε • (vec (f i) * X') := by rw [← mul_assoc, hl, one_mul]
  obtain ⟨M, hM⟩ : ∃ M, diag M = X' * Y := by
    have := hpin.mul hY.isPin
    rwa [CharTwo.add_self_eq_zero, IsPin, if_pos rfl] at this
  have hcomm : ∀ x, diag M * vec x = vec x * diag M := by
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range f) := hf ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hM, mul_assoc, hY.mul_vec, mul_smul_comm, ← mul_assoc, hX', smul_mul_assoc, smul_smul,
        hs, one_smul, mul_assoc]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, mul_add, add_mul, hx, hy]
    | smul c x _ hx => rw [map_smul, mul_smul_comm, hx, smul_mul_assoc]
  rcases eq_one_or_eq_neg_one hcomm with h | h <;> rw [hM] at h
  · exact Or.inl (by rw [← one_mul Y, ← hr, mul_assoc, h, mul_one])
  · exact Or.inr (by rw [← one_mul Y, ← hr, mul_assoc, h, mul_neg, mul_one])

end FiniteTypeFoundations.SpinLift

end
