import Canon.BMW.MinusRelations
import Canon.Lemmas.BMW.MinusForm
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the relations of the Birman–Wenzl–Murakami algebra

A family satisfies `BWMAlgebra.Relations` exactly when it is the image of the generators under an
algebra map out of the algebra.  Scalar examples on every number of strands, a two-strand example
with `δ ≠ 1`, a non-scalar example on four strands in which neighbouring generators do not commute,
and families that fail single relations.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- A family satisfies the relations exactly when an algebra map out of the algebra sends the
generators to it. -/
theorem relations_iff_exists_algHom {A : Type*} [Ring A] [Algebra R A]
    (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A) :
    Relations lam δ z G E ↔ ∃ φ : BWMAlgebra R lam δ z n →ₐ[R] A,
      (∀ i, φ (g lam δ z i : BWMAlgebra R lam δ z n) = G i) ∧ ∀ i, φ (e lam δ z i) = E i := by
  refine ⟨fun h => ⟨lift h, lift_g h, lift_e h⟩, ?_⟩
  rintro ⟨φ, hG, hE⟩
  have hr := relations lam δ z (n := n)
  have hG' : ∀ i, φ (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) =
      (((G i)⁻¹ : Aˣ) : A) := fun i => by
    have hu : Units.map (φ : BWMAlgebra R lam δ z n →* A) (g lam δ z i) = G i := Units.ext (hG i)
    rw [← hu]
    rfl
  constructor
  · intro i
    simpa [hE] using congrArg φ (hr.e_mul_e i)
  · intro i j h
    simpa [hG] using congrArg φ (hr.braid i j h)
  · intro i j h
    simpa [hG] using congrArg φ (hr.g_comm i j h)
  · intro i j h
    simpa [hG, hE] using congrArg φ (hr.g_e_comm i j h)
  · intro i j h
    simpa [hE] using congrArg φ (hr.e_comm i j h)
  · intro i j h
    simpa [hE] using congrArg φ (hr.e_e_e i j h)
  · intro i j h
    simpa [hG, hE] using congrArg φ (hr.g_g_e i j h)
  · intro i j h
    simpa [hG, hE] using congrArg φ (hr.e_g_g i j h)
  · intro i
    simpa [hG, hG', hE] using congrArg φ (hr.skein i)
  · intro i
    simpa [hG, hE] using congrArg φ (hr.g_mul_e i)
  · intro i
    simpa [hG, hE] using congrArg φ (hr.e_mul_g i)
  · intro i j h
    simpa [hG, hE] using congrArg φ (hr.e_g_e i j h)

/-- The images of a family with the relations under an algebra map again satisfy them. -/
theorem relations_map {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {G : Fin (n - 1) → Aˣ} {E : Fin (n - 1) → A} (h : Relations lam δ z G E) (f : A →ₐ[R] B) :
    Relations lam δ z (fun i => Units.map (f : A →* B) (G i)) (fun i => f (E i)) := by
  obtain ⟨φ, hG, hE⟩ := (relations_iff_exists_algHom lam δ z G E).1 h
  refine (relations_iff_exists_algHom lam δ z _ _).2 ⟨f.comp φ, fun i => ?_, fun i => ?_⟩
  · simp [hG]
  · simp [hE]

/-- For `δ = 1` and `λ = -1` the scalars `G i = -1`, `E i = 1` satisfy the relations on every
number of strands, whatever `z` is. -/
theorem relations_neg_one (z : ℚ) (n : ℕ) :
    Relations (-1 : ℚˣ) 1 z (fun _ : Fin (n - 1) => (-1 : ℚˣ)) (fun _ => (1 : ℚ)) := by
  constructor <;> intros <;> simp

/-- For `z = -3/2` the scalars `G i = 2`, `E i = 0` satisfy the relations, whatever `λ` and `δ`. -/
theorem relations_two (lam : ℚˣ) (δ : ℚ) (n : ℕ) :
    Relations lam δ (-3 / 2) (fun _ : Fin (n - 1) => Units.mk0 (2 : ℚ) two_ne_zero)
      (fun _ => (0 : ℚ)) := by
  constructor <;> intros <;> (simp; try norm_num)

/-- On two strands `G = λ⁻¹`, `E = δ` satisfy the relations when `λ⁻¹ - λ = z (δ - 1)`. -/
theorem relations_two_strands (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) :
    Relations lam δ z (fun _ : Fin (2 - 1) => lam⁻¹) (fun _ => δ) := by
  refine (relations_iff_exists_algHom lam δ z _ _).2
    ⟨loopChar lam δ z h, fun i => loopChar_g lam δ z h i, fun i => loopChar_e lam δ z h i⟩

/-- Families that fail single relations: an `E` whose square is not `δ E`, two neighbours that
violate the braid relation, a crossing that violates the skein relation, a wrong untwisting. -/
theorem not_relations :
    ¬ Relations (1 : ℚˣ) 2 0 (fun _ : Fin (2 - 1) => (1 : ℚˣ)) (fun _ => (1 : ℚ)) ∧
    ¬ Relations (1 : ℚˣ) 0 (-3 / 2)
      ![Units.mk0 (2 : ℚ) two_ne_zero, Units.mk0 (-1 / 2 : ℚ) (by norm_num)]
      (fun _ : Fin (3 - 1) => (0 : ℚ)) ∧
    ¬ Relations (1 : ℚˣ) 0 0 (fun _ : Fin (2 - 1) => Units.mk0 (2 : ℚ) two_ne_zero)
      (fun _ => (0 : ℚ)) ∧
    ¬ Relations (1 : ℚˣ) 1 0 (fun _ : Fin (2 - 1) => (-1 : ℚˣ)) (fun _ => (1 : ℚ)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.e_mul_e 0
    norm_num at this
  · have := h.braid 0 1 rfl
    norm_num at this
  · have := h.skein 0
    norm_num at this
  · have := h.g_mul_e 0
    norm_num at this

-- nine entries for each of the forty relations between explicit matrices
set_option maxHeartbeats 1600000 in
/-- A Temperley–Lieb representation on three sites: the `k`-th row of `E k` is that of the matrix
`(d, 1, 0; 1, d, 1; 0, 1, d)` with `d = -17/4`, all other rows vanish, and `G k = 2 + E k / 2`.
It satisfies the relations on four strands for `λ = -8`, `δ = d`, `z = -3/2`. -/
theorem relations_sites : ∃ G : Fin (4 - 1) → (Matrix (Fin 3) (Fin 3) ℚ)ˣ,
    (∀ i, (G i : Matrix (Fin 3) (Fin 3) ℚ) =
      ![!![-1 / 8, 1 / 2, 0; 0, 2, 0; 0, 0, 2], !![2, 0, 0; 1 / 2, -1 / 8, 1 / 2; 0, 0, 2],
        !![2, 0, 0; 0, 2, 0; 0, 1 / 2, -1 / 8]] i) ∧
    Relations (Units.mk0 (-8 : ℚ) (by norm_num)) (-17 / 4) (-3 / 2) G
      ![!![-17 / 4, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, -17 / 4, 1; 0, 0, 0],
        !![0, 0, 0; 0, 0, 0; 0, 1, -17 / 4]] := by
  refine ⟨fun k => ⟨
    ![!![-1 / 8, 1 / 2, 0; 0, 2, 0; 0, 0, 2], !![2, 0, 0; 1 / 2, -1 / 8, 1 / 2; 0, 0, 2],
      !![2, 0, 0; 0, 2, 0; 0, 1 / 2, -1 / 8]] k,
    ![!![-8, 2, 0; 0, 1 / 2, 0; 0, 0, 1 / 2], !![1 / 2, 0, 0; 2, -8, 2; 0, 0, 1 / 2],
      !![1 / 2, 0, 0; 0, 1 / 2, 0; 0, 2, -8]] k, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  constructor
  · intro i
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  all_goals first
    | intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | (ext r c; fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
    | intro i
      fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

end BWMAlgebra
