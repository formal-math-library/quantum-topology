/-
Existence of the lift of the reflection in the auxiliary direction.
-/
import Canon.Bridge.Proofs.SymmetryType.StableSymmetry
import Canon.Other.Proofs.Lemmas.StableHomotopy.CanonicalSplitting

/-!
# Lifts of the reflection exist

Every stabilization of a symmetry type has central lifts of the quarter turn, of the half turn and
of the double transposition of the four coordinates of the splitting, so it has a lift of the
reflection in the auxiliary direction.

Route: the group over `O(n + 3)` of the stable symmetry type is `H_{n+3}`, and it has central
lifts of the turns in the coordinate planes (`exists_spinLift`); the double transposition is a
product of two quarter turns and a half turn.
-/

noncomputable section

open Matrix
open Canon.StableHomotopy (StableSymmetryType extendMatrix)

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

theorem extendMatrix_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (extendMatrix A : Matrix (Fin N) (Fin N) ℝ) = A := by
  ext i j
  simp [extendMatrix]

/-- The homomorphism `H_{n+3} → G_{n+3}` is onto. -/
theorem ofBase_surjective : Function.Surjective (T.ofBase (le_refl (n + 3))) := by
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_inclLE_eq_of_supportedFrom (show 3 ≤ n + 3 + 3 by omega) g
    fun a b hab => hg a b (hab.imp
      (fun ha ⟨c, hc, he⟩ => by rw [coordinate, if_pos hc] at he; omega)
      fun hb ⟨c, hc, he⟩ => by rw [coordinate, if_pos hc] at he; omega)
  exact ⟨x, Subtype.ext hx⟩

/-- A central lift in `G_{n+3}` comes from one in `H_{n+3}`. -/
theorem exists_centralisesKer_of_isCentralLift {g : T.toStableSymmetryType.G (n + 3)}
    {A : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    (hg : T.toStableSymmetryType.IsCentralLift g A) :
    ∃ x : T.group 3, (T.ρ 3 x : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) = A ∧
      (T.ρ 3).CentralisesKer x := by
  obtain ⟨x, rfl⟩ := T.ofBase_surjective g
  refine ⟨x, ?_, fun z hz => ?_⟩
  · rw [← hg.1, matrix_ofBase, extendMatrix_self]
  · have h1 : T.toStableSymmetryType.ρ (n + 3) (T.ofBase le_rfl z) = 1 := Subtype.ext (by
      change T.toStableSymmetryType.matrix (n + 3) (T.ofBase le_rfl z) = 1
      rw [matrix_ofBase, extendMatrix_self, hz]
      rfl)
    refine T.inclLE_injective (show 3 ≤ n + 3 + 3 by omega) ?_
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hg.2 _ h1)

end SymmetryType.Stabilization

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The double transposition is a product of two quarter turns and a half turn. -/
theorem planeSwap_eq (m : ℕ) :
    planeSwap m = StableSymmetryType.quarterTurn m (m + 2) *
      StableSymmetryType.quarterTurn (m + 1) (m + 3) *
      StableSymmetryType.doubleFlip (m + 2) (m + 3) := by
  have hne02 : splittingCoord m 0 ≠ splittingCoord m 2 := by simp [splittingCoord]
  have hne13 : splittingCoord m 1 ≠ splittingCoord m 3 := by simp [splittingCoord]
  have h02 := signedPerm_swap_eq hne02
  have h13 := signedPerm_swap_eq hne13
  have hd : (StableSymmetryType.doubleFlip (m + 2) (m + 3) :
      Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) =
      signedPerm 1 fun c => if (c : ℕ) = m + 2 ∨ (c : ℕ) = m + 3 then -1 else 1 := by
    rw [signedPerm_one]; rfl
  simp only [splittingCoord, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show ((3 : Fin 4) : ℕ) = 3 from rfl] at h02 h13
  rw [← h02, ← h13, hd, signedPerm_mul, signedPerm_mul, mul_one, planeSwap]
  congr 1
  funext c
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def, Pi.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all

/-- Every stabilization of a symmetry type has a lift of the reflection in the auxiliary
direction. -/
theorem nonempty_reflectionLift : Nonempty T.ReflectionLift := by
  let e : Fin (m + 1 + 3) := splittingCoord m 0
  let a₁ : Fin (m + 1 + 3) := splittingCoord m 1
  let a₂ : Fin (m + 1 + 3) := splittingCoord m 2
  let a₃ : Fin (m + 1 + 3) := splittingCoord m 3
  have h01 : e ≠ a₁ := by simp [e, a₁, splittingCoord]
  have h02 : e ≠ a₂ := by simp [e, a₂, splittingCoord]
  have h03 : e ≠ a₃ := by simp [e, a₃, splittingCoord]
  have h12 : a₁ ≠ a₂ := by simp [a₁, a₂, splittingCoord]
  have h13 : a₁ ≠ a₃ := by simp [a₁, a₃, splittingCoord]
  have h23 : a₂ ≠ a₃ := by simp [a₂, a₃, splittingCoord]
  let P := T.toStableSymmetryType
  obtain ⟨x, y, -, -, hx, hy, -⟩ := P.exists_spinLift h01 h02 h03 h12 h13 h23
  obtain ⟨u, -, v, -, hu, -, hv, -⟩ := P.exists_spinLift h02 h01 h03 h12.symm h23 h13
  obtain ⟨-, w, -, -, -, hw, -⟩ := P.exists_spinLift h12 h13 h01.symm h23 h02.symm h03.symm
  obtain ⟨turn, hturn, hturn'⟩ := T.exists_centralisesKer_of_isCentralLift hx
  obtain ⟨flip, hflip, hflip'⟩ := T.exists_centralisesKer_of_isCentralLift hy
  obtain ⟨u', hu1, hu2⟩ := T.exists_centralisesKer_of_isCentralLift hu
  obtain ⟨v', hv1, hv2⟩ := T.exists_centralisesKer_of_isCentralLift hv
  obtain ⟨w', hw1, hw2⟩ := T.exists_centralisesKer_of_isCentralLift hw
  exact ⟨ReflectionLift.ofLifts turn flip (u' * v' * w') (hturn.trans (quarterTurn_eq m).symm)
    (hflip.trans (halfTurn_eq m).symm) (by
      rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, hu1, hv1, hw1]
      exact (planeSwap_eq m).symm) hturn' hflip' ((hu2.mul hv2).mul hw2)⟩

end SymmetryType.Stabilization
