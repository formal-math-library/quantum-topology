import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Frame
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# The triangular frame of the special linear group

For a simply connected based root datum of type `A_n` the diagonal torus and the elementary matrices
next to the diagonal form a triangular frame of `SL_(n+1)`.

## Main results

* `HopfAlgebra.SpecialLinearFunctions.exists_triangularFrame`
-/

noncomputable section

universe u

open Matrix TensorProduct Coalgebra

namespace HopfAlgebra.SpecialLinearFunctions

/-- **Elementary matrices next to the diagonal generate** all matrices of trace zero, with
brackets. -/
theorem mem_of_trace_eq_zero {k : Type*} [CommRing k] {n : ℕ}
    (S : Submodule k (Matrix (Fin (n + 1)) (Fin (n + 1)) k))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S)
    (he : ∀ i : Fin n, Matrix.single i.castSucc i.succ 1 ∈ S)
    (hf : ∀ i : Fin n, Matrix.single i.succ i.castSucc 1 ∈ S)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hM : M.trace = 0) : M ∈ S := by
  have hc {a b c : Fin (n + 1)} (h : a ≠ c) (h₁ : Matrix.single a b (1 : k) ∈ S)
      (h₂ : Matrix.single b c 1 ∈ S) : Matrix.single a c (1 : k) ∈ S := by
    have h₃ := hS _ h₁ _ h₂
    rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h.symm, sub_zero,
      one_mul] at h₃
  have h₀ (m : ℕ) : ∀ a b : Fin (n + 1), (b : ℕ) = a + (m + 1) →
      Matrix.single a b (1 : k) ∈ S ∧ Matrix.single b a (1 : k) ∈ S := by
    induction m with
    | zero =>
      intro a b h
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show a ≠ Fin.last n by
        rintro rfl
        have := b.isLt
        simp at h
        omega)
      obtain rfl : b = i.succ := Fin.ext (by simpa using h)
      exact ⟨he i, hf i⟩
    | succ m ih =>
      intro a b h
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show b ≠ 0 by
        rintro rfl
        simp at h)
      have h₁ : (i.castSucc : ℕ) = a + (m + 1) := by
        have : (i : ℕ) + 1 = a + (m + 1 + 1) := by simpa using h
        simp only [Fin.val_castSucc]
        omega
      have h₂ : a ≠ i.succ := by
        rintro rfl
        omega
      exact ⟨hc h₂ (ih _ _ h₁).1 (he i), hc h₂.symm (hf i) (ih _ _ h₁).2⟩
  have h₁ (a b : Fin (n + 1)) (h : a ≠ b) : Matrix.single a b (1 : k) ∈ S := by
    obtain h' | h' := lt_or_gt_of_ne (Fin.val_ne_of_ne h)
    · exact (h₀ (b - a - 1) a b (by omega)).1
    · exact (h₀ (a - b - 1) b a (by omega)).2
  have h₂ (a b : Fin (n + 1)) : Matrix.single a a (1 : k) - Matrix.single b b 1 ∈ S := by
    obtain rfl | h := eq_or_ne a b
    · rw [sub_self]
      exact S.zero_mem
    · have h₃ := hS _ (h₁ a b h) _ (h₁ b a h.symm)
      rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at h₃
  have h₃ : M = ∑ a, ∑ b, M a b • if a = b then Matrix.single a a (1 : k) - Matrix.single 0 0 1 else
      Matrix.single a b (1 : k) := by
    have h₄ : ∑ a, ∑ b, M a b • (if a = b then
        Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : k) else 0) = 0 := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_smul]
      exact (congrArg (· • _) hM).trans (zero_smul _ _)
    refine ((Matrix.matrix_eq_sum_single M).trans (sub_zero _).symm).trans ?_
    rw [← h₄, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · subst h
      rw [smul_sub, Matrix.smul_single, Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [smul_zero, sub_zero, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h₃]
  refine S.sum_mem fun a _ => S.sum_mem fun b _ => S.smul_mem _ ?_
  split_ifs with h
  · exact h₂ a 0
  · exact h₁ a b h

variable {k : Type u} [Field k] {n : ℕ} {X : Type*} [AddCommGroup X]

/-- The commutator of a diagonal matrix with an elementary one. -/
theorem diagonal_commutator (d : Fin (n + 1) → k) (i j : Fin (n + 1)) :
    diagonal d * Matrix.single i j 1 - Matrix.single i j 1 * diagonal d =
      (d i - d j) • Matrix.single i j 1 := by
  ext a c
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply]
  split_ifs with h
  · rw [h.1, h.2, smul_eq_mul]
    ring
  · simp

/-- The diagonal matrix of characters with sum zero has determinant one. -/
theorem det_characterMatrix {w : Fin (n + 1) → X} (hw : ∑ a, w a = 0) :
    (diagonal fun a => (AddMonoidAlgebra.of k X (.ofAdd (w a)) : AddMonoidAlgebra k X)).det =
      1 := by
  rw [det_diagonal, ← map_prod, ← ofAdd_sum, hw, ofAdd_zero, map_one]

/-- The diagonal torus of the special linear group with given characters. -/
def diagonalTorus (w : Fin (n + 1) → X) (hw : ∑ a, w a = 0) :
    SpecialLinearFunctions k (n + 1) →ₐc[k] AddMonoidAlgebra k X :=
  .ofAlgHom (lift _ (det_characterMatrix (k := k) hw))
    (algHom_ext fun i j => by
      change counit (R := k) (lift _ (det_characterMatrix (k := k) hw) _) = counitAlg k (n + 1) _
      rw [lift_entry, counitAlg_entry, diagonal_apply, one_apply, apply_ite (counit (R := k)),
        map_zero]
      simp)
    (algHom_ext fun i j => by
      change Algebra.TensorProduct.map _ _ (comulAlg k (n + 1) _) =
        comul (R := k) (lift _ (det_characterMatrix (k := k) hw) _)
      rw [comulAlg_entry, lift_entry, map_sum]
      simp only [Algebra.TensorProduct.map_tmul, lift_entry, diagonal_apply]
      obtain rfl | h := eq_or_ne i j
      · simp [ite_tmul]
      · simp [ite_tmul, h])

theorem diagonalTorus_entry {w : Fin (n + 1) → X} {hw : ∑ a, w a = 0} (i j : Fin (n + 1)) :
    diagonalTorus (k := k) w hw (entry k (n + 1) i j) =
      if i = j then AddMonoidAlgebra.single (w i) 1 else 0 :=
  (lift_entry _ (det_characterMatrix hw) i j).trans (diagonal_apply _ _ _)

/-- The tangent vectors of the diagonal torus are the diagonal matrices of their values at the
characters. -/
theorem tangentMatrix_torusLie {w : Fin (n + 1) → X} {hw : ∑ a, w a = 0} (l : X →+ k) :
    tangentMatrix (torusLie (diagonalTorus (k := k) w hw) l) = diagonal fun a => l (w a) := by
  ext i j
  rw [tangentMatrix_apply, toForm_torusLie, diagonalTorus_entry, diagonal_apply,
    apply_ite (characterForm l), characterForm_single, map_zero, one_mul]

/-- The diagonal torus is closed if its characters are a generating set. -/
theorem surjective_diagonalTorus {w : Fin (n + 1) → X} {hw : ∑ a, w a = 0}
    (h : ∀ x, ∃ c : Fin (n + 1) → ℤ, x = ∑ a, c a • w a) :
    Function.Surjective (diagonalTorus (k := k) w hw) := by
  let φ := AlgHomClass.toAlgHom (diagonalTorus (k := k) w hw)
  let S : AddSubmonoid X :=
    { carrier := {x | AddMonoidAlgebra.single x (1 : k) ∈ φ.range}
      zero_mem' := one_mem φ.range
      add_mem' := fun {x y} hx hy => by
        have h₁ := φ.range.mul_mem hx hy
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at h₁ }
  have hS (a) : w a ∈ S :=
    ⟨entry k (n + 1) a a, (diagonalTorus_entry (hw := hw) a a).trans (if_pos rfl)⟩
  have hS' (a) : -w a ∈ S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hw
    rw [neg_eq_of_add_eq_zero_right hw]
    exact S.sum_mem fun c _ => hS c
  have hS₂ (x) : x ∈ S := by
    obtain ⟨c, rfl⟩ := h x
    refine S.sum_mem fun a _ => ?_
    obtain ⟨m, h | h⟩ := (c a).eq_nat_or_neg
    · rw [h, natCast_zsmul]
      exact S.nsmul_mem (hS a) m
    · rw [h, neg_smul, ← smul_neg, natCast_zsmul]
      exact S.nsmul_mem (hS' a) m
  intro f
  change f ∈ φ.range
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single x c =>
    have h₁ := φ.range.smul_mem (hS₂ x) c
    rwa [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at h₁

variable {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}

/-- **The triangular frame of the special linear group**: the diagonal torus and the elementary
matrices next to the diagonal, for a simply connected based root datum of type `A_n`. -/
theorem exists_triangularFrame (ε : Fin n ≃ b.support)
    (hA : ∀ i j, b.cartanMatrix (ε i) (ε j) = CartanMatrix.A n i j)
    (hX : Function.Bijective fun (x : X) (i : Fin n) ↦ P.coroot' (ε i) x) :
    ∃ (φ : SpecialLinearFunctions k (n + 1) →ₐc[k] AddMonoidAlgebra k X)
      (F : TriangularFrame φ b), ∀ i a c,
        PointDerivation.toForm k _ (F.e (ε i)) (entry k (n + 1) a c) =
            (if a = i.castSucc ∧ c = i.succ then 1 else 0) ∧
          PointDerivation.toForm k _ (F.f (ε i)) (entry k (n + 1) a c) =
            if a = i.succ ∧ c = i.castSucc then 1 else 0 := by
  let d (a : Fin (n + 1)) (i : Fin n) : ℤ :=
    (if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0
  choose w hw using fun a => hX.surjective (d a)
  have hw (a i) : P.coroot' (ε i) (w a) = d a i := congrFun (hw a) i
  have hX' {x y : X} (h : ∀ i, P.coroot' (ε i) x = P.coroot' (ε i) y) : x = y :=
    hX.injective (funext h)
  have hw₀ : ∑ a, w a = 0 := hX' fun i => by
    simp [hw, d]
  have hroot (i : Fin n) : w i.castSucc - w i.succ = P.root (ε i) := hX' fun j => by
    have h₁ : P.coroot' (ε j) (P.root (ε i)) = CartanMatrix.A n i j := by
      rw [← hA]
      exact (P.algebraMap_pairingIn ℤ (ε i) (ε j)).symm
    rw [h₁, map_sub, hw, hw]
    simp only [d, CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hgen (x : X) : ∃ c : Fin (n + 1) → ℤ, x = ∑ a, c a • w a := by
    let c (a : Fin (n + 1)) : ℤ := ∑ i : Fin n, if a ≤ i.castSucc then P.coroot' (ε i) x else 0
    refine ⟨c, hX' fun j => ?_⟩
    have h₁ : ∑ a, c a * d a j = c j.castSucc - c j.succ := by
      simp [d, mul_sub]
    simp only [map_sum, map_zsmul, hw, smul_eq_mul, h₁, c, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [Fin.le_def]
    · intro i _ hi
      have h₂ : (j.castSucc ≤ i.castSucc) ↔ j.succ ≤ i.castSucc := by
        have := Fin.val_ne_of_ne hi
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega
      simp [h₂]
  let φ := diagonalTorus (k := k) w hw₀
  choose e he using fun i : Fin n => exists_tangent (k := k)
    (M := Matrix.single i.castSucc i.succ 1) (by simp [Fin.ext_iff])
  choose f hf using fun i : Fin n => exists_tangent (k := k)
    (M := Matrix.single i.succ i.castSucc 1) (by simp [Fin.ext_iff])
  refine ⟨φ, ⟨fun i => e (ε.symm i), fun i => f (ε.symm i), surjective_diagonalTorus hgen,
    fun l i => ?_, fun l i => ?_, fun i j => ?_, ?_⟩, fun i a c => ⟨?_, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := ε.surjective i
    refine tangentMatrix_injective ?_
    rw [tangentMatrix_lie, tangentMatrix_torusLie, map_smul, ε.symm_apply_apply, he, ← hroot,
      diagonal_commutator, map_sub]
  · obtain ⟨i, rfl⟩ := ε.surjective i
    refine tangentMatrix_injective ?_
    rw [tangentMatrix_lie, tangentMatrix_torusLie, map_smul, ε.symm_apply_apply, hf, ← hroot,
      diagonal_commutator, map_sub, neg_sub]
  · obtain ⟨i, rfl⟩ := ε.surjective i
    obtain ⟨j, rfl⟩ := ε.surjective j
    refine tangentMatrix_injective ?_
    rw [tangentMatrix_lie, ε.symm_apply_apply, ε.symm_apply_apply, he, hf]
    obtain rfl | h := eq_or_ne i j
    · rw [if_pos rfl, tangentMatrix_torusLie, single_mul_single_same, single_mul_single_same,
        one_mul]
      ext a c
      rw [Matrix.sub_apply, single_apply, single_apply, diagonal_apply, corootMap_apply, hw]
      obtain rfl | h := eq_or_ne a c
      · simp [d, eq_comm]
      · rw [if_neg h, if_neg fun h' => h (h'.1.symm.trans h'.2),
          if_neg fun h' => h (h'.1.symm.trans h'.2), sub_zero]
    · rw [if_neg fun h' => h (ε.injective h'), map_zero,
        single_mul_single_of_ne _ _ _ _ fun h' => h (Fin.succ_injective _ h'),
        single_mul_single_of_ne _ _ _ _ fun h' => h (Fin.castSucc_injective _ h').symm, sub_zero]
  · refine eq_top_iff.2 fun ξ _ => ?_
    let L := LieSubalgebra.lieSpan k (PointDerivation k (SpecialLinearFunctions k (n + 1)))
      (Set.range (torusLie φ) ∪ Set.range (fun i => e (ε.symm i)) ∪
        Set.range fun i => f (ε.symm i))
    obtain ⟨η, hη, h⟩ := mem_of_trace_eq_zero (L.toSubmodule.map tangentMatrix) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨⁅x, y⁆, L.lie_mem hx hy, tangentMatrix_lie x y⟩)
      (fun i => ⟨e i, LieSubalgebra.subset_lieSpan (.inl (.inr ⟨ε i, by simp⟩)), he i⟩)
      (fun i => ⟨f i, LieSubalgebra.subset_lieSpan (.inr ⟨ε i, by simp⟩), hf i⟩)
      (trace_tangentMatrix ξ)
    exact tangentMatrix_injective h ▸ hη
  · have h := congrFun (congrFun (he i) a) c
    rw [tangentMatrix_apply, single_apply] at h
    simpa [eq_comm] using h
  · have h := congrFun (congrFun (hf i) a) c
    rw [tangentMatrix_apply, single_apply] at h
    simpa [eq_comm] using h

end HopfAlgebra.SpecialLinearFunctions

end
