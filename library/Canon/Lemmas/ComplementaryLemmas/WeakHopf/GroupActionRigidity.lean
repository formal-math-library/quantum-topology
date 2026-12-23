import Canon.Lemmas.ComplementaryLemmas.WeakHopf.GroupActionCohomology
import Canon.Lemmas.ComplementaryLemmas.WeakHopf.Rigidity

/-!
# Rigidity for the weak Hopf algebra of a group action

If the order of a finite group `G` is invertible, the weak Hopf algebra of an action of `G` on a
finite set has a normalized Haar functional. So the cohomology of every pair in it vanishes in
positive degrees, among them that of the functions with diagonal values.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

variable {G X R : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [MulAction G X] [CommRing R]

attribute [local instance] actionWeakHopfAlgebra

/-- The functions with diagonal values form a pair. -/
theorem isCoclosed_diagonalSubalgebra : IsCoclosed (diagonalSubalgebra G X R) := by
  have h1 : ∀ (g : G) (x : X), matrixUnit R g x x ∈ diagonalSubalgebra G X R := by
    intro g x
    refine mem_diagonalSubalgebra.2 fun h => ?_
    rw [matrixUnit_apply]
    split_ifs
    · rw [Matrix.diag_single_same, Matrix.diagonal_single]
    · simp
  intro b hb
  rw [eq_sum_of_mem hb, map_sum]
  refine sum_mem fun g _ => ?_
  rw [map_sum]
  refine sum_mem fun x _ => ?_
  rw [map_smul, comul_matrixUnit]
  refine Submodule.smul_mem _ _ (sum_mem fun h _ => ?_)
  exact ⟨⟨_, h1 _ _⟩ ⊗ₜ ⟨_, h1 _ _⟩, rfl⟩

section Haar

variable (G X R) [Invertible (Fintype.card G : R)]

/-- The normalized Haar functional: the sum of the diagonal entries of all values, divided by the
order of the group. -/
noncomputable def haar : (G → Matrix X X R) →ₗ[R] R :=
  lift fun _ x y => if x = y then ⅟(Fintype.card G : R) else 0

variable {G X R}

omit [Group G] [MulAction G X] in
theorem haar_matrixUnit (g : G) (x y : X) :
    haar G X R (matrixUnit R g x y) = if x = y then ⅟(Fintype.card G : R) else 0 :=
  lift_matrixUnit _ _ _ _

omit [Invertible (Fintype.card G : R)] in
theorem antipode_antipode (b : G → Matrix X X R) : antipode R (antipode R b) = b := by
  have h : antipode R ∘ₗ antipode R = (LinearMap.id : (G → Matrix X X R) →ₗ[R] _) := by
    refine hom_ext fun g x y => ?_
    refine (congrArg (antipode R) (actionAntipode_matrixUnit g x y)).trans ?_
    refine (actionAntipode_matrixUnit _ _ _).trans ?_
    simp
  exact LinearMap.congr_fun h b

omit [Group G] [MulAction G X] in
theorem haar_mul_comm (a b : G → Matrix X X R) : haar G X R (a * b) = haar G X R (b * a) := by
  induction a using induction_on with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, mul_add, map_add, map_add, ha, ha']
  | smul c g x y =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => rw [add_mul, mul_add, map_add, map_add, hb, hb']
    | smul d h z w =>
      rw [smul_mul_smul_comm, smul_mul_smul_comm, matrixUnit_mul, matrixUnit_mul, map_smul,
        map_smul, mul_comm d]
      congr 1
      simp only [apply_ite (haar G X R), haar_matrixUnit, map_zero]
      split_ifs <;> simp_all

theorem isHaar_haar : IsHaar (haar G X R) where
  mem_target a := by
    have h : ∀ g x y, rightSlice (haar G X R) (comul (matrixUnit R g x y)) =
        if x = y then ⅟(Fintype.card G : R) • targetIdempotent G R x else 0 := by
      intro g x y
      rw [comul_matrixUnit, map_sum]
      simp only [rightSlice_tmul, haar_matrixUnit, smul_left_cancel_iff]
      split_ifs with h
      · rw [← Finset.smul_sum, h]
        rfl
      · simp
    induction a using induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | smul c g x y =>
      rw [map_smul, map_smul, h]
      refine Submodule.smul_mem _ _ ?_
      split_ifs
      · refine Submodule.smul_mem _ _ ?_
        rw [range_targetCounitalMap]
        exact Submodule.subset_span ⟨x, rfl⟩
      · exact zero_mem _
  comul_one := by
    have h : ∀ x : X, haar G X R (targetIdempotent G R x) = 1 := by
      intro x
      rw [targetIdempotent, map_sum]
      simp [haar_matrixUnit]
    rw [WeakHopf.comul_one, map_sum]
    simp only [rightSlice_tmul, h, one_smul]
    exact sum_sourceIdempotent
  mul_antipode a b := by rw [antipode_antipode, haar_mul_comm]

/-- If the order of the group is invertible, the cohomology of every pair vanishes in positive
degrees. -/
theorem subsingleton_coHochschildCohomology {B : Subalgebra R (G → Matrix X X R)}
    (hB : IsCoclosed B) {n : ℕ} (hn : n ≠ 0) : Subsingleton (CoHochschildCohomology R B n) :=
  isHaar_haar.subsingleton_coHochschildCohomology hB hn

end Haar

end ComplementaryLemmas.WeakHopf
