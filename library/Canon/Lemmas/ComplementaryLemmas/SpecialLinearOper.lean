/-
Opers for the special linear groups in matrices.
-/
import Canon.Lemmas.ComplementaryLemmas.SplitOper
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear

/-!
# Opers for the special linear groups

The connection `ℏ d + M dt` on the trivial torsor of the special linear group over a curve with a
coordinate `t` is an oper for the trivial reduction to the upper triangular matrices exactly when
the matrix `M` has nothing below the first subdiagonal and units on it.  So `d + ∑ f_i dt` is an
oper on the affine line, and `d` is not.

## Main definitions

* `ComplementaryLemmas.SpecialLinearOper.matrixOf`: the matrix of an element of the Lie algebra.
* `ComplementaryLemmas.SpecialLinearOper.operStructure`: the trivial torsor with its trivial reduction.

## Main results

* `ComplementaryLemmas.SpecialLinearOper.exists_hOper_iff`,
  `ComplementaryLemmas.SpecialLinearOper.exists_hOper_iff_isUnit`: the opers with this reduction.
* `ComplementaryLemmas.SpecialLinearOper.exists_oper_affineLine`: an oper on the affine line.
* `ComplementaryLemmas.SpecialLinearOper.not_exists_oper_zero`: the connection `d` is not an oper.
-/

noncomputable section

open TensorProduct HopfAlgebra RootPairing MainEquivalence

universe u w

namespace ComplementaryLemmas.SpecialLinearOper

open Coefficients RootFiltration TrivialTorsor SplitOper HopfAlgebra.SpecialLinearFunctions

section Height

variable {m : ℕ}

theorem reflectionPerm_eq (p : DistinctPair (ULift.{u} (Fin (m + 1)))) :
    (specialLinear (ULift.{u} (Fin (m + 1)))).reflectionPerm p p = ⟨p.1.swap, p.2.symm⟩ :=
  Subtype.ext (Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _))

theorem simplePair_mem (i : Fin m) : simplePair.{u} i ∈ (specialLinearBase.{u} m).support :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The height of a root is the distance of its two indices. -/
theorem height_eq (p : DistinctPair (ULift.{u} (Fin (m + 1)))) :
    (specialLinearBase.{u} m).height p = (p.1.2.down : ℤ) - p.1.1.down := by
  have one (i j : Fin (m + 1)) (h) (hij : (j : ℕ) = i + 1) :
      (specialLinearBase.{u} m).height ⟨(⟨i⟩, ⟨j⟩), h⟩ = 1 := by
    have hi : (i : ℕ) < m := by omega
    have hp : (⟨(⟨i⟩, ⟨j⟩), h⟩ : DistinctPair (ULift.{u} (Fin (m + 1)))) = simplePair ⟨i, hi⟩ :=
      Subtype.ext (Prod.ext rfl (ULift.ext _ _ (Fin.ext hij)))
    rw [hp]
    exact (specialLinearBase.{u} m).height_one_of_mem_support (simplePair_mem _)
  have key (n : ℕ) : ∀ (i j : Fin (m + 1)) (h), (j : ℕ) = i + (n + 1) →
      (specialLinearBase.{u} m).height ⟨(⟨i⟩, ⟨j⟩), h⟩ = n + 1 := by
    induction n with
    | zero => exact fun i j h hij ↦ one i j h hij
    | succ n ih =>
      intro i j h hij
      obtain ⟨l, hl⟩ : ∃ l : Fin (m + 1), (l : ℕ) = i + (n + 1) := ⟨⟨i + (n + 1), by omega⟩, rfl⟩
      have h1 : (⟨i⟩ : ULift.{u} (Fin (m + 1))) ≠ ⟨l⟩ := fun h ↦ by
        have := congrArg Fin.val (ULift.up_injective h)
        omega
      have h2 : (⟨l⟩ : ULift.{u} (Fin (m + 1))) ≠ ⟨j⟩ := fun h ↦ by
        have := congrArg Fin.val (ULift.up_injective h)
        omega
      let R := specialLinear (ULift.{u} (Fin (m + 1)))
      have hr : R.root ⟨(⟨i⟩, ⟨j⟩), h⟩ = R.root ⟨(⟨i⟩, ⟨l⟩), h1⟩ + R.root ⟨(⟨l⟩, ⟨j⟩), h2⟩ :=
        (sub_add_sub_cancel _ _ _).symm
      rw [(specialLinearBase.{u} m).height_add hr, ih i l h1 hl, one l j h2 (by omega)]
      push_cast
      rfl
  obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, h⟩ := p
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · rw [key (j - i - 1) i j h (by omega)]
    change _ = ((j : ℕ) : ℤ) - (i : ℕ)
    omega
  · exact absurd (congrArg ULift.up (Fin.ext hij)) h
  · have h1 : (specialLinearBase.{u} m).height ((specialLinear _).reflectionPerm _ _) = _ :=
      (specialLinearBase.{u} m).height_reflectionPerm_self ⟨(⟨j⟩, ⟨i⟩), h.symm⟩
    rw [reflectionPerm_eq, key (i - j - 1) j i h.symm (by omega)] at h1
    change _ = ((j : ℕ) : ℤ) - (i : ℕ)
    refine h1.trans ?_
    omega

end Height

variable {k : Type u} [Field k] [CharZero k] {m : ℕ} {A : Type w} [CommRing A] [Algebra k A]

theorem coord_eq (p : DistinctPair (ULift.{u} (Fin (m + 1))))
    (ξ : PointDerivation k (SpecialLinearFunctions k (m + 1))) :
    coord (specialLinearRootDecomposition k m) p ξ = tangentMatrix ξ p.1.1.down p.1.2.down := by
  classical
  obtain ⟨l, c, rfl⟩ := (specialLinearRootDecomposition k m).exists_eq_add_sum ξ
  rw [coord_torusLie_add_sum, map_add, map_sum, tangentMatrix_torusLie, Matrix.add_apply,
    Matrix.diagonal_apply_ne _ fun h ↦ p.2 (ULift.down_injective h), zero_add, Matrix.sum_apply,
    Finset.sum_eq_single p (fun q _ hq ↦ ?_) (by simp)]
  · rw [map_smul]
    change _ = (c p • tangentMatrix (offDiagonal k m p)) _ _
    rw [tangentMatrix_offDiagonal, Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one]
  · rw [map_smul]
    change (c q • tangentMatrix (offDiagonal k m q)) _ _ = 0
    rw [tangentMatrix_offDiagonal, Matrix.smul_apply, Matrix.single_apply_of_ne, smul_zero]
    exact fun h ↦ hq (Subtype.ext (Prod.ext (ULift.down_injective h.1) (ULift.down_injective h.2)))

variable (k m A) in
/-- The matrix of an element of `A ⊗ 𝔰𝔩_(m+1)`. -/
def matrixOf : A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1)) →ₗ[A]
    Matrix (Fin (m + 1)) (Fin (m + 1)) A :=
  LinearMap.liftBaseChange A ((Algebra.linearMap k A).mapMatrix ∘ₗ tangentMatrix)

omit [CharZero k] in
theorem matrixOf_tmul (a : A) (ξ : PointDerivation k (SpecialLinearFunctions k (m + 1)))
    (i j : Fin (m + 1)) :
    matrixOf k m A (a ⊗ₜ ξ) i j = a * algebraMap k A (tangentMatrix ξ i j) := rfl

omit [CharZero k] in
theorem repr_matrixOf (x : A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1)))
    (i j : Fin (m + 1)) (n : Module.Free.ChooseBasisIndex k A) :
    (Module.Free.chooseBasis k A).repr (matrixOf k m A x i j) n =
      tangentMatrix (component n x) i j := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Matrix.add_apply, Finsupp.add_apply, hx, hy]
  | tmul a ξ =>
    rw [matrixOf_tmul, component_tmul, map_smul, Matrix.smul_apply, mul_comm, ← Algebra.smul_def,
      map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Nothing lies below the first subdiagonal. -/
theorem mem_lower_iff {x : A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1))} :
    x ∈ (lower (specialLinearRootDecomposition k m) (specialLinearBase m)).baseChange A ↔
      ∀ i j : Fin (m + 1), (j : ℕ) + 1 < i → matrixOf k m A x i j = 0 := by
  simp only [mem_baseChange_iff, mem_torusRootSpan_iff, coord_eq, lowerRoots, Set.mem_ofPred_eq,
    height_eq]
  constructor
  · intro h i j hij
    refine (Module.Free.chooseBasis k A).repr.map_eq_zero_iff.1 (Finsupp.ext fun n ↦ ?_)
    rw [repr_matrixOf]
    exact h n ⟨(⟨i⟩, ⟨j⟩), fun h ↦ by
      have := congrArg Fin.val (ULift.up_injective h)
      omega⟩ (show ¬ (-1 ≤ ((j : ℕ) : ℤ) - (i : ℕ)) by omega)
  · intro h n p hp
    rw [← repr_matrixOf, h _ _ (by omega), map_zero, Finsupp.zero_apply]

omit [CharZero k] in
/-- Every matrix of sum zero on the diagonal. -/
theorem exists_matrixOf_eq {M : Matrix (Fin (m + 1)) (Fin (m + 1)) A} (hM : ∑ i, M i i = 0) :
    ∃ x, matrixOf k m A x = M := by
  choose ξ hξ using fun i j : Fin (m + 1) ↦ exists_tangentMatrix_eq (k := k)
    (M := Matrix.single i j 1 - if i = j then Matrix.single 0 0 1 else 0) (by
      split_ifs with h
      · subst h
        simp
      · simp [h])
  refine ⟨∑ i, ∑ j, M i j ⊗ₜ ξ i j, Matrix.ext fun a c ↦ ?_⟩
  have h (i j : Fin (m + 1)) : matrixOf k m A (M i j ⊗ₜ ξ i j) a c =
      (if i = a then if j = c then M i j else 0 else 0) -
        if i = j then M i j * algebraMap k A (Matrix.single 0 0 1 a c) else 0 := by
    rw [matrixOf_tmul, hξ, Matrix.sub_apply, map_sub, mul_sub, Matrix.single_apply]
    split_ifs <;> simp_all
  simp only [map_sum, Matrix.sum_apply, h, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.sum_mul, hM, zero_mul, sub_zero]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

theorem coefficient_simplePair (i : Fin m)
    (x : A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1))) :
    coefficient (specialLinearRootDecomposition k m) A (simplePair i) x =
      matrixOf k m A x i.succ i.castSucc := by
  refine (Module.Free.chooseBasis k A).repr.injective (Finsupp.ext fun n ↦ ?_)
  rw [repr_coefficient, repr_matrixOf, coord_eq, reflectionPerm_eq]
  rfl

variable (m) in
/-- The simple roots are numbered by the places below the diagonal. -/
def simpleEquiv : Fin m ≃ (specialLinearBase.{u} m).support :=
  .ofBijective (fun i ↦ ⟨simplePair i, simplePair_mem i⟩)
    ⟨fun _ _ h ↦ simplePair_injective (Subtype.ext_iff.1 h), fun p ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 p.2
      exact ⟨i, Subtype.ext hi⟩⟩

attribute [local instance] SplitOper.faithfullyFlat

variable (k m) in
/-- The ideal of the upper triangular matrices. -/
abbrev borelIdeal : Ideal (SpecialLinearFunctions k (m + 1)) :=
  (specialLinearRootDecomposition k m).borelIdeal (specialLinearBase m)

variable [IsAlgClosed k]

variable (k m A) in
/-- **The trivial torsor** of the special linear group, with its trivial reduction to the upper
triangular matrices. -/
def operStructure :
    OperStructure (torsor k A (SpecialLinearFunctions k (m + 1))) (borelIdeal k m) (Fin m) :=
  have := isDomain_specialLinearFunctions k m
  SplitOper.operStructure _ _ A
    ((specialLinearRootDecomposition k m).isReductive (specialLinearBase m)) (simpleEquiv m)

/-- **The opers on the trivial torsor** of the special linear group. -/
theorem exists_hOper_iff [Module.Invertible A (Derivation k A A)] (ℏ : k)
    (s : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1))) :
    (∃ O : HOper (torsor k A (SpecialLinearFunctions k (m + 1))) (borelIdeal k m) (Fin m) ℏ,
      O.toHConnection = connection ℏ s ∧ O.bBundle = operStructure k m A) ↔
    (∀ ξ (i j : Fin (m + 1)), (j : ℕ) + 1 < i → matrixOf k m A (s ξ) i j = 0) ∧
      ∀ i : Fin m, Function.Bijective fun ξ ↦ matrixOf k m A (s ξ) i.succ i.castSucc := by
  have := isDomain_specialLinearFunctions k m
  refine (SplitOper.exists_hOper_iff _ _ _ _ ℏ s).trans ?_
  simp only [mem_lower_iff]
  exact and_congr_right' (forall_congr' fun i ↦ by
    rw [funext fun ξ ↦ (coefficient_simplePair i (s ξ)).symm]
    rfl)

/-- **Opers in a coordinate**: the connection `ℏ d + M dt` is an oper exactly when `M` has nothing
below the first subdiagonal and units on it. -/
theorem exists_hOper_iff_isUnit [Module.Invertible A (Derivation k A A)] (ℏ : k)
    {d : Derivation k A A} (hd : Function.Bijective fun a : A ↦ a • d)
    (x : A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1))) :
    (∃ O : HOper (torsor k A (SpecialLinearFunctions k (m + 1))) (borelIdeal k m) (Fin m) ℏ,
      O.toHConnection = connection ℏ (formOf hd x) ∧ O.bBundle = operStructure k m A) ↔
    (∀ i j : Fin (m + 1), (j : ℕ) + 1 < i → matrixOf k m A x i j = 0) ∧
      ∀ i : Fin m, IsUnit (matrixOf k m A x i.succ i.castSucc) := by
  rw [exists_hOper_iff]
  refine and_congr ⟨fun h i j hij ↦ ?_, fun h ξ i j hij ↦ ?_⟩ (forall_congr' fun i ↦ ?_)
  · rw [← formOf_apply hd x]
    exact h d i j hij
  · change matrixOf k m A ((vectorEquiv hd).symm ξ • x) i j = 0
    rw [map_smul, Matrix.smul_apply, h i j hij, smul_zero]
  · refine (bijective_iff_isUnit hd (LinearMap.proj i.castSucc ∘ₗ LinearMap.proj i.succ ∘ₗ
      (Matrix.ofLinearEquiv A).symm.toLinearMap ∘ₗ matrixOf k m A ∘ₗ formOf hd x)).trans ?_
    change IsUnit (matrixOf k m A (formOf hd x d) _ _) ↔ _
    rw [formOf_apply]

section AffineLine

open Polynomial

/-- The connection `d + ∑ f_i dt` on the affine line is an oper. -/
theorem exists_oper_affineLine [Module.Invertible k[X] (Derivation k k[X] k[X])] :
    ∃ x, (∀ i j : Fin (m + 1), matrixOf k m k[X] x i j = if (i : ℕ) = j + 1 then 1 else 0) ∧
      ∃ O : Oper (torsor k k[X] (SpecialLinearFunctions k (m + 1))) (borelIdeal k m) (Fin m),
        O.toHConnection = connection 1 (formOf (bijective_smul_derivative k) x) := by
  obtain ⟨x, hx⟩ := exists_matrixOf_eq (k := k) (m := m) (A := k[X])
    (M := .of fun i j ↦ if (i : ℕ) = j + 1 then 1 else 0) (by simp)
  obtain ⟨O, hO, -⟩ := (exists_hOper_iff_isUnit 1 (bijective_smul_derivative k) x).2
    ⟨fun i j hij ↦ by rw [hx, Matrix.of_apply, if_neg (by omega)],
      fun i ↦ by rw [hx, Matrix.of_apply, if_pos (by simp)]; exact isUnit_one⟩
  exact ⟨x, fun i j ↦ by rw [hx, Matrix.of_apply], O, hO⟩

/-- The connection `d` on the affine line is not an oper for the trivial reduction. -/
theorem not_exists_oper_zero [Module.Invertible k[X] (Derivation k k[X] k[X])] (hm : m ≠ 0) :
    ¬ ∃ O : Oper (torsor k k[X] (SpecialLinearFunctions k (m + 1))) (borelIdeal k m) (Fin m),
      O.toHConnection = connection 1 0 ∧ O.bBundle = operStructure k m k[X] := by
  rw [exists_hOper_iff]
  rintro ⟨-, h⟩
  obtain ⟨ξ, hξ⟩ := (h ⟨0, Nat.pos_of_ne_zero hm⟩).2 1
  simp at hξ

end AffineLine

end ComplementaryLemmas.SpecialLinearOper
