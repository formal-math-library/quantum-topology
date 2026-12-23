/-
The translations of the theory of a weighted algebra with translation ghosts are null homotopic.
-/
import Canon.Lemmas.FieldTheory.BV.PairPropagator
import Canon.Lemmas.FieldTheory.BV.Translation.Action
import Canon.Lemmas.FieldTheory.BV.Translation.Constant
import Canon.Lemmas.FieldTheory.BV.Translation.Homotopy
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Theory
import Canon.Lemmas.FieldTheory.WeightedAlgebra.TranslationGhosts

/-!
# Inner translations

In the theory of a weighted algebra with translation ghosts the bracket with a constant and the
commutator with a derivation give the derivative along an axis.

## Main definitions

* `BVTheory.WeightedAlgebra.TranslationGhosts.field`: the vector fields that give the translations.

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.compositeFamily_field`: their commutators with the
  brackets.
* `BVTheory.WeightedAlgebra.TranslationGhosts.exists_translationAction`: the translations act on the
  observables, trivially up to homotopy.
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential

noncomputable section

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} {A : WeightedAlgebra (n + 1)}

namespace TranslationGhosts

variable (G : A.TranslationGhosts)

/-- Minus the derivations, as matrices. -/
def matrix (i : Fin (n + 1)) : Matrix (Fin A.size) (Fin A.size) ℝ := .of fun a b => -G.der i b a

/-- The vector fields whose commutators with the brackets are the translations, up to sign. -/
def field (i : Fin (n + 1)) : (k : ℕ) → MultiOp A.fields k :=
  affineField (fun _ a => -G.ghost i a) (matrixOp (G.matrix i))

theorem isFieldOperator_matrix (i : Fin (n + 1)) :
    IsFieldOperator (-1) (matrixOp (G.matrix i) : FieldOp A.fields) :=
  isFieldOperator_matrixOp fun a b hab => by
    by_contra h
    have := G.degree_der i b a fun h0 => h (by simp [matrix, h0])
    exact hab (by omega)

theorem ghost_eq_zero (i : Fin (n + 1)) {a : Fin A.size} (ha : A.degree a - 1 ≠ -1) :
    -G.ghost i a = 0 := by
  by_contra h
  have := G.degree_ghost i a fun h0 => h (by rw [h0, neg_zero])
  exact ha (by omega)

/-- They are local vector fields of degree `-1`. -/
theorem isLocalVectorField_field (i : Fin (n + 1)) : IsLocalVectorField (-1) (G.field i) :=
  isLocalVectorField_affineField contMDiff_const (fun _ _ h => G.ghost_eq_zero i h)
    (projectField_euclideanBundle _ _) (G.isFieldOperator_matrix i)

/-- The linear parts vanish on the constant ghosts. -/
theorem matrix_mulVec_ghost (i j : Fin (n + 1)) : (G.matrix i *ᵥ fun a => -G.ghost j a) = 0 := by
  funext a
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (G.der_ghost j i a)
  show -G.der i b a * -G.ghost j b = G.ghost j b * G.der i b a
  ring

/-- The linear parts anticommute. -/
theorem matrix_mul_matrix (i j : Fin (n + 1)) :
    G.matrix i * G.matrix j + G.matrix j * G.matrix i = 0 := by
  ext a b
  show ∑ e, G.matrix i a e * G.matrix j e b + ∑ e, G.matrix j a e * G.matrix i e b = 0
  rw [← G.der_der j i b a]
  refine congrArg₂ _ (Finset.sum_congr rfl fun e _ => ?_) (Finset.sum_congr rfl fun e _ => ?_)
  · show -G.der i e a * -G.der j b e = G.der j b e * G.der i e a
    ring
  · show -G.der j e a * -G.der i b e = G.der i b e * G.der j e a
    ring

/-- The vector fields commute with one another. -/
theorem compositeFamily_field_field (i j : Fin (n + 1)) (k : ℕ) (s : Kernel A.fields k) :
    compositeFamily (G.field i) (G.field j) k s + compositeFamily (G.field j) (G.field i) k s =
      0 := by
  have h : ∀ i j, compositeFamily (G.field i) (G.field j) k s =
      matrixOp (E := A.fields) (G.matrix i) (G.field j k s) :=
    fun i j => compositeFamily_affineField k s
  rw [h, h]
  rcases k with _ | k
  · have h0 : ∀ i j, matrixOp (E := A.fields) (G.matrix i) (G.field j 0 s) = 0 := fun i j => by
      funext x
      show G.matrix i *ᵥ (s Fin.elim0 Fin.elim0 • (fun a => -G.ghost j a) + 0) = 0
      rw [add_zero, Matrix.mulVec_smul, matrix_mulVec_ghost, smul_zero]
    rw [h0, h0, add_zero]
  clear h
  obtain ⟨l, hl⟩ : ∃ l, k + 1 = 1 + l := ⟨k, Nat.add_comm k 1⟩
  revert s
  rw [hl]
  intro s
  rw [field, field, affineField_one_add, affineField_one_add]
  rcases l with _ | l
  · funext x
    show G.matrix i *ᵥ G.matrix j *ᵥ (fun c => s (fun _ => x) fun _ => c) +
      G.matrix j *ᵥ G.matrix i *ᵥ (fun c => s (fun _ => x) fun _ => c) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, matrix_mul_matrix,
      Matrix.zero_mulVec]
  · rw [linearInsertion_of_ne _ (by omega), linearInsertion_of_ne _ (by omega)]
    exact (congrArg₂ _ (matrixOp_zero _) (matrixOp_zero _)).trans (add_zero 0)

/-- **The linear bracket and the vector fields**: the commutator of the linear parts, and the
bracket with the constant ghost. -/
theorem matrix_linearConst (i j : Fin (n + 1)) (a c : Fin A.size) :
    ∑ b, (G.matrix i a b * A.linearConst j c b + A.linearConst j b a * G.matrix i b c) +
      (if j = 0 then ∑ b, A.parity b * A.mul b c a * -(A.weight b * -G.ghost i b) else 0) =
        -if i = j ∧ a = c then 1 else 0 := by
  have h1 : ∑ b, G.matrix i a b * A.linearConst j c b =
      -(∑ g, A.gen j g * ∑ e, G.der i g e * A.mul e c a) +
        ∑ g, A.gen j g * ∑ e, G.der i c e * A.mul g e a := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    calc _ = ∑ b, ∑ g, -(A.gen j g * (A.mul g c b * G.der i b a)) :=
          Finset.sum_congr rfl fun b _ => by
            rw [linearConst, Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ => by simp only [matrix, Matrix.of_apply]; ring
      _ = ∑ g, -(A.gen j g * ∑ b, A.mul g c b * G.der i b a) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => by rw [Finset.sum_neg_distrib, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun g _ => by
          rw [G.der_mul]
          by_cases hg : A.gen j g = 0
          · simp [hg]
          · rw [parity, A.degree_gen j g hg]
            ring
  have h2 : ∑ b, A.linearConst j b a * G.matrix i b c =
      -∑ g, A.gen j g * ∑ e, G.der i c e * A.mul g e a := by
    simp only [linearConst, matrix, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => by ring
  have h3 : ∑ b, A.parity b * A.mul b c a * -(A.weight b * -G.ghost i b) =
      -∑ b, G.ghost i b * A.mul b c a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : G.ghost i b = 0
    · simp [hb]
    · rw [parity, G.degree_ghost i b hb, G.weight_ghost i b hb]
      ring
  have h4 : ∑ g, A.gen j g * ∑ e, G.der i g e * A.mul e c a =
      ∑ e, (∑ g, A.gen j g * G.der i g e) * A.mul e c a := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => by ring
  have h5 : ∑ e, (if i = j then A.one e else 0) * A.mul e c a =
      if i = j ∧ a = c then 1 else 0 := by
    by_cases hij : i = j
    · simp [hij, A.one_mul]
    · simp [hij]
  rw [Finset.sum_add_distrib, h1, h2, h3, h4, ← h5]
  simp only [← G.ghost_add_der i j, add_mul, Finset.sum_add_distrib]
  by_cases hj : j = 0
  · simp only [hj, if_true]
    ring
  · simp [hj]

/-- **The linear parts are derivations** of the product with its signs. -/
theorem matrix_mul (i : Fin (n + 1)) (a b c : Fin A.size) :
    ∑ d, G.matrix i a d * (A.parity b * A.mul b c d) +
        ∑ e, A.parity e * A.mul e c a * G.matrix i e b -
      (-1) ^ ((A.degree b - 1) * (A.degree c - 1)) *
        ∑ e, A.parity e * A.mul e b a * G.matrix i e c = 0 := by
  have h1 : ∑ d, G.matrix i a d * (A.parity b * A.mul b c d) =
      -(A.parity b * ∑ e, A.mul b c e * G.der i e a) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by simp only [matrix, Matrix.of_apply]; ring
  have h2 : ∑ e, A.parity e * A.mul e c a * G.matrix i e b =
      A.parity b * ∑ e, G.der i b e * A.mul e c a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [matrix, Matrix.of_apply, parity]
    by_cases he : G.der i b e = 0
    · simp [he]
    · rw [← G.degree_der i b e he, zpow_add₀ (by norm_num)]
      ring
  have h3 : (-1 : ℝ) ^ ((A.degree b - 1) * (A.degree c - 1)) *
      ∑ e, A.parity e * A.mul e b a * G.matrix i e c = -∑ e, G.der i c e * A.mul b e a := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [matrix, Matrix.of_apply, parity]
    by_cases he : G.der i c e = 0
    · simp [he]
    · have hs : (-1 : ℝ) ^ ((A.degree b - 1) * (A.degree c - 1)) *
          ((-1) ^ A.degree e * (-1) ^ (A.degree b * A.degree e)) = 1 := by
        rw [← G.degree_der i c e he, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        exact Even.neg_one_zpow ⟨A.degree b * A.degree e, by ring⟩
      rw [A.mul_swap b e a]
      linear_combination (-G.der i c e * A.mul b e a) * hs
  have hp : A.parity b * A.parity b = 1 := by
    rw [parity, ← zpow_add₀ (by norm_num)]
    exact Even.neg_one_zpow ⟨_, rfl⟩
  rw [h1, h2, h3, G.der_mul]
  linear_combination (-∑ e, G.der i c e * A.mul b e a) * hp

/-- The commutator with one argument. -/
theorem commutator_one (i : Fin (n + 1)) {s : Kernel A.fields 1} (hs : IsSmoothKernel s)
    (x : Rn (n + 1)) (a : Fin A.size) :
    matrixOp (E := A.fields) (G.matrix i) (A.bracket 1 s) x a +
      (A.bracket 2 (insertField (fun _ a => -G.ghost i a) s) x a +
        A.bracket 1 (applyFirst (l := 0) (linearInsertion (matrixOp (G.matrix i)) 1) s) x a) =
      -slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1) s (fun _ => x) fun _ => a := by
  have hs' := isSmoothKernel_iff_contDiff.1 hs
  let D : Fin (n + 1) → Fin A.size → ℝ := fun j c =>
    slotDeriv (E := A.fields) 0 (EuclideanSpace.single j 1) s (fun _ => x) fun _ => c
  have h1 : matrixOp (E := A.fields) (G.matrix i) (A.bracket 1 s) x a =
      ∑ b, G.matrix i a b * ∑ j, ∑ c, A.linearConst j c b * D j c := rfl
  have h2 : A.bracket 2 (insertField (fun _ a => -G.ghost i a) s) x a =
      ∑ b, ∑ c, A.parity b * A.mul b c a * -(A.weight b * (-G.ghost i b * D 0 c)) := by
    obtain ⟨h0, h1⟩ := slotDeriv_insertField (E := A.fields) (fun a => -G.ghost i a)
      (firstVector n) hs'
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    have h0' : slotDeriv (E := A.fields) (0 : Fin 2) (firstVector n)
      (insertField (fun _ a => -G.ghost i a) s) (fun _ => x) ![b, c] = 0 :=
      congrFun (congrFun h0 _) _
    have h1' : slotDeriv (E := A.fields) (1 : Fin 2) (firstVector n)
      (insertField (fun _ a => -G.ghost i a) s) (fun _ => x) ![b, c] = -G.ghost i b * D 0 c := by
      refine (congrFun (congrFun (h1 0) _) _).trans ?_
      exact congrArg (fun α => -G.ghost i b * slotDeriv (E := A.fields) 0 (firstVector n) s
        (fun _ => x) α) (funext fun j => by rw [Subsingleton.elim j 0]; rfl)
    rw [h0', h1', mul_zero, zero_sub]
  have h3 : A.bracket 1 (applyFirst (l := 0) (linearInsertion (matrixOp (G.matrix i)) 1) s) x a =
      ∑ j, ∑ b, A.linearConst j b a * ∑ c, G.matrix i b c * D j c := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine (slotDeriv_applyFirst_matrixOp (l := 0) (G.matrix i) 0 _ hs' _ _).trans ?_
    exact Finset.sum_congr rfl fun c _ => congrArg (fun α => G.matrix i b c *
      slotDeriv (E := A.fields) 0 (EuclideanSpace.single j 1) s (fun _ => x) α)
        (Fin.append_right_nil _ _ rfl)
  have h4 : ∑ b, ∑ c, A.parity b * A.mul b c a * -(A.weight b * (-G.ghost i b * D 0 c)) =
      ∑ j, ∑ c, (if j = 0 then ∑ b, A.parity b * A.mul b c a * -(A.weight b * -G.ghost i b)
        else 0) * D j c := by
    rw [Finset.sum_comm, Finset.sum_eq_single (0 : Fin (n + 1)) (fun j _ hj => by simp [hj])
      fun h => absurd (Finset.mem_univ _) h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h5 : ∑ b, G.matrix i a b * ∑ j, ∑ c, A.linearConst j c b * D j c =
      ∑ j, ∑ c, (∑ b, G.matrix i a b * A.linearConst j c b) * D j c := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  have h6 : ∑ j, ∑ b, A.linearConst j b a * ∑ c, G.matrix i b c * D j c =
      ∑ j, ∑ c, (∑ b, A.linearConst j b a * G.matrix i b c) * D j c := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, h3, h4, h5, h6]
  simp only [← Finset.sum_add_distrib, ← add_mul]
  calc _ = ∑ j, ∑ c, (-if i = j ∧ a = c then 1 else 0) * D j c := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
        rw [← G.matrix_linearConst i j a c, Finset.sum_add_distrib]
        ring
    _ = -D i a := by simp [ite_and]

/-- The bracket of two factors after the linear part in the first place. -/
theorem bracket_two_applyFirst (i : Fin (n + 1)) {s : Kernel A.fields 2} (hs : IsSmoothKernel s)
    (x : Rn (n + 1)) (a : Fin A.size) :
    A.bracket 2 (applyFirst (l := 1) (linearInsertion (matrixOp (G.matrix i)) 1) s) x a =
      ∑ b, ∑ c, (∑ e, A.parity e * A.mul e c a * G.matrix i e b) *
        (A.weight c * slotDeriv (E := A.fields) 0 (firstVector n) s (fun _ => x) ![b, c] -
          A.weight b * slotDeriv (E := A.fields) 1 (firstVector n) s (fun _ => x) ![b, c]) := by
  have hw : ∀ e b, G.matrix i e b * A.weight e = G.matrix i e b * A.weight b := fun e b => by
    by_cases h : G.der i b e = 0
    · simp [matrix, h]
    · rw [G.weight_der i b e h]
  have h : ∀ (j : Fin 2) e c, slotDeriv (E := A.fields) j (firstVector n)
      (applyFirst (l := 1) (linearInsertion (matrixOp (G.matrix i)) 1) s) (fun _ => x) ![e, c] =
        ∑ b, G.matrix i e b *
          slotDeriv (E := A.fields) j (firstVector n) s (fun _ => x) ![b, c] := fun j e c => by
    refine (slotDeriv_applyFirst_matrixOp (l := 1) (G.matrix i) j _
      (isSmoothKernel_iff_contDiff.1 hs) _ _).trans ?_
    exact Finset.sum_congr rfl fun b _ => congrArg (fun α => G.matrix i e b *
      slotDeriv (E := A.fields) j (firstVector n) s (fun _ => x) α) (by
        funext j; fin_cases j <;> rfl)
  calc _ = ∑ e, ∑ c, ∑ b, A.parity e * A.mul e c a * G.matrix i e b *
        (A.weight c * slotDeriv (E := A.fields) 0 (firstVector n) s (fun _ => x) ![b, c] -
          A.weight b * slotDeriv (E := A.fields) 1 (firstVector n) s (fun _ => x) ![b, c]) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
        rw [h, h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by
          linear_combination (-(A.parity e * A.mul e c a) *
            slotDeriv (E := A.fields) 1 (firstVector n) s (fun _ => x) ![b, c]) * hw e b
    _ = _ := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          (Finset.sum_mul _ _ _).symm

/-- The commutator with two arguments. -/
theorem commutator_two (i : Fin (n + 1)) {s : Kernel A.fields 2} (hs : IsSmoothKernel s)
    (x : Rn (n + 1)) (a : Fin A.size) :
    matrixOp (E := A.fields) (G.matrix i) (A.bracket 2 s) x a +
      ∑ π ∈ shuffles 1 1, A.bracket 2 (applyFirst (l := 1)
        (linearInsertion (matrixOp (G.matrix i)) 1) (reindex π s)) x a = 0 := by
  let D : Fin A.size → Fin A.size → ℝ := fun b c =>
    A.weight c * slotDeriv (E := A.fields) 0 (firstVector n) s (fun _ => x) ![b, c] -
      A.weight b * slotDeriv (E := A.fields) 1 (firstVector n) s (fun _ => x) ![b, c]
  have h1 : matrixOp (E := A.fields) (G.matrix i) (A.bracket 2 s) x a =
      ∑ b, ∑ c, (∑ d, G.matrix i a d * (A.parity b * A.mul b c d)) * D b c := by
    refine (show _ = ∑ d, G.matrix i a d * ∑ b, ∑ c, A.parity b * A.mul b c d * D b c
      from rfl).trans ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring))
  have h2 : A.bracket 2 (applyFirst (l := 1) (linearInsertion (matrixOp (G.matrix i)) 1)
      (reindex (Equiv.swap 0 1) s)) x a =
        ∑ b, ∑ c, -((-1) ^ ((A.degree b - 1) * (A.degree c - 1)) *
          ∑ e, A.parity e * A.mul e b a * G.matrix i e c) * D b c := by
    rw [G.bracket_two_applyFirst i (hs.reindex _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [slotDeriv_reindex_swap _ _ (isSmoothKernel_iff_contDiff.1 hs),
      slotDeriv_reindex_swap _ _ (isSmoothKernel_iff_contDiff.1 hs), Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    show _ * (A.weight b * ((-1) ^ ((A.degree c - 1) * (A.degree b - 1)) * _) -
      A.weight c * ((-1) ^ ((A.degree c - 1) * (A.degree b - 1)) * _)) = _
    rw [mul_comm (A.degree c - 1)]
    ring
  rw [FreePair.shuffles_one_one, Finset.sum_pair (by decide), reindex_one,
    G.bracket_two_applyFirst i hs, h1, h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  linear_combination D b c * G.matrix_mul i a b c

/-- **The commutators of the vector fields with the brackets are the translations**, up to sign. -/
theorem compositeFamily_field (i : Fin (n + 1)) (k : ℕ) {s : Kernel A.fields k}
    (hs : IsSmoothKernel s) :
    compositeFamily (G.field i) A.theory.bracket k s +
        compositeFamily A.theory.bracket (G.field i) k s =
      -linearInsertion (partialDeriv i) k s := by
  have hQ := A.theory.isInsertion_bracket
  have h1 : compositeFamily (G.field i) A.theory.bracket k s =
      matrixOp (E := A.fields) (G.matrix i) (A.bracket k s) := compositeFamily_affineField k s
  have h2 : compositeFamily A.theory.bracket (G.field i) k s =
      A.theory.bracket (1 + k) (insertField (fun _ a => -G.ghost i a) s) +
        compositeFamily A.theory.bracket
          (linearInsertion (matrixOp (E := A.fields) (G.matrix i))) k s :=
    (compositeFamily_add hQ (isLocalVectorField_constantField contMDiff_const
      (fun _ _ h => G.ghost_eq_zero i h) (projectField_euclideanBundle _ _)).isInsertion
      (G.isFieldOperator_matrix i).isInsertion_linearInsertion k hs).trans
        (congrArg₂ _ (compositeFamily_constantField hQ k s) rfl)
  rw [h1, h2]
  rcases k with _ | k
  · rw [compositeFamily_linearInsertion_zero hQ, add_zero,
      show matrixOp (E := A.fields) (G.matrix i) (A.bracket 0 s) = 0 from matrixOp_zero _, zero_add]
    refine (funext fun x => funext fun a => ?_ :
      _ = (0 : Rn (n + 1) → Fin A.size → ℝ)).trans neg_zero.symm
    show ∑ j, ∑ b, A.linearConst j b a * slotDeriv (E := A.fields) (Fin.castAdd 0 0)
      (EuclideanSpace.single j 1) (insertField (fun _ a => -G.ghost i a) s) (fun _ => x)
        (fun _ => b) = 0
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ ?_
    exact congrFun (congrFun (slotDeriv_insertField (E := A.fields) (fun a => -G.ghost i a) _
      (isSmoothKernel_iff_contDiff.1 hs)).1 _) _
  obtain ⟨l, hl⟩ : ∃ l, k + 1 = 1 + l := ⟨k, Nat.add_comm k 1⟩
  clear h1 h2
  revert s
  rw [hl]
  intro s hs
  rw [compositeFamily_linearInsertion hQ]
  rcases l with _ | _ | l
  · rw [shuffles_zero_right, Finset.sum_singleton, reindex_one]
    funext x a
    refine (G.commutator_one i hs x a).trans (congrArg Neg.neg ?_)
    have h := congrFun (congrFun (applyFirst_partialDeriv (l := 0) i hs) fun _ => x) fun _ => a
    refine h.symm.trans (congrFun (congrFun (congrArg (linearInsertion (partialDeriv i) 1)
      (funext fun z => funext fun α => ?_)) x) a)
    rw [Fin.append_right_nil _ _ rfl, Fin.append_right_nil _ _ rfl]
    rfl
  · rw [linearInsertion_of_ne (partialDeriv i) (k := 1 + (0 + 1)) (by omega),
      show A.theory.bracket (1 + (1 + (0 + 1))) = 0 from rfl, Pi.zero_apply,
      zero_add (Finset.sum _ _)]
    funext x a
    rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    exact (G.commutator_two i hs x a).trans neg_zero.symm
  · rw [linearInsertion_of_ne (partialDeriv i) (k := 1 + (l + 1 + 1)) (by omega),
      A.bracket_eq_zero_of_le (by omega),
      show A.theory.bracket (1 + (l + 1 + 1)) = 0 from A.bracket_eq_zero_of_le (by omega),
      show A.theory.bracket (1 + (1 + (l + 1 + 1))) = 0 from A.bracket_eq_zero_of_le (by omega)]
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, neg_zero]
    exact matrixOp_zero _

end TranslationGhosts

/-- **The theory is invariant under translations.** -/
theorem isTranslationInvariant_theory (A : WeightedAlgebra (n + 1)) :
    A.theory.IsTranslationInvariant := by
  have h : ∀ {k : ℕ} (i : Fin k) (v x : Rn (n + 1)) (s : Kernel A.fields k) (y : Rn (n + 1)),
      slotDeriv i v (shiftKernel x s) (fun _ => y) = slotDeriv i v s fun _ => y + x :=
    fun {k} i v x s y => DFunLike.congr_fun (fderiv_comp_add_right (𝕜 := ℝ) (f := s)
      (x := fun _ => y) fun _ => x) (Pi.single i v : Fin k → Rn (n + 1))
  refine ⟨fun _ _ => rfl, fun k x s _ y => ?_⟩
  rcases k with _ | _ | _ | k
  · rfl
  · show A.bracket 1 (shiftKernel x s) y = A.bracket 1 s (y + x)
    simp only [bracket, h]
  · show A.bracket 2 (shiftKernel x s) y = A.bracket 2 s (y + x)
    simp only [bracket, h]
  · rfl

/-- The vector fields have constant coefficients, so they commute with translations. -/
theorem TranslationGhosts.field_shiftKernel (G : A.TranslationGhosts) (i : Fin (n + 1)) (k : ℕ)
    (x : Rn (n + 1)) (s : Kernel A.fields k) (y : Rn (n + 1)) :
    G.field i k (shiftKernel x s) y = G.field i k s (y + x) := by
  rcases k with _ | _ | k
  · refine congrArg (· + (0 : Fin A.size → ℝ)) (funext fun a => congrArg (· * -G.ghost i a) ?_)
    exact congrFun (congrArg s (Subsingleton.elim _ _)) _
  · rfl
  · rfl

/-- **The translations act smoothly on the observables, and the action is trivialised up to
homotopy** by invariant derivations, if constants and derivations of the algebra generate the
translations. -/
theorem TranslationGhosts.exists_translationAction (G : A.TranslationGhosts)
    {F : PrefactorizationAlgebra.{0} ℝ (Rn (n + 1))}
    {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet A.theory.bundle} (hF : A.theory.IsObservablesAlgebra F e) :
    ∃ (τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (Rn (n + 1))) s (e U p a)})
      (H : τ.TrivialisingHomotopy), ∀ i x U V (h : PrefactorizationAlgebra.translateOpens x U = V)
        p q (hp : p + -1 = q) (a : (F.obj U).X p),
          (H.η i).app V hp ((τ.translate h).f p a) = (τ.translate h).f q ((H.η i).app U hp a) := by
  obtain ⟨τ, h1, h2⟩ := A.isTranslationInvariant_theory.exists_translationAction hF
  obtain ⟨H, hH⟩ := A.theory.exists_trivialisingHomotopy hF (fun _ => rfl) τ
    (fun i U p a => h2 i U p p (add_zero p) a) G.isLocalVectorField_field
    (fun i j k s _ => G.compositeFamily_field_field i j k s)
    fun i k _ hs => G.compositeFamily_field i k hs
  refine ⟨τ, H, fun i x U V h p q hp a => hF.injective V q ?_⟩
  rw [hH, h1, h1, hH, coderivation_translateJet (G.isLocalVectorField_field i).isInsertion
    fun k x s _ => G.field_shiftKernel i k x s]

end BVTheory.WeightedAlgebra
