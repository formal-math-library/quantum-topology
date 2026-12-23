/-
The torsion of the cone of a map of twisted complexes that fixes a flag.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Subdivision

/-!
# Torsion and flags

When the blocks of two twisted complexes and of a map between them become upper triangular, with
scalar diagonals, after changes of bases of determinant one, the torsion of the cone is a power of
that of the scalars, up to a sign that only depends on the index types.  So it is the same for all
coefficients with the same diagonals.

## Main results

* `SpineCalculus.exists_matTorsion_coneMat_eq_pow_of_flag`
-/

noncomputable section

open Matrix

namespace SpineCalculus

open SpineCalculus.Torsion

/-- A block diagonal matrix times the matrix of the inverse blocks is the identity. -/
theorem simplexDiag_mul_inv {F : Type*} [Field F] {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (G : α → Matrix (Fin r) (Fin r) F) (hG : ∀ a, IsUnit (G a).det) :
    simplexDiag G * simplexDiag (fun a => (G a)⁻¹) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  show blockAt (simplexDiag G * simplexDiag fun a => (G a)⁻¹) a b i j = _
  rw [blockAt_simplexDiag_mul, blockAt_simplexDiag]
  by_cases h : a = b
  · subst h
    simp [mul_nonsing_inv _ (hG a), Matrix.one_apply]
  · simp [h]

variable {F : Type} [Field F] {r : ℕ}

/-- The blocks of `M` are upper triangular after the changes of bases `G`, `G'`, with the
diagonals given by `N`. -/
def IsFlagBlock {α α' : Type} (G : α → Matrix (Fin r) (Fin r) F)
    (G' : α' → Matrix (Fin r) (Fin r) F) (M : Matrix (α × Fin r) (α' × Fin r) F)
    (N : Matrix α α' F) : Prop :=
  ∀ a b i j, j ≤ i → ((G a)⁻¹ * blockAt M a b * G' b) i j = if i = j then N a b else 0

/-- A changed block matrix that is upper triangular with scalar diagonal, entry by entry. -/
theorem IsFlagBlock.apply {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    {G : α → Matrix (Fin r) (Fin r) F} {G' : α' → Matrix (Fin r) (Fin r) F}
    {M : Matrix (α × Fin r) (α' × Fin r) F} {N : Matrix α α' F} (h : IsFlagBlock G G' M N)
    (p : α × Fin r) (q : α' × Fin r) (hpq : q.2 ≤ p.2) :
    (simplexDiag (fun a => (G a)⁻¹) * M * simplexDiag G') p q =
      if p.2 = q.2 then N p.1 q.1 else 0 := by
  show blockAt (simplexDiag (fun a => (G a)⁻¹) * M * simplexDiag G') p.1 q.1 p.2 q.2 = _
  rw [blockAt_mul_simplexDiag, blockAt_simplexDiag_mul]
  exact h _ _ _ _ hpq

/-- **Flags.**  The torsion of the cone of a map that is upper triangular in flags, with scalar
diagonal, is the power of that of the diagonal, up to a sign that only depends on the index
types. -/
theorem exists_matTorsion_coneMat_eq_pow_of_flag {α α' : ℕ → Type} [∀ n, Fintype (α n)]
    [∀ n, Fintype (α' n)] [∀ n, DecidableEq (α n)] [∀ n, DecidableEq (α' n)] {m : ℕ}
    (hα : ∀ i, m < i → IsEmpty (α i)) (hα' : ∀ i, m < i → IsEmpty (α' i)) :
    ∃ s : ℤˣ, ∀ (G : ∀ n, α n → Matrix (Fin r) (Fin r) F)
      (G' : ∀ n, α' n → Matrix (Fin r) (Fin r) F),
      (∀ n a, (G n a).det = 1) → (∀ n a, (G' n a).det = 1) →
      ∀ (M : ∀ n, Matrix (α n × Fin r) (α (n + 1) × Fin r) F)
        (M' : ∀ n, Matrix (α' n × Fin r) (α' (n + 1) × Fin r) F)
        (f : ∀ n, Matrix (α n × Fin r) (α' n × Fin r) F)
        (N : ∀ n, Matrix (α n) (α (n + 1)) F) (N' : ∀ n, Matrix (α' n) (α' (n + 1)) F)
        (g : ∀ n, Matrix (α n) (α' n) F),
      (∀ n, M n * M (n + 1) = 0) → (∀ n, M' n * M' (n + 1) = 0) →
      (∀ n, M n * f (n + 1) = f n * M' n) →
      (∀ n, IsFlagBlock (G n) (G (n + 1)) (M n) (N n)) →
      (∀ n, IsFlagBlock (G' n) (G' (n + 1)) (M' n) (N' n)) →
      (∀ n, IsFlagBlock (G n) (G' n) (f n) (g n)) →
      matTorsion (coneMat N N' g) ≠ 0 →
      matTorsion (coneMat M M' f) = ((s : ℤ) : F) * matTorsion (coneMat N N' g) ^ r := by
  have hp : ∀ {β : ℕ → Type}, (∀ i, m < i → IsEmpty (β i)) →
      ∀ i, m < i → IsEmpty (β i × Fin r) := fun h i hi => ⟨fun x => (h i hi).elim x.1⟩
  let b : ∀ n, α n × Fin r → ℕ := fun _ x => x.2
  let b' : ∀ n, α' n × Fin r → ℕ := fun _ x => x.2
  have hsub : ∀ {β : ℕ → Type} (l : Fin r), (∀ i, m < i → IsEmpty (β i)) →
      ∀ i, m < i → IsEmpty {x : β i × Fin r // (x.2 : ℕ) = l} := fun l h i hi =>
    ⟨fun x => (h i hi).elim x.1.1⟩
  let e : ∀ (l : Fin r) (β : Type), β ≃ {x : β × Fin r // (x.2 : ℕ) = l} := fun l β =>
    { toFun := fun a => ⟨(a, l), rfl⟩
      invFun := fun x => x.1.1
      left_inv := fun a => rfl
      right_inv := fun x => Subtype.ext (Prod.ext rfl (Fin.ext x.2.symm)) }
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_blockTriangular (F := F) (m := m) r b b'
    (fun n x => x.2.isLt) (fun n x => x.2.isLt) (hp hα) (hp hα')
  have ht : ∀ l : Fin r, ∃ t : ℤˣ, ∀ (M : ∀ n, Matrix (α n × Fin r) (α (n + 1) × Fin r) F)
      (M' : ∀ n, Matrix (α' n × Fin r) (α' (n + 1) × Fin r) F)
      (f : ∀ n, Matrix (α n × Fin r) (α' n × Fin r) F),
      matTorsion (coneMat
        (fun n => (diagBlock b b l (p := fun n => n + 1) M n).submatrix (e l _) (e l _))
        (fun n => (diagBlock b' b' l (p := fun n => n + 1) M' n).submatrix (e l _) (e l _))
        (fun n => (diagBlock b b' l (p := id) f n).submatrix (e l _) (e l _))) =
      ((t : ℤ) : F) * matTorsion (coneMat (diagBlock b b l (p := fun n => n + 1) M)
        (diagBlock b' b' l (p := fun n => n + 1) M') (diagBlock b b' l (p := id) f)) := fun l => by
    obtain ⟨t, ht⟩ := exists_matTorsion_coneMat_submatrix (F := F) (fun n => e l (α n))
      (fun n => e l (α' n)) (hsub l hα) (hsub l hα')
    exact ⟨t, fun M M' f => ht _ _ _⟩
  choose t ht using ht
  refine ⟨s * ∏ l, t l, fun G G' hG hG' M M' f N N' g hM hM' hf tM tM' tf hne => ?_⟩
  have hu : ∀ n a, IsUnit (G n a).det := fun n a => by rw [hG]; exact isUnit_one
  have hu' : ∀ n a, IsUnit (G' n a).det := fun n a => by rw [hG']; exact isUnit_one
  -- the changed matrices
  let D : ∀ n, Matrix (α n × Fin r) (α n × Fin r) F := fun n => simplexDiag (G n)
  let D' : ∀ n, Matrix (α' n × Fin r) (α' n × Fin r) F := fun n => simplexDiag (G' n)
  let E : ∀ n, Matrix (α n × Fin r) (α n × Fin r) F := fun n => simplexDiag fun a => (G n a)⁻¹
  let E' : ∀ n, Matrix (α' n × Fin r) (α' n × Fin r) F := fun n =>
    simplexDiag fun a => (G' n a)⁻¹
  have hDE : ∀ n, D n * E n = 1 := fun n => simplexDiag_mul_inv _ (hu n)
  have hDE' : ∀ n, D' n * E' n = 1 := fun n => simplexDiag_mul_inv _ (hu' n)
  let M₂ := fun n => E n * M n * D (n + 1)
  let M'₂ := fun n => E' n * M' n * D' (n + 1)
  let f₂ := fun n => E n * f n * D' n
  have hdet : ∀ n, (D n).det = 1 := fun n => by simp [D, det_simplexDiag, hG]
  have hdet' : ∀ n, (D' n).det = 1 := fun n => by simp [D', det_simplexDiag, hG']
  have hconj := matTorsion_coneMat_conj (M := M) (M' := M') (f := f) (M₂ := M₂) (M'₂ := M'₂)
    (f₂ := f₂) (D := D) (D' := D') (fun n => by rw [hdet]; exact isUnit_one)
    (fun n => by rw [hdet']; exact isUnit_one)
    (fun n => by simp only [M₂, ← Matrix.mul_assoc, hDE, Matrix.one_mul])
    (fun n => by simp only [M'₂, ← Matrix.mul_assoc, hDE', Matrix.one_mul])
    (fun n => by simp only [f₂, ← Matrix.mul_assoc, hDE, Matrix.one_mul]) (hp hα) (hp hα')
  simp only [hdet, hdet', _root_.one_zpow, Finset.prod_const_one, one_mul] at hconj
  -- the diagonal blocks
  have hblock : ∀ l : Fin r, matTorsion (coneMat (diagBlock b b l (p := fun n => n + 1) M₂)
      (diagBlock b' b' l (p := fun n => n + 1) M'₂) (diagBlock b b' l (p := id) f₂)) =
      ((t l : ℤ) : F) * matTorsion (coneMat N N' g) := fun l => by
    refine eq_intUnit_cast_mul (Eq.trans ?_ (ht l M₂ M'₂ f₂))
    congr 2 <;> funext n <;> ext a c
    · exact (((tM n).apply (a, l) (c, l) le_rfl).trans (if_pos rfl)).symm
    · exact (((tM' n).apply (a, l) (c, l) le_rfl).trans (if_pos rfl)).symm
    · exact (((tf n).apply (a, l) (c, l) le_rfl).trans (if_pos rfl)).symm
  have hM₂ : ∀ n, M₂ n * M₂ (n + 1) = 0 := fun n => by
    show E n * M n * D (n + 1) * (E (n + 1) * M (n + 1) * D (n + 1 + 1)) = 0
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (E n * M n), hDE, Matrix.mul_one, Matrix.mul_assoc (E n), hM,
      Matrix.mul_zero, Matrix.zero_mul]
  have hM'₂ : ∀ n, M'₂ n * M'₂ (n + 1) = 0 := fun n => by
    show E' n * M' n * D' (n + 1) * (E' (n + 1) * M' (n + 1) * D' (n + 1 + 1)) = 0
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (E' n * M' n), hDE', Matrix.mul_one, Matrix.mul_assoc (E' n), hM',
      Matrix.mul_zero, Matrix.zero_mul]
  have hf₂ : ∀ n, M₂ n * f₂ (n + 1) = f₂ n * M'₂ n := fun n => by
    show E n * M n * D (n + 1) * (E (n + 1) * f (n + 1) * D' (n + 1)) =
      E n * f n * D' n * (E' n * M' n * D' (n + 1))
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (E n * M n), hDE, Matrix.mul_one, Matrix.mul_assoc (E n * f n), hDE',
      Matrix.mul_one, Matrix.mul_assoc (E n), hf, ← Matrix.mul_assoc (E n)]
  have low : ∀ {β β' : Type} [Fintype β] [Fintype β'] [DecidableEq β] [DecidableEq β']
      {H : β → Matrix (Fin r) (Fin r) F} {H' : β' → Matrix (Fin r) (Fin r) F}
      {P : Matrix (β × Fin r) (β' × Fin r) F} {Q : Matrix β β' F}, IsFlagBlock H H' P Q →
      ∀ x y, (y.2 : ℕ) < x.2 → (simplexDiag (fun a => (H a)⁻¹) * P * simplexDiag H') x y = 0 :=
    fun h x y hxy => (h.apply x y (Fin.le_def.2 hxy.le)).trans
      (if_neg fun e => hxy.ne' (congrArg Fin.val e))
  have hb : ∀ j < r, matTorsion (coneMat (diagBlock b b j (p := fun n => n + 1) M₂)
      (diagBlock b' b' j (p := fun n => n + 1) M'₂) (diagBlock b b' j (p := id) f₂)) ≠ 0 :=
    fun j hj => by
      rw [hblock ⟨j, hj⟩]
      exact mul_ne_zero (intUnit_cast_ne_zero _) hne
  rw [← hconj, hs M₂ M'₂ f₂ hM₂ hM'₂ hf₂ (fun n => low (tM n)) (fun n => low (tM' n))
    (fun n => low (tf n)) hb, ← Fin.prod_univ_eq_prod_range,
    Finset.prod_congr rfl fun l _ => hblock l, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, intUnit_cast_mul, Units.coe_prod, Int.cast_prod, mul_assoc]

end SpineCalculus

end
