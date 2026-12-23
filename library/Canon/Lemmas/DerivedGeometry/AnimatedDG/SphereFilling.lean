import Canon.Lemmas.DerivedGeometry.AnimatedDG.MooreFilling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Filling spheres in simplicial abelian groups with vertex weights

Let `A` be a simplicial abelian group. Vertex weights on `A` are endomorphisms `w_k` of `A_n`,
one for each vertex `k`, that behave as multiplication by barycentric coordinates: they add up
to the identity, `d_k w_k = 0`, and they commute with faces after renumbering. Polynomial forms
on simplices, tensored with any module, are the example in view. In such a group every
compatible family of would-be faces is the family of faces of a simplex. With polynomial forms
this is the extension property: forms on the boundary of a simplex extend to the simplex.

* `DerivedGeometry.VertexWeights.exists_faces_eq`: every sphere has a filler.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable (A : SimplicialObject AddCommGrpCat.{u})

/-- Endomorphisms of the groups of simplices that behave as multiplication by the barycentric
coordinates. -/
structure VertexWeights where
  /-- The weight of a vertex. -/
  weight (n : ℕ) (k : Fin (n + 1)) : A _⦋n⦌ →+ A _⦋n⦌
  /-- The weights add up to the identity. -/
  sum_weight (n : ℕ) (x : A _⦋n⦌) : ∑ k, weight n k x = x
  /-- The weight of a vertex vanishes on the opposite face. -/
  δ_weight_self (n : ℕ) (j : Fin (n + 2)) (x : A _⦋n + 1⦌) :
    A.δ j (weight (n + 1) j x) = 0
  /-- The weights commute with the faces. -/
  δ_weight (n : ℕ) (j : Fin (n + 2)) (k : Fin (n + 1)) (x : A _⦋n + 1⦌) :
    A.δ j (weight (n + 1) (j.succAbove k) x) = weight n k (A.δ j x)

variable {A}

/-- Away from its two distinguished faces, a degeneracy of an element without faces has none. -/
lemma δ_σ_eq_zero {m : ℕ} {z : A _⦋m + 1⦌} (hz : ∀ l, A.δ l z = 0) (i : Fin (m + 2))
    (j : Fin (m + 3)) (h₁ : j ≠ i.castSucc) (h₂ : j ≠ i.succ) : A.δ j (A.σ i z) = 0 := by
  rcases lt_or_gt_of_ne h₁ with h | h
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin (m + 1), i'.succ = i :=
      ⟨i.pred (fun e => by subst e; exact absurd h (by simp)), Fin.succ_pred _ _⟩
    obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 2), j'.castSucc = j :=
      ⟨j.castPred (Fin.ne_last_of_lt h), Fin.castSucc_castPred _ _⟩
    have e : j' ≤ i'.castSucc := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h
      simp only [Fin.le_def, Fin.val_castSucc]
      omega
    refine (ConcreteCategory.congr_hom (A.δ_comp_σ_of_le e) z).trans ?_
    simp [hz]
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 2), j'.succ = j :=
      ⟨j.pred (Fin.ne_zero_of_lt h), Fin.succ_pred _ _⟩
    have hij : i.val < j'.val := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h
      have : j'.val ≠ i.val := fun e => h₂ (by rw [Fin.ext e])
      omega
    obtain ⟨i', rfl⟩ : ∃ i' : Fin (m + 1), i'.castSucc = i :=
      ⟨i.castPred (by intro e; subst e; have := j'.isLt; simp at hij; omega),
        Fin.castSucc_castPred _ _⟩
    refine (ConcreteCategory.congr_hom (A.δ_comp_σ_of_gt (i := j') (j := i') hij) z).trans ?_
    simp [hz]

/-- All faces of a simplex vanish; a vertex has no faces. -/
def HasNoFaces : ∀ {n : ℕ}, A _⦋n⦌ → Prop
  | 0, _ => True
  | m + 1, z => ∀ l : Fin (m + 2), A.δ l z = 0

/-- A degeneracy of an element without faces has at most two faces that do not vanish. -/
lemma HasNoFaces.δ_σ : ∀ {n : ℕ} {z : A _⦋n⦌}, HasNoFaces z →
    ∀ (i : Fin (n + 1)) (j : Fin (n + 2)), j ≠ i.castSucc → j ≠ i.succ → A.δ j (A.σ i z) = 0
  | 0, _, _, i, j, h₁, h₂ => by
    exfalso
    fin_cases i
    fin_cases j <;> simp at h₁ h₂
  | _ + 1, _, hz, i, j, h₁, h₂ => δ_σ_eq_zero hz i j h₁ h₂

/-- What is missing at the face `0` of a horn filler of a sphere has no faces. -/
lemma hasNoFaces_sub : ∀ {n : ℕ} {x : Fin (n + 2) → A _⦋n⦌}, IsSphere x → ∀ {y : A _⦋n + 1⦌},
    (∀ j, j ≠ 0 → A.δ j y = x j) → HasNoFaces (x 0 - A.δ 0 y)
  | 0, _, _, _, _ => trivial
  | m + 1, x, hx, y, hy => fun l => by
    have h₀ := hx 0 l (Fin.zero_le _)
    have h₂ := isSphere_faces y 0 l (Fin.zero_le _)
    rw [Fin.castSucc_zero] at h₀ h₂
    simp only at h₂
    rw [hy _ (Fin.succ_ne_zero l)] at h₂
    rw [map_sub, ← h₀, ← h₂, sub_self]

namespace VertexWeights

variable (W : VertexWeights A)

/-- The weight of all vertices after the vertex `i`. -/
def after {n : ℕ} (i : ℕ) (x : A _⦋n⦌) : A _⦋n⦌ :=
  ∑ k : Fin (n + 1), if i < k.val then W.weight n k x else 0

/-- The weight of all vertices from the vertex `i` on. -/
def from_ {n : ℕ} (i : ℕ) (x : A _⦋n⦌) : A _⦋n⦌ :=
  ∑ k : Fin (n + 1), if i ≤ k.val then W.weight n k x else 0

lemma from_zero {n : ℕ} (x : A _⦋n⦌) : W.from_ 0 x = x := by
  simp [from_, W.sum_weight]

lemma from_last {n : ℕ} (x : A _⦋n⦌) : W.from_ (n + 1) x = 0 :=
  Finset.sum_eq_zero fun k _ => if_neg (by have := k.isLt; omega)

lemma δ_after {n : ℕ} (j : Fin (n + 2)) (i : ℕ) (x : A _⦋n + 1⦌) :
    A.δ j (W.after i x) =
      ∑ k : Fin (n + 1), if i < (j.succAbove k).val then W.weight n k (A.δ j x) else 0 := by
  rw [after, Fin.sum_univ_succAbove _ j, map_add, map_sum]
  have h : A.δ j (if i < j.val then W.weight (n + 1) j x else 0) = 0 := by
    split <;> simp [W.δ_weight_self]
  rw [h, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp [W.δ_weight]

lemma δ_after_σ_castSucc {n : ℕ} (i : Fin (n + 1)) (z : A _⦋n⦌) :
    A.δ i.castSucc (W.after i.val (A.σ i z)) = W.from_ i.val z := by
  rw [δ_after, δ_σ_castSucc, from_]
  refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  rcases lt_or_ge k.castSucc i.castSucc with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.lt_def, Fin.val_castSucc] at h ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h ⊢
    omega

lemma δ_after_σ_succ {n : ℕ} (i : Fin (n + 1)) (z : A _⦋n⦌) :
    A.δ i.succ (W.after i.val (A.σ i z)) = W.from_ (i.val + 1) z := by
  rw [δ_after, δ_σ_succ, from_]
  refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  rcases lt_or_ge k.castSucc i.succ with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h ⊢
    omega

/-- The alternating sum of the weighted degeneracies of `z`. -/
def cap {n : ℕ} (z : A _⦋n⦌) : A _⦋n + 1⦌ :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • W.after i.val (A.σ i z)

/-- An element without faces is the face `0` of a simplex whose other faces vanish. -/
lemma δ_cap {n : ℕ} {z : A _⦋n⦌}
    (hz : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)), j ≠ i.castSucc → j ≠ i.succ →
      A.δ j (A.σ i z) = 0)
    (j : Fin (n + 2)) : A.δ j (W.cap z) = if j = 0 then z else 0 := by
  have term : ∀ i : Fin (n + 1), A.δ j (W.after i.val (A.σ i z)) =
      if j = i.castSucc then W.from_ i.val z
      else if j = i.succ then W.from_ (i.val + 1) z else 0 := by
    intro i
    split_ifs with h₁ h₂
    · rw [h₁, δ_after_σ_castSucc]
    · rw [h₂, δ_after_σ_succ]
    · rw [δ_after]
      simp [hz i j h₁ h₂]
  rw [cap, map_sum]
  simp only [map_zsmul, term]
  induction j using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_single_of_mem (0 : Fin (n + 1)) (Finset.mem_univ _)]
    · simp [from_zero]
    · intro i _ hi
      have h : (0 : Fin (n + 2)) ≠ i.castSucc := fun e => hi (Fin.ext (congrArg Fin.val e).symm)
      simp [(Fin.succ_ne_zero i).symm, h, zsmul_zero]
  | succ l =>
    rw [if_neg (Fin.succ_ne_zero l)]
    by_cases hl : l = Fin.last n
    · subst hl
      rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
      · simp [Fin.ext_iff, from_last, zsmul_zero]
      · intro i _ hi
        simp [Fin.ext_iff] at hi ⊢
        have := i.isLt
        simp [show n + 1 ≠ i.val by omega, Ne.symm hi, zsmul_zero]
    · have hlt : l.val < n := Fin.val_lt_last hl
      rw [Finset.sum_eq_add_of_mem l ⟨l.val + 1, by omega⟩ (Finset.mem_univ _)
        (Finset.mem_univ _) (by simp [Fin.ext_iff])]
      · simp [Fin.ext_iff, pow_succ]
      · intro i _ hi
        obtain ⟨h₁, h₂⟩ := hi
        simp only [ne_eq, Fin.ext_iff] at h₁ h₂
        simp [Fin.ext_iff, Ne.symm h₁, Ne.symm h₂, zsmul_zero]

include W in
/-- In a simplicial abelian group with vertex weights every sphere has a filler. -/
theorem exists_faces_eq {n : ℕ} {x : Fin (n + 2) → A _⦋n⦌} (hx : IsSphere x) :
    ∃ y : A _⦋n + 1⦌, ∀ j, A.δ j y = x j := by
  obtain ⟨y, hy⟩ := exists_horn_eq (hx.isHorn 0)
  refine ⟨y + W.cap (x 0 - A.δ 0 y), fun j => ?_⟩
  rw [map_add, W.δ_cap (hasNoFaces_sub hx hy).δ_σ j]
  split_ifs with h
  · subst h
    exact add_sub_cancel _ _
  · rw [hy j h, add_zero]

end VertexWeights

end DerivedGeometry
