import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.FinCases

/-!
# Filling horns in simplicial abelian groups

Moore's theorem on elements: in a simplicial abelian group a compatible family of faces with
one face missing is part of the faces of a simplex. A candidate is corrected one face at a
time by a degeneracy of the error, which keeps the faces that are already right.

* `DerivedGeometry.exists_horn_eq`: every horn has a filler.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {A : SimplicialObject AddCommGrpCat.{u}}

/-- A family of would-be faces of an `(n + 1)`-simplex is compatible if it satisfies the
simplicial identities between faces. -/
def IsSphere : ∀ {n : ℕ}, (Fin (n + 2) → A _⦋n⦌) → Prop
  | 0, _ => True
  | m + 1, x => ∀ i j : Fin (m + 2), i ≤ j → A.δ i (x j.succ) = A.δ j (x i.castSucc)

/-- The faces of a simplex form a sphere. -/
lemma isSphere_faces : ∀ {n : ℕ} (y : A _⦋n + 1⦌), IsSphere fun j => A.δ j y
  | 0, _ => trivial
  | _ + 1, y => fun _ _ h => ConcreteCategory.congr_hom (A.δ_comp_δ h) y

lemma δ_σ_castSucc {n : ℕ} (i : Fin (n + 1)) (z : A _⦋n⦌) :
    A.δ i.castSucc (A.σ i z) = z :=
  ConcreteCategory.congr_hom A.δ_comp_σ_self z

lemma δ_σ_succ {n : ℕ} (i : Fin (n + 1)) (z : A _⦋n⦌) : A.δ i.succ (A.σ i z) = z :=
  ConcreteCategory.congr_hom A.δ_comp_σ_succ z

/-- A family of would-be faces is compatible away from the index `k`. -/
def IsHorn : ∀ {n : ℕ}, Fin (n + 2) → (Fin (n + 2) → A _⦋n⦌) → Prop
  | 0, _, _ => True
  | m + 1, k, x => ∀ i j : Fin (m + 2), i ≤ j → j.succ ≠ k → i.castSucc ≠ k →
      A.δ i (x j.succ) = A.δ j (x i.castSucc)

/-- A sphere is a horn at every index. -/
lemma IsSphere.isHorn : ∀ {n : ℕ} {x : Fin (n + 2) → A _⦋n⦌}, IsSphere x →
    ∀ k, IsHorn k x
  | 0, _, _, _ => trivial
  | _ + 1, _, hx, _ => fun i j h _ _ => hx i j h

/-- Correcting the face `j` of a candidate filler by a degeneracy of the error keeps a face `i`
that is already right. -/
lemma δ_σ_residual : ∀ {n : ℕ} {k : Fin (n + 2)} {x : Fin (n + 2) → A _⦋n⦌}, IsHorn k x →
    ∀ {y : A _⦋n + 1⦌} {i j : Fin (n + 2)} (p : Fin (n + 1)), (j = p.castSucc ∨ j = p.succ) →
      i ≠ p.castSucc → i ≠ p.succ → i ≠ k → j ≠ k → A.δ i y = x i →
        A.δ i (A.σ p (x j - A.δ j y)) = 0
  | 0, _, _, _, _, i, _, p, _, h₁, h₂, _, _, _ => by
    exfalso
    fin_cases p
    fin_cases i <;> simp at h₁ h₂
  | m + 1, k, x, hx, y, i, j, p, hj, h₁, h₂, hik, hjk, hy => by
    have hjv : j.val = p.val ∨ j.val = p.val + 1 := by
      rcases hj with rfl | rfl <;> simp
    rcases lt_or_gt_of_ne h₁ with h | h
    · have hiv : i.val < p.val := h
      obtain ⟨a, rfl⟩ : ∃ a : Fin (m + 2), a.castSucc = i :=
        ⟨⟨i.val, by have := p.isLt; omega⟩, rfl⟩
      obtain ⟨b, rfl⟩ : ∃ b : Fin (m + 2), b.succ = j :=
        ⟨j.pred (fun e => by subst e; simp only [Fin.val_zero] at hjv; omega), Fin.succ_pred _ _⟩
      obtain ⟨q, rfl⟩ : ∃ q : Fin (m + 1), q.succ = p :=
        ⟨p.pred (fun e => by subst e; simp only [Fin.val_zero] at hiv; omega), Fin.succ_pred _ _⟩
      simp only [Fin.val_succ, Fin.val_castSucc] at hjv hiv
      have haq : a ≤ q.castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; omega
      have hab : a ≤ b := by simp only [Fin.le_def]; omega
      refine (ConcreteCategory.congr_hom (A.δ_comp_σ_of_le haq) _).trans ?_
      simp only [ConcreteCategory.comp_apply]
      have h₀ := hx a b hab hjk hik
      have h' := isSphere_faces y a b hab
      simp only at h'
      rw [hy] at h'
      rw [map_sub, h₀, h', sub_self, map_zero]
    · have hiv : p.val + 1 < i.val := by
        have h' : p.val < i.val := h
        have : i.val ≠ p.val + 1 := fun e => h₂ (Fin.ext (by rw [e, Fin.val_succ]))
        omega
      obtain ⟨b, rfl⟩ : ∃ b : Fin (m + 2), b.succ = i :=
        ⟨i.pred (fun e => by subst e; simp only [Fin.val_zero] at hiv; omega), Fin.succ_pred _ _⟩
      simp only [Fin.val_succ] at hiv
      obtain ⟨a, rfl⟩ : ∃ a : Fin (m + 2), a.castSucc = j :=
        ⟨⟨j.val, by have := b.isLt; omega⟩, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q : Fin (m + 1), q.castSucc = p :=
        ⟨⟨p.val, by have := b.isLt; omega⟩, rfl⟩
      simp only [Fin.val_castSucc] at hjv hiv
      have hqb : q.castSucc < b := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
      have hab : a ≤ b := by simp only [Fin.le_def]; omega
      refine (ConcreteCategory.congr_hom (A.δ_comp_σ_of_gt hqb) _).trans ?_
      simp only [ConcreteCategory.comp_apply]
      have h₀ := hx a b hab hik hjk
      have h' := isSphere_faces y a b hab
      simp only at h'
      rw [hy] at h'
      rw [map_sub, ← h₀, ← h', sub_self, map_zero]

/-- The faces above the missing one of a horn can be realised. -/
lemma exists_upper_faces_eq {n : ℕ} {k : Fin (n + 2)} {x : Fin (n + 2) → A _⦋n⦌}
    (hx : IsHorn k x) : ∃ y : A _⦋n + 1⦌, ∀ j, k < j → A.δ j y = x j := by
  suffices ∀ d m : ℕ, m + d = n + 2 → k.val < m →
      ∃ y : A _⦋n + 1⦌, ∀ j : Fin (n + 2), m ≤ j.val → A.δ j y = x j by
    obtain ⟨y, hy⟩ := this (n + 1 - k.val) (k.val + 1) (by omega) (by omega)
    exact ⟨y, fun j hj => hy j hj⟩
  intro d
  induction d with
  | zero => exact fun m hm _ => ⟨0, fun j hj => absurd j.isLt (by omega)⟩
  | succ d ih =>
    intro m hm hkm
    obtain ⟨y, hy⟩ := ih (m + 1) (by omega) (by omega)
    let p : Fin (n + 1) := ⟨m - 1, by omega⟩
    have hp : p.succ.val = m := by simp only [p, Fin.val_succ]; omega
    have hp' : p.castSucc.val < m := by simp only [p, Fin.val_castSucc]; omega
    refine ⟨y + A.σ p (x p.succ - A.δ p.succ y), fun j hj => ?_⟩
    rw [map_add]
    rcases eq_or_lt_of_le hj with e | e
    · obtain rfl : j = p.succ := Fin.ext (by omega)
      rw [δ_σ_succ, add_sub_cancel]
    · rw [δ_σ_residual hx p (Or.inr rfl) (fun h => by subst h; omega) (fun h => by subst h; omega)
        (fun h => by subst h; omega) (fun h => by have := congrArg Fin.val h; omega) (hy j e),
        add_zero, hy j e]

/-- In a simplicial abelian group every horn has a filler. -/
theorem exists_horn_eq {n : ℕ} {k : Fin (n + 2)} {x : Fin (n + 2) → A _⦋n⦌} (hx : IsHorn k x) :
    ∃ y : A _⦋n + 1⦌, ∀ j, j ≠ k → A.δ j y = x j := by
  suffices ∀ m : ℕ, m ≤ k.val →
      ∃ y : A _⦋n + 1⦌, ∀ j : Fin (n + 2), k < j ∨ j.val < m → A.δ j y = x j by
    obtain ⟨y, hy⟩ := this k.val le_rfl
    exact ⟨y, fun j hj => hy j ((lt_or_gt_of_ne hj).elim Or.inr Or.inl)⟩
  intro m
  induction m with
  | zero =>
    obtain ⟨y, hy⟩ := exists_upper_faces_eq hx
    exact fun _ => ⟨y, fun j hj => hy j (hj.resolve_right (Nat.not_lt_zero _))⟩
  | succ m ih =>
    intro hm
    obtain ⟨y, hy⟩ := ih (by omega)
    let p : Fin (n + 1) := ⟨m, by have := k.isLt; omega⟩
    have hp : p.castSucc.val = m := rfl
    have hp' : p.succ.val = m + 1 := rfl
    refine ⟨y + A.σ p (x p.castSucc - A.δ p.castSucc y), fun j hj => ?_⟩
    rw [map_add]
    by_cases e : j = p.castSucc
    · subst e
      rw [δ_σ_castSucc, add_sub_cancel]
    · have e' : j.val ≠ m := fun h => e (Fin.ext h)
      rw [Fin.lt_def] at hj
      have hy' : A.δ j y = x j := hy j (hj.imp id (fun h => by omega))
      rw [δ_σ_residual hx p (Or.inl rfl) e (fun h => by subst h; omega)
        (fun h => by subst h; omega) (fun h => by have := congrArg Fin.val h; omega) hy',
        add_zero, hy']

end DerivedGeometry
