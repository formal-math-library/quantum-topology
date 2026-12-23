/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Chambers
import Canon.Cluster.LogCanonical

/-!
# Seeds and their vectors under a renaming of the labels

The seeds of `Cluster.SkewSymmetrizableSeed.LabelledReachable` have labels `1, …, m`. Renamed to
the indices of the fixed data, each of them has vectors, and every family with vectors is one of
them.

## Main statements

* `Cluster.exists_isChamberVectors`;
* `Cluster.IsChamberVectors.exists_labelledReachable`.
-/

noncomputable section

open Matrix Finset

namespace Cluster

open SkewSymmetrizableSeed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {m : ℕ} {exF : Finset (Fin m)}
  (e : Fin m ≃ ι) (he : ∀ i, i ∈ exF ↔ e i ∈ ex)

/-- An exchange matrix with the labels renamed along `e`. -/
def renameMatrix (B : Matrix (Fin m) exF ℤ) : Matrix ι ex ℤ :=
  B.submatrix e.symm (Equiv.subtypeEquiv e he).symm

omit [Fintype ι] in
/-- Renaming commutes with the mutation. -/
theorem matrixMutation_renameMatrix (B : Matrix (Fin m) exF ℤ) (k : exF) :
    matrixMutation (fun j : ex => (j : ι)) (renameMatrix e he B) (Equiv.subtypeEquiv e he k) =
      renameMatrix e he (matrixMutation (fun j : exF => (j : Fin m)) B k) := by
  ext i j
  have h1 : j = Equiv.subtypeEquiv e he k ↔ (Equiv.subtypeEquiv e he).symm j = k :=
    (Equiv.subtypeEquiv e he).symm_apply_eq.symm
  have h2 : (Equiv.subtypeEquiv e he).symm (Equiv.subtypeEquiv e he k) = k :=
    Equiv.symm_apply_apply _ _
  have h3 : e.symm (Equiv.subtypeEquiv e he k : ι) = k := e.symm_apply_apply _
  have h4 : i = (Equiv.subtypeEquiv e he k : ι) ↔ e.symm i = k := e.symm_apply_eq.symm
  simp only [renameMatrix, matrixMutation, submatrix_apply, of_apply, h1, h2, h3, h4]

variable {F : Type*} [Field F]

omit [DecidableEq ι] in
/-- The exchange relation of a mutation, with the labels renamed. -/
theorem mul_eq_of_renameMatrix {x : Fin m → F} (B : Matrix (Fin m) exF ℤ) (k : exF) {y : F}
    (hk : x k ≠ 0) :
    x (e.symm (Equiv.subtypeEquiv e he k)) * y =
        ∏ i, x (e.symm i) ^ (renameMatrix e he B i (Equiv.subtypeEquiv e he k)).toNat +
          ∏ i, x (e.symm i) ^ (-renameMatrix e he B i (Equiv.subtypeEquiv e he k)).toNat ↔
      y = (mutationAt k x B).1 k := by
  have hk' : e.symm (Equiv.subtypeEquiv e he k : ι) = k := e.symm_apply_apply _
  have hφ : (Equiv.subtypeEquiv e he).symm (Equiv.subtypeEquiv e he k) = k :=
    Equiv.symm_apply_apply _ _
  simp only [renameMatrix, submatrix_apply, hk', hφ]
  rw [Fintype.prod_equiv e.symm _ (fun i => x i ^ (B i k).toNat) fun i => rfl,
    Fintype.prod_equiv e.symm _ (fun i => x i ^ (-B i k).toNat) fun i => rfl]
  simp only [mutationAt, Function.update_self]
  rw [eq_div_iff hk, mul_comm]

variable {d : ι → ℕ+}

/-- Every seed has vectors, with the labels renamed. -/
theorem exists_isChamberVectors {T S : (Fin m → F) × Matrix (Fin m) exF ℤ}
    (hTS : LabelledReachable T S)
    (hne : ∀ U, LabelledReachable T U → ∀ i, U.1 i ≠ 0)
    (hB : IsScaledFullRank d (renameMatrix e he T.2)) :
    ∃ v, IsChamberVectors (S.1 ∘ e.symm) (T.1 ∘ e.symm) (renameMatrix e he T.2) v := by
  induction hTS using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .refl _⟩
  | @head U V hUV hVS ih =>
    obtain ⟨k, rfl⟩ := hUV
    set k' := Equiv.subtypeEquiv e he k
    have hB' := hB.matrixMutation k'
    rw [matrixMutation_renameMatrix] at hB'
    obtain ⟨v, hv⟩ := ih (fun W hW => hne W (Relation.ReflTransGen.head ⟨k, rfl⟩ hW)) hB'
    obtain ⟨f, hf, hsign⟩ := hv.exists_sign hB' k'
    have hUne := hne U Relation.ReflTransGen.refl
    have hupd : (mutationAt k U.1 U.2).1 ∘ e.symm =
        Function.update (U.1 ∘ e.symm) k' ((mutationAt k U.1 U.2).1 k) := by
      simp only [mutationAt, Function.update_self]
      exact Function.update_comp_equiv _ _ _ _
    refine ⟨_, IsChamberVectors.step k' f hf (fun i => hUne _)
      (hne _ (Relation.ReflTransGen.single ⟨k, rfl⟩) k)
      ((mul_eq_of_renameMatrix e he U.2 k (hUne k)).2 rfl) ?_ hsign⟩
    rw [matrixMutation_renameMatrix]
    exact hupd ▸ hv

/-- A family with vectors is that of a seed, with the labels renamed. -/
theorem IsChamberVectors.exists_labelledReachable {S x : ι → F} {B : Matrix ι ex ℤ}
    {v : ι → ι → ℤ} (hv : IsChamberVectors S x B v) :
    ∀ T : (Fin m → F) × Matrix (Fin m) exF ℤ, x = T.1 ∘ e.symm → B = renameMatrix e he T.2 →
      ∃ U, LabelledReachable T U ∧ S = U.1 ∘ e.symm := by
  induction hv with
  | refl => exact fun T hx _ => ⟨T, Relation.ReflTransGen.refl, hx⟩
  | @step x B v k f _ hx y _ hy _ _ ih =>
    rintro ⟨T, C⟩ rfl rfl
    obtain ⟨k, rfl⟩ := (Equiv.subtypeEquiv e he).surjective k
    have hy' := (mul_eq_of_renameMatrix e he C k (by simpa using hx (e k))).1 hy
    obtain ⟨U, hU, hS⟩ := ih (mutationAt k T C)
      (by
        rw [hy']
        simp only [mutationAt, Function.update_self]
        exact (Function.update_comp_equiv _ _ _ _).symm)
      (matrixMutation_renameMatrix e he C k)
    exact ⟨U, Relation.ReflTransGen.head ⟨k, rfl⟩ hU, hS⟩

end Cluster
