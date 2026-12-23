import Canon.LinearAlgebra.Lagrangian
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Lagrangian subspaces and symplectic bases

For a symplectic space, a vector space of finite dimension with a non-degenerate alternating form
(over a field of any characteristic), this file proves that every basis of a totally isotropic
subspace extends to a symplectic basis. So the Lagrangian subspaces of the library, the maximal
totally isotropic ones, are exactly the spans of the first halves of the symplectic bases.

* `IsSymplecticBasis β e`: the basis `e` is a symplectic one.
* `exists_isSymplecticBasis_extending`: extension of bases of totally isotropic subspaces.
* `isLagrangianB_iff_exists_isSymplecticBasis`: the description of the Lagrangian subspaces.
-/

open Module

namespace Checks.LagrangianSubspace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {β : LinearMap.BilinForm K V}

/-- A basis `e₁, …, eₙ, f₁, …, fₙ` is **symplectic** for the form `β` when `β eᵢ fᵢ = 1` and all
the other values of `β` on a vector and one that does not come before it are zero. -/
structure IsSymplecticBasis (β : LinearMap.BilinForm K V) {n : ℕ}
    (e : Basis (Fin n ⊕ Fin n) K V) : Prop where
  inl_inr : ∀ i j, β (e (.inl i)) (e (.inr j)) = if i = j then 1 else 0
  inl_inl : ∀ i j, β (e (.inl i)) (e (.inl j)) = 0
  inr_inr : ∀ i j, β (e (.inr i)) (e (.inr j)) = 0

variable [FiniteDimensional K V]

/-- An independent family of pairwise orthogonal vectors extends to a maximal one: every vector
orthogonal to the extended family is a combination of its members. -/
theorem exists_maximal_extension (hβ : β.IsAlt) {m : ℕ} (v : Fin m → V)
    (hv : LinearIndependent K v) (h0 : ∀ i j, β (v i) (v j) = 0) :
    ∃ (n : ℕ) (hn : m ≤ n) (u : Fin n → V), LinearIndependent K u ∧ (∀ i j, β (u i) (u j) = 0) ∧
      (∀ i, u (Fin.castLE hn i) = v i) ∧
        ∀ x, (∀ i, β (u i) x = 0) → x ∈ Submodule.span K (Set.range u) := by
  induction hk : finrank K V - m using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    by_cases h : ∀ x, (∀ i, β (v i) x = 0) → x ∈ Submodule.span K (Set.range v)
    · exact ⟨m, le_rfl, v, hv, h0, fun i => rfl, h⟩
    · push Not at h
      obtain ⟨x, hx, hxv⟩ := h
      have hw : LinearIndependent K (Fin.snoc v x : Fin (m + 1) → V) :=
        linearIndependent_finSnoc.mpr ⟨hv, hxv⟩
      have hcard : m + 1 ≤ finrank K V := by simpa using hw.fintype_card_le_finrank
      have hw0 : ∀ i j, β ((Fin.snoc v x : Fin (m + 1) → V) i)
          ((Fin.snoc v x : Fin (m + 1) → V) j) = 0 := by
        intro i j
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa using hβ x
        · simpa using hβ.isRefl _ _ (hx j)
        · simpa using hx i
        · simpa using h0 i j
      obtain ⟨n, hn, u, hu, hu0, huv, hmax⟩ := ih (finrank K V - (m + 1)) (by omega) _ hw hw0 rfl
      refine ⟨n, by omega, u, hu, hu0, fun i => ?_, hmax⟩
      simpa using huv i.castSucc

/-- **Extension to a symplectic basis**: every basis of a totally isotropic subspace of a
symplectic space is the beginning of the first half of a symplectic basis. -/
theorem exists_isSymplecticBasis_extending (hβ : β.IsAlt) (hnd : β.Nondegenerate)
    {W : Submodule K V} (hW : ∀ a ∈ W, ∀ b ∈ W, β a b = 0) {m : ℕ} (w : Basis (Fin m) K W) :
    ∃ (n : ℕ) (hn : m ≤ n) (e : Basis (Fin n ⊕ Fin n) K V), IsSymplecticBasis β e ∧
      ∀ i, e (.inl (Fin.castLE hn i)) = w i := by
  obtain ⟨n, hn, u, hu, hu0, huw, hmax⟩ := exists_maximal_extension hβ (fun i => (w i : V))
    (w.linearIndependent.map' W.subtype W.ker_subtype) fun i j => hW _ (w i).2 _ (w j).2
  -- vectors dual to the family
  have hdual : ∀ j, ∃ x : V, ∀ i, β (u i) x = if i = j then 1 else 0 := fun j => by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Basis.span hu).coord j)
    refine ⟨-(β.toDual hnd).symm φ, fun i => ?_⟩
    have h1 : φ (u i) = if i = j then 1 else 0 := by
      have h2 := LinearMap.congr_fun hφ (Basis.span hu i)
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h2
      simpa [Basis.span_apply] using h2
    rw [map_neg, ← h1, ← hβ.neg_eq, neg_neg, ← LinearMap.BilinForm.toDual_def hnd,
      LinearEquiv.apply_symm_apply]
  choose g hg using hdual
  -- the dual vectors are made orthogonal to each other
  obtain ⟨c, hc⟩ : ∃ c : Fin n → Fin n → K, ∀ i j, c i j = if i < j then β (g i) (g j) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  let f : Fin n → V := fun j => g j + ∑ i, c i j • u i
  have hgu : ∀ i j, β (g i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [← hβ.neg_eq, hg]
    split_ifs <;> simp
  have huf : ∀ i j, β (u i) (f j) = if i = j then 1 else 0 := fun i j => by
    simp [f, hg, hu0]
  have hff : ∀ i j, β (f i) (f j) = 0 := fun i j => by
    have h1 : β (f i) (f j) = β (g i) (g j) - c i j + c j i := by
      have h2 : β (f i) (f j) = β (g i) (f j) + ∑ k, c k i * β (u k) (f j) := by
        generalize f j = y
        simp [f]
      have h3 : β (g i) (f j) = β (g i) (g j) + ∑ k, c k j * β (g i) (u k) := by
        simp [f]
      rw [h2, h3]
      simp [hgu, huf, sub_eq_add_neg]
    rw [h1, hc, hc]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h
      simpa using hβ (g i)
    · rw [if_neg h.not_gt, if_pos h, ← hβ.neg_eq (g j) (g i)]
      simp
  have hind : LinearIndependent K (Sum.elim u f) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hr : ∀ i, c (.inr i) = 0 := fun i => by
      have h1 := congrArg (β (u i)) hc
      simpa [hu0, huf] using h1
    have hl : ∀ i, c (.inl i) = 0 := fun i => by
      have h1 := congrArg (fun x => β x (f i)) hc
      simpa [hff, huf] using h1
    exact fun i => i.casesOn hl hr
  have hspan : ⊤ ≤ Submodule.span K (Set.range (Sum.elim u f)) := fun x _ => by
    have h1 : x - ∑ i, β (u i) x • f i ∈ Submodule.span K (Set.range u) :=
      hmax _ fun i => by simp [huf]
    have h2 : ∑ i, β (u i) x • f i ∈ Submodule.span K (Set.range (Sum.elim u f)) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)
    have h3 : Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range (Sum.elim u f)) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
    simpa using Submodule.add_mem _ (h3 h1) h2
  refine ⟨n, hn, Basis.mk hind hspan, ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩, fun i => ?_⟩
  · simpa using huf i j
  · simpa using hu0 i j
  · simpa using hff i j
  · simpa using huw i

omit [FiniteDimensional K V] in
/-- The first half of a symplectic basis spans a Lagrangian subspace. -/
theorem IsSymplecticBasis.isLagrangianB_span {n : ℕ} {e : Basis (Fin n ⊕ Fin n) K V}
    (he : IsSymplecticBasis β e) :
    β.IsLagrangianB (Submodule.span K (Set.range fun i => e (.inl i))) := by
  refine ⟨fun a ha b hb => ?_, fun L' hL h0 x hx => ?_⟩
  · induction ha, hb using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact he.inl_inl i j
    | zero_left y hy => simp
    | zero_right x hx => simp
    | add_left x y z _ _ _ h1 h2 => simp [h1, h2]
    | add_right x y z _ _ _ h1 h2 => simp [h1, h2]
    | smul_left r x y _ _ h => simp [h]
    | smul_right r x y _ _ h => simp [h]
  · have hr : ∀ i, e.repr x (.inr i) = 0 := fun i => by
      have h1 := h0 _ (hL (Submodule.subset_span ⟨i, rfl⟩)) x hx
      have h2 : β (e (.inl i)) x = e.repr x (.inr i) := by
        conv_lhs => rw [← e.sum_repr x]
        simp [he.inl_inl, he.inl_inr, -Basis.sum_repr]
      rw [← h2, h1]
    rw [← e.sum_repr x, Fintype.sum_sum_type]
    simp only [hr, zero_smul, Finset.sum_const_zero, add_zero]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- In a symplectic space the **Lagrangian subspaces** are exactly the spans of the first halves
of the symplectic bases. -/
theorem isLagrangianB_iff_exists_isSymplecticBasis (hβ : β.IsAlt) (hnd : β.Nondegenerate)
    (L : Submodule K V) :
    β.IsLagrangianB L ↔ ∃ (n : ℕ) (e : Basis (Fin n ⊕ Fin n) K V), IsSymplecticBasis β e ∧
      L = Submodule.span K (Set.range fun i => e (.inl i)) := by
  constructor
  · intro hL
    obtain ⟨n, hn, e, he, hw⟩ := exists_isSymplecticBasis_extending hβ hnd hL.1
      (finBasis K L)
    refine ⟨n, e, he,
      le_antisymm (fun x hx => ?_) (hL.2 _ (fun x hx => ?_) he.isLagrangianB_span.1)⟩
    all_goals
      have h1 := congrArg Subtype.val ((finBasis K L).sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      rw [← h1]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [← hw]
      exact Submodule.subset_span ⟨_, rfl⟩
  · rintro ⟨n, e, he, rfl⟩
    exact he.isLagrangianB_span

end Checks.LagrangianSubspace
