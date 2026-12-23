import Canon.Lemmas.ComplementaryLemmas.Localization.DiffOpExtension
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Differential operators on a localization

Let `A` be a noetherian algebra of finite type over `k`, and let `f` be an element of `A`.  Every
differential operator from `A` to `A_f` becomes one from `A` to `A` when it is multiplied by a power
of `f`.  So the differential operators on `A_f` are the localization of those on `A`.

## Main results

* `ComplementaryLemmas.Localization.exists_pow_smul_eq_zero`: an operator on `A` that becomes zero in `A_f`
  is killed by a power of `f`.
* `ComplementaryLemmas.Localization.exists_diffOp_lift`: an operator with values in `A_f` lifts to `A` up
  to a power of `f`.
-/

open Algebra

noncomputable section

namespace ComplementaryLemmas.Localization

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-- A finitely generated algebra has a finite set such that a differential operator takes values in
a submodule if it does so on this set. -/
theorem exists_finset_determining [FiniteType k A] (n : ℕ) : ∃ F : Finset A,
    ∀ P ∈ diffOpOrderLT (IsScalarTower.toAlgHom k A B) n, ∀ N : Submodule A B,
      (∀ x ∈ F, P x ∈ N) → ∀ a, P a ∈ N := by
  classical
  obtain ⟨S, hS⟩ := FiniteType.out (R := k) (A := A)
  induction n with
  | zero => exact ⟨∅, fun P hP N _ a ↦ by simp [(Submodule.mem_bot _).1 hP]⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨insert 1 (F ∪ Finset.image₂ (· * ·) S F), fun P hP N hN a ↦ ?_⟩
    have h (c : A) : ∀ x, P (c * x) - c • P x ∈ N := by
      have hc : c ∈ Algebra.adjoin k (S : Set A) := hS ▸ Algebra.mem_top
      induction hc using Algebra.adjoin_induction with
      | mem s hs =>
        refine fun x ↦ ?_
        rw [Algebra.smul_def]
        refine hF _ (hP s) N (fun x hx ↦ sub_mem (hN _ ?_) ?_) x
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hs hx))
        · exact show algebraMap A B s * P x ∈ N from Algebra.smul_def s (P x) ▸ N.smul_mem s
            (hN x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
      | algebraMap r => exact fun x ↦ by simp [← Algebra.smul_def]
      | add c d _ _ hc hd =>
        intro x
        rw [add_mul, map_add, add_smul, add_sub_add_comm]
        exact add_mem (hc x) (hd x)
      | mul c d _ _ hc hd =>
        intro x
        have := add_mem (hc (d * x)) (N.smul_mem c (hd x))
        rwa [smul_sub, sub_add_sub_cancel, ← mul_assoc, ← mul_smul] at this
    simpa using add_mem (h a 1) (N.smul_mem a (hN 1 (Finset.mem_insert_self _ _)))

variable (f : A)

/-- An operator with values killed by powers of `f` is killed by a power of `f`. -/
theorem exists_pow_smul_eq_zero [FiniteType k A] {P : A →ₗ[k] A} {n : ℕ}
    (hP : P ∈ diffOpOrderLT (AlgHom.id k A) n) (h : ∀ a, ∃ m, f ^ m * P a = 0) :
    ∃ m, f ^ m • P = 0 := by
  obtain ⟨F, hF⟩ := exists_finset_determining (k := k) (A := A) (B := A) n
  choose m hm using h
  refine ⟨F.sup m, LinearMap.ext fun a ↦ hF P hP
    (LinearMap.ker (LinearMap.mulLeft A (f ^ F.sup m))) (fun x hx ↦ ?_) a⟩
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← Nat.sub_add_cancel (Finset.le_sup hx), pow_add,
    mul_assoc, hm, mul_zero]

/-- The composition of an operator with values in a submodule and a linear map. -/
theorem comp_mem_diffOpOrderLT {N : Submodule A B} (g : N →ₗ[A] A) (n : ℕ) (R : A →ₗ[k] N)
    (hR : N.subtype.restrictScalars k ∘ₗ R ∈ diffOpOrderLT (IsScalarTower.toAlgHom k A B) n) :
    g.restrictScalars k ∘ₗ R ∈ diffOpOrderLT (AlgHom.id k A) n := by
  induction n generalizing R with
  | zero =>
    refine (Submodule.mem_bot _).2 (LinearMap.ext fun a ↦ ?_)
    have h : R a = 0 := Subtype.ext (LinearMap.congr_fun ((Submodule.mem_bot _).1 hR) a)
    simp [h]
  | succ n ih =>
    intro b
    convert ih (R ∘ₗ LinearMap.mulLeft k b - b • R) ?_ using 1
    · ext a
      simp [diffOpCommutator]
    · convert hR b using 1
      ext a
      simp [diffOpCommutator, Algebra.smul_def]

/-- Up to a power of `f`, a differential operator with values in the localization at `f` is one of
the ring. -/
theorem exists_diffOp_lift [FiniteType k A] [IsNoetherianRing A] [IsLocalization.Away f B]
    {Q : A →ₗ[k] B} {n : ℕ} (hQ : Q ∈ diffOpOrderLT (IsScalarTower.toAlgHom k A B) n) :
    ∃ m, ∃ P ∈ diffOpOrderLT (AlgHom.id k A) n,
      ∀ a, algebraMap A B (P a) = algebraMap A B f ^ m * Q a := by
  obtain ⟨F, hF⟩ := exists_finset_determining (k := k) (A := A) (B := B) n
  let N : Submodule A B := (Algebra.linearMap A B).range
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, algebraMap A B f ^ m * Q a ∈ N := by
    choose m b hm using fun x ↦ IsLocalization.Away.surj f (Q x)
    refine ⟨F.sup m, hF _ (Submodule.smul_mem _ (algebraMap A B f ^ F.sup m) hQ) N fun x hx ↦
      ⟨f ^ (F.sup m - m x) * b x, ?_⟩⟩
    change algebraMap A B _ = algebraMap A B f ^ F.sup m * Q x
    rw [map_mul, map_pow, ← hm, mul_left_comm, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hx),
      mul_comm]
  obtain ⟨l, hl⟩ : ∃ l, LinearMap.ker (Algebra.linearMap A B) ≤
      LinearMap.ker (LinearMap.mulLeft A (f ^ l)) := by
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (LinearMap.ker (Algebra.linearMap A B))
    have h (t : A) (ht : algebraMap A B t = 0) : ∃ n, f ^ n * t = 0 := by
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B t).1 ht
      exact ⟨n, hn⟩
    choose! n hn using h
    refine ⟨S.sup n, hS ▸ Submodule.span_le.2 fun t ht ↦ ?_⟩
    have ht' : algebraMap A B t = 0 := hS.le (Submodule.subset_span ht)
    change f ^ S.sup n * t = 0
    rw [← Nat.sub_add_cancel (Finset.le_sup ht), pow_add, mul_assoc, hn t ht', mul_zero]
  let g : N →ₗ[A] A := (LinearMap.ker (Algebra.linearMap A B)).liftQ (LinearMap.mulLeft A (f ^ l))
    hl ∘ₗ (Algebra.linearMap A B).quotKerEquivRange.symm
  have hg (x : N) : algebraMap A B (g x) = algebraMap A B f ^ l * x := by
    obtain ⟨_, a, rfl⟩ := x
    have h : g ⟨algebraMap A B a, a, rfl⟩ = f ^ l * a := congrArg
      ((LinearMap.ker (Algebra.linearMap A B)).liftQ (LinearMap.mulLeft A (f ^ l)) hl)
      ((Algebra.linearMap A B).quotKerEquivRange_symm_apply_image a ⟨a, rfl⟩)
    exact (congrArg (algebraMap A B) h).trans (by simp)
  let R : A →ₗ[k] N := ((algebraMap A B f ^ m) • Q).codRestrict (N.restrictScalars k) hm
  exact ⟨l + m, g.restrictScalars k ∘ₗ R, comp_mem_diffOpOrderLT g n R
    (Submodule.smul_mem _ (algebraMap A B f ^ m) hQ), fun a ↦ (hg _).trans (by
      rw [pow_add, mul_assoc]; rfl)⟩

end ComplementaryLemmas.Localization
