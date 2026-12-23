import Canon.Lemmas.Cluster.FiniteType.RootLattice
import Canon.Lemmas.Cluster.FiniteType.Basic

/-!
# Descending through chambers to a nonnegative row

An integer row attached to a square exchange matrix of finite type becomes nonnegative after
finitely many mutations.  The row is read as a linear functional on the root lattice; one moves
from chamber to chamber across simple walls on whose root the functional is negative, carrying a
matrix of roots along, and each such step makes one more positive root negative.
-/

namespace Cluster.FiniteType

open Matrix

variable {W : Type*} [DecidableEq W]

/-- Mutation at `k` of an exchange matrix with one more row attached to it. -/
def rowStep (p : Matrix W W ℤ × (W → ℤ)) (k : W) : Matrix W W ℤ × (W → ℤ) :=
  (matrixMutation id p.1 k, fun j =>
    if j = k then -p.2 j else p.2 j + max (p.2 k) 0 * p.1 k j + p.2 k * max (-p.1 k j) 0)

/-- A list of mutations of an exchange matrix with one more row. -/
def rowList (p : Matrix W W ℤ × (W → ℤ)) (ks : List W) : Matrix W W ℤ × (W → ℤ) :=
  ks.foldl rowStep p

/-- The mutation of the opposite matrix is the opposite of the mutated matrix. -/
theorem matrixMutation_neg (B : Matrix W W ℤ) (k : W) :
    matrixMutation id (-B) k = -matrixMutation id B k := by
  ext i j
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j h, Matrix.neg_apply, Matrix.neg_apply,
      matrixMutation_of_eq id B k i j h]
  · rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2]
    change _ = -(matrixMutation id B k i j)
    rw [matrixMutation_of_ne id B k i j h.1 h.2]
    simp only [id, Matrix.neg_apply, neg_neg]
    have h1 := max_zero_sub_max_neg_zero (B i k)
    have h2 := max_zero_sub_max_neg_zero (B k j)
    linear_combination B k j * h1 - B i k * h2

omit [DecidableEq W] in
/-- Two members of an independent family at distinct indices are independent. -/
theorem linearIndependent_pair_of_ne {C : W → W → ℤ} (h : LinearIndependent ℤ C) {j l : W}
    (hjl : j ≠ l) : LinearIndependent ℤ ![C j, C l] := by
  have : ![C j, C l] = C ∘ ![j, l] := by
    funext x
    fin_cases x <;> rfl
  rw [this]
  refine h.comp _ ?_
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

variable [Fintype W] (M : PosCartan W) (P : Matrix W W ℤ → (W → W → ℤ) → Prop)

/-- Some mutations make the row nonnegative, when every state of `P` consists of linearly
independent roots and `P` is kept by mutation with the usual rule at a positive column, and `P`
holds at the opposite matrix with the simple roots as columns. -/
theorem exists_rowList_nonneg
    (hroot : ∀ B C, P B C → ∀ j, M.IsRoot (C j))
    (hindep : ∀ B C, P B C → LinearIndependent ℤ C)
    (hstep : ∀ B C k, P B C → IsPosVec (C k) → ∃ C', P (matrixMutation id B k) C' ∧
      C' k = -C k ∧ ∀ j, j ≠ k → C' j = C j + max (B k j) 0 • C k)
    (B : Matrix W W ℤ) (y : W → ℤ) (hinit : P (-B) (PosCartan.simpleRoot W)) :
    ∃ ks, ∀ j, 0 ≤ (rowList (B, y) ks).2 j := by
  classical
  let lam : (W → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => ∑ i, x i * y i
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc] }
  set R := M.finite_setOf_isRoot.toFinset with hR
  have hmemR : ∀ β, β ∈ R ↔ M.IsRoot β := fun β => by simp [hR]
  let inv : ((W → ℤ) ≃ₗ[ℤ] (W → ℤ)) → Finset (W → ℤ) := fun w =>
    R.filter fun β => IsPosVec β ∧ IsNegVec (w.symm β)
  suffices key : ∀ (m : ℕ) (w : (W → ℤ) ≃ₗ[ℤ] (W → ℤ)) (p : Matrix W W ℤ × (W → ℤ))
      (C : W → W → ℤ), R.card - (inv w).card = m → (∀ v, M.IsRoot v → M.IsRoot (w v)) →
      (∀ v, M.IsRoot v → M.IsRoot (w.symm v)) → P (-p.1) C → (∀ j, IsPosVec (w.symm (C j))) →
      (∀ j, p.2 j = lam (C j)) → (∀ β ∈ inv w, lam β < 0) →
      ∃ ks, ∀ j, 0 ≤ (rowList p ks).2 j by
    refine key _ (LinearEquiv.refl ℤ _) (B, y) (PosCartan.simpleRoot W) rfl (fun v h => h)
      (fun v h => h) hinit (fun j => PosCartan.isPosVec_simpleRoot j) (fun j => ?_) ?_
    · simp [lam, PosCartan.simpleRoot, Pi.single_apply]
    · intro β hβ
      exact absurd (Finset.mem_filter.1 hβ).2.2 (IsPosVec.not_isNegVec (Finset.mem_filter.1 hβ).2.1)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w p C hm hw hw' hP hpos hlam hinv
  by_cases hex : ∃ i, lam (w (PosCartan.simpleRoot W i)) < 0
  · obtain ⟨i, hi⟩ := hex
    set a := PosCartan.simpleRoot W i with ha
    set β := w a with hβ
    have hβroot : M.IsRoot β := hw _ (M.isRoot_simpleRoot i)
    have hβpos : IsPosVec β := by
      refine hβroot.isPosVec_or_isNegVec.resolve_right fun hn => ?_
      have hmem : -β ∈ inv w := Finset.mem_filter.2 ⟨(hmemR _).2 hβroot.neg, hn, by
        rw [map_neg, hβ, LinearEquiv.symm_apply_apply, isNegVec_neg]
        exact PosCartan.isPosVec_simpleRoot i⟩
      have := hinv _ hmem
      rw [map_neg] at this
      omega
    set w' : (W → ℤ) ≃ₗ[ℤ] (W → ℤ) := (M.refl i).trans w with hw'def
    have hw'symm : ∀ v, w'.symm v = M.refl i (w.symm v) := fun v => by
      rw [LinearEquiv.symm_apply_eq, hw'def, LinearEquiv.trans_apply, M.refl_refl,
        LinearEquiv.apply_symm_apply]
    have hβinv : β ∈ inv w' := Finset.mem_filter.2 ⟨(hmemR _).2 hβroot, hβpos, by
      rw [hw'symm, hβ, LinearEquiv.symm_apply_apply, ha, M.refl_simpleRoot_self, isNegVec_neg]
      exact PosCartan.isPosVec_simpleRoot i⟩
    have hsub : inv w ⊆ inv w' := by
      intro γ hγ
      obtain ⟨hγR, hγp, hγn⟩ := Finset.mem_filter.1 hγ
      refine Finset.mem_filter.2 ⟨hγR, hγp, ?_⟩
      have hroot' := (hw' γ ((hmemR _).1 hγR)).neg
      have hne : -(w.symm γ) ≠ a := by
        intro he
        have h1 : w.symm γ = -a := by rw [← he, neg_neg]
        have h2 : γ = -β := by rw [hβ, ← map_neg, ← h1, LinearEquiv.apply_symm_apply]
        exact hβpos.not_isNegVec (isPosVec_neg.1 (h2 ▸ hγp))
      have h3 := hroot'.isPosVec_refl hγn hne
      rw [map_neg, ← hw'symm] at h3
      exact h3
    have hnew : ∀ γ ∈ inv w', γ ∈ inv w ∨ γ = β := by
      intro γ hγ
      obtain ⟨hγR, hγp, hγn⟩ := Finset.mem_filter.1 hγ
      rcases (hw' γ ((hmemR _).1 hγR)).isPosVec_or_isNegVec with h1 | h1
      · refine Or.inr ?_
        by_contra hne
        have hne' : w.symm γ ≠ a := fun he => hne (by rw [hβ, ← he, LinearEquiv.apply_symm_apply])
        have h3 := (hw' γ ((hmemR _).1 hγR)).isPosVec_refl h1 hne'
        rw [← hw'symm] at h3
        exact h3.not_isNegVec hγn
      · exact Or.inl (Finset.mem_filter.2 ⟨hγR, hγp, h1⟩)
    have hβnot : β ∉ inv w := fun h => by
      have := (Finset.mem_filter.1 h).2.2
      rw [hβ, LinearEquiv.symm_apply_apply] at this
      exact (PosCartan.isPosVec_simpleRoot i).not_isNegVec this
    have hlt : R.card - (inv w').card < m := by
      have h1 : (inv w).card < (inv w').card :=
        Finset.card_lt_card ⟨hsub, fun h => hβnot (h hβinv)⟩
      have h2 : (inv w').card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hw1 : ∀ v, M.IsRoot v → M.IsRoot (w' v) := fun v hv => hw _ (hv.refl i)
    have hw2 : ∀ v, M.IsRoot v → M.IsRoot (w'.symm v) := fun v hv => by
      rw [hw'symm]
      exact (hw' v hv).refl i
    have hinv' : ∀ γ ∈ inv w', lam γ < 0 := fun γ hγ =>
      (hnew γ hγ).elim (hinv γ) fun h => h ▸ hi
    by_cases hwall : ∃ l, C l = β
    · obtain ⟨l, hl⟩ := hwall
      obtain ⟨C', hP', hCl, hCj⟩ := hstep _ _ l hP (hl.symm ▸ hβpos)
      rw [matrixMutation_neg] at hP'
      have hpl : p.2 l < 0 := by rw [hlam l, hl]; exact hi
      refine (ih _ hlt w' (rowStep p l) C' rfl hw1 hw2 hP' (fun j => ?_) (fun j => ?_)
        hinv').elim fun ks hks => ⟨l :: ks, hks⟩
      · by_cases hjl : j = l
        · subst hjl
          rw [hCl, hl, map_neg, hw'symm, hβ, LinearEquiv.symm_apply_apply, ha,
            M.refl_simpleRoot_self, neg_neg]
          exact PosCartan.isPosVec_simpleRoot i
        · rw [hCj j hjl, hl, map_add, map_smul, hw'symm, hw'symm, hβ, LinearEquiv.symm_apply_apply]
          set c := max ((-p.1) l j) 0
          have hroot' : M.IsRoot (w.symm (C j) + c • a) := by
            have := hw' _ (hroot _ _ hP' j)
            rwa [hCj j hjl, hl, map_add, map_smul, hβ, LinearEquiv.symm_apply_apply] at this
          have hne : w.symm (C j) + c • a ≠ a := by
            intro he
            have h1 : C j + (c - 1) • C l = 0 := by
              have h2 := congrArg w he
              rw [map_add, map_smul, LinearEquiv.apply_symm_apply, ← hβ, ← hl] at h2
              rw [sub_smul, one_smul, ← add_sub_assoc, h2, sub_self]
            have h3 := LinearIndependent.eq_zero_of_pair
              (linearIndependent_pair_of_ne (hindep _ _ hP) hjl) (s := 1) (t := c - 1)
              (by rw [one_smul]; exact h1)
            exact one_ne_zero h3.1
          have h4 := hroot'.isPosVec_refl
            ((hpos j).add_smul (PosCartan.isPosVec_simpleRoot i) (le_max_right _ _)) hne
          rwa [map_add, map_smul] at h4
      · by_cases hjl : j = l
        · subst hjl
          simp [rowStep, hCl, hlam]
        · simp only [rowStep, if_neg hjl, hCj j hjl, map_add, map_smul, smul_eq_mul, ← hlam,
            Matrix.neg_apply, max_eq_right hpl.le, zero_mul, add_zero]
          ring
    · refine ih _ hlt w' p C rfl hw1 hw2 hP (fun j => ?_) hlam hinv'
      rw [hw'symm]
      refine (hw' _ (hroot _ _ hP j)).isPosVec_refl (hpos j) fun he => hwall ⟨j, ?_⟩
      rw [hβ, ha, ← he, LinearEquiv.apply_symm_apply]
  · push Not at hex
    refine ⟨[], fun j => ?_⟩
    change 0 ≤ p.2 j
    rw [hlam j, ← w.apply_symm_apply (C j)]
    have hsum : w.symm (C j) = ∑ i, w.symm (C j) i • PosCartan.simpleRoot W i := by
      funext x
      simp [PosCartan.simpleRoot, Pi.single_apply]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg ((hpos j).1 i) (hex i)

end Cluster.FiniteType
