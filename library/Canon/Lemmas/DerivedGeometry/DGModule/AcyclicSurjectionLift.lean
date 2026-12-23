import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.DGModule.Resolution

/-!
# Lifting maps of semifree modules through acyclic surjections

A map out of a semifree module lifts through every acyclic surjection, by recursion on the ranks
of the generators.

## Main results

* `DerivedGeometry.DGModule.IsAcyclicSurjection.exists_lift`: the lift.
-/

universe v u

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M : SemifreeModule A} {N P : DGModule A}

/-- A map out of a semifree module lifts through an acyclic surjection. -/
theorem IsAcyclicSurjection.exists_lift {p : P ⟶ N} (hp : IsAcyclicSurjection p)
    (f : M.toDGModule ⟶ N) : ∃ g : M.toDGModule ⟶ P, g ≫ p = f := by
  classical
  let F : ∀ i : M.basis, (∀ j, M.rank j < M.rank i → P.carrier) → P.carrier := fun i r =>
    let u : M.basis → P.carrier := fun j => if h : M.rank j < M.rank i then r j h else 0
    if h : ∃ w ∈ P.deg (M.degree i), p.toLinearMap w = f.toLinearMap (M.gen i).val ∧
      P.d w = M.extend P u (M.differential i) then h.choose else 0
  let v : M.basis → P.carrier := (InvImage.wf M.rank wellFounded_lt).fix F
  have hv : ∀ i, v i = F i fun j _ => v j := (InvImage.wf M.rank wellFounded_lt).fix_eq F
  suffices key : ∀ (n : ℕ) i, M.rank i = n → v i ∈ P.deg (M.degree i) ∧
      p.toLinearMap (v i) = f.toLinearMap (M.gen i).val ∧
      P.d (v i) = M.extend P v (M.differential i) by
    refine ⟨M.lift v (fun i => (key _ i rfl).1) fun i => (key _ i rfl).2.2,
      M.hom_ext fun i => ?_⟩
    change p.toLinearMap ((M.lift v _ _).toLinearMap (M.gen i).val) = _
    rw [M.lift_gen]
    exact (key _ i rfl).2.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro i rfl
  let u : M.basis → P.carrier := fun j => if M.rank j < M.rank i then v j else 0
  have huv : ∀ {j}, M.rank j < M.rank i → u j = v j := fun h => if_pos h
  have hext : ∀ x : M.basis →₀ A.carrier, (∀ j, x j ≠ 0 → M.rank j < M.rank i) →
      M.extend P u x = M.extend P v x := fun x hx => by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun j hj => congrArg _ (huv (hx j (Finsupp.mem_support_iff.1 hj)))
  have hu : ∀ j, u j ∈ P.deg (M.degree j) := fun j => by
    by_cases h : M.rank j < M.rank i
    · rw [huv h]
      exact (ih _ h j rfl).1
    · rw [show u j = 0 from if_neg h]
      exact zero_mem _
  let z := M.extend P u (M.differential i)
  have hz : z ∈ P.deg (M.degree i - 1) := M.extend_mem hu fun j => M.differential_mem i j
  have hpz : p.toLinearMap z = N.d (f.toLinearMap (M.gen i).val) := by
    rw [M.d_apply_gen f i]
    change p.toLinearMap (M.extend P u (M.differential i)) = _
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := M.rank_lt i j (Finsupp.mem_support_iff.1 hj)
    rw [map_smul, huv h, (ih _ h j rfl).2.1]
  have hdz : P.d z = 0 := by
    have hd : ∀ x : M.basis →₀ A.carrier, (∀ j, x j ≠ 0 → M.rank j < M.rank i) →
        P.d (M.extend P u x) = M.extend P u (SemifreeModule.extendD A M.differential x) := by
      intro x hx
      conv_lhs => rw [← Finsupp.sum_single x]
      conv_rhs => rw [← Finsupp.sum_single x]
      simp only [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := hx j (Finsupp.mem_support_iff.1 hj)
      rw [SemifreeModule.extendD_single, map_add, map_smul, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, P.d_smul_twist, huv h, (ih _ h j rfl).2.2,
        hext (M.differential j) fun l hl => (M.rank_lt j l hl).trans h]
    rw [hd _ fun j hj => M.rank_lt i j hj, M.differential_sq, map_zero]
  have hex : ∃ w ∈ P.deg (M.degree i), p.toLinearMap w = f.toLinearMap (M.gen i).val ∧
      P.d w = z := by
    obtain ⟨w, hw, hpw⟩ := hp.1 (M.degree i) _ (f.map_mem (M.gen_mem i))
    obtain ⟨w', hw', hpw', hdw'⟩ := hp.2 (M.degree i - 1) (z - P.d w)
      (sub_mem hz (P.d_mem hw))
      (by rw [map_sub, hpz, p.map_d, hpw, sub_self])
      (by rw [map_sub, hdz, P.d_d, sub_zero])
    rw [sub_add_cancel] at hw'
    exact ⟨w + w', add_mem hw hw', by rw [map_add, hpw', add_zero, hpw],
      by rw [map_add, hdw', add_sub_cancel]⟩
  have hvi : v i = hex.choose := (hv i).trans (dif_pos hex)
  obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
  rw [hvi]
  exact ⟨h₁, h₂, h₃.trans (hext _ fun j hj => M.rank_lt i j hj)⟩

end DerivedGeometry.DGModule
