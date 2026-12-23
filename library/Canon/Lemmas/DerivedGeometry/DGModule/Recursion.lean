import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Building maps and primitives by recursion on the rank

A map out of a semifree module can be built generator by generator: once the values on the
generators of lower rank are chosen, the differential of the next value is prescribed and is a
cycle.  Acyclicity of a kernel of coefficients passes to the combinations of generators, since
the differential is triangular for the rank.

## Main results

* `DerivedGeometry.SemifreeModule.exists_hom_of_step`: maps from values chosen rank by rank.
* `DerivedGeometry.SemifreeModule.exists_kernel_primitive`: primitives coefficient by coefficient.
-/

universe u v w

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open Twist

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A) {P : DGModule A}

/-- A combination of values of the degrees of the generators has degree one less at the
differential of a generator. -/
theorem extend_differential_mem (v : M.basis → P.carrier) (i : M.basis)
    (hv : ∀ j, M.rank j < M.rank i → v j ∈ P.deg (M.degree j)) :
    M.extend P v (M.differential i) ∈ P.deg (M.degree i - 1) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun j hj => ?_
  have h := P.smul_mem (M.differential_mem i j) (hv j (M.rank_lt i j (Finsupp.mem_support_iff.1 hj)))
  rwa [sub_add_cancel] at h

/-- The differential of a combination of values that commute with the differential on its
support. -/
theorem d_extend (v : M.basis → P.carrier) (x : M.basis →₀ A.carrier)
    (hv : ∀ j ∈ x.support, P.d (v j) = M.extend P v (M.differential j)) :
    P.d (M.extend P v x) = M.extend P v (extendD A M.differential x) := by
  conv_lhs => rw [← x.sum_single]
  conv_rhs => rw [← x.sum_single]
  rw [Finsupp.sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [extendD_single, map_add, map_smul, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, P.d_smul_twist, hv j hj]

/-- The prescribed differential of the next value is a cycle. -/
theorem d_extend_differential (v : M.basis → P.carrier) (i : M.basis)
    (hv : ∀ j, M.rank j < M.rank i → P.d (v j) = M.extend P v (M.differential j)) :
    P.d (M.extend P v (M.differential i)) = 0 := by
  rw [M.d_extend v _ fun j hj => hv j (M.rank_lt i j (Finsupp.mem_support_iff.1 hj)),
    M.differential_sq, map_zero]

/-- A map out of a semifree module from a way to choose the next value: given values on the
generators of lower rank with the right degrees and differentials and the wanted property, there
is one on the generator with the same. -/
theorem exists_hom_of_step (Good : M.basis → P.carrier → Prop)
    (step : ∀ (i : M.basis) (v : M.basis → P.carrier),
      (∀ j, M.rank j < M.rank i → v j ∈ P.deg (M.degree j) ∧
        P.d (v j) = M.extend P v (M.differential j) ∧ Good j (v j)) →
      ∃ w ∈ P.deg (M.degree i), P.d w = M.extend P v (M.differential i) ∧ Good i w) :
    ∃ f : M.toDGModule ⟶ P, ∀ i, Good i (f.toLinearMap (M.gen i).val) := by
  classical
  let Next (i : M.basis) (v : M.basis → P.carrier) (w : P.carrier) : Prop :=
    w ∈ P.deg (M.degree i) ∧ P.d w = M.extend P v (M.differential i) ∧ Good i w
  have wf : WellFounded fun j i => M.rank j < M.rank i := (measure M.rank).wf
  let next : ∀ i, (∀ j, M.rank j < M.rank i → P.carrier) → P.carrier := fun i g =>
    Classical.epsilon (Next i fun j => if h : M.rank j < M.rank i then g j h else 0)
  let v : M.basis → P.carrier := wf.fix next
  have hcut : ∀ i, M.extend P (fun j => if M.rank j < M.rank i then v j else 0)
      (M.differential i) = M.extend P v (M.differential i) := by
    intro i
    simp only [Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun j hj => by
      rw [if_pos (M.rank_lt i j (Finsupp.mem_support_iff.1 hj))]
  have hv : ∀ i, v i = Classical.epsilon (Next i fun j => if M.rank j < M.rank i then v j else 0) :=
    fun i => by simp only [v]; rw [wf.fix_eq]; simp only [next, dite_eq_ite]
  have key : ∀ i, Next i v (v i) := by
    intro i
    induction i using wf.induction with
    | h i ih =>
      obtain ⟨w, hw, hdw, hg⟩ := step i v ih
      have := Classical.epsilon_spec (p := Next i fun j => if M.rank j < M.rank i then v j else 0)
        ⟨w, hw, hdw.trans (hcut i).symm, hg⟩
      rw [← hv] at this
      exact ⟨this.1, this.2.1.trans (hcut i), this.2.2⟩
  exact ⟨M.lift v (fun i => (key i).1) (fun i => (key i).2.1), fun i => by
    rw [lift_gen]; exact (key i).2.2⟩

/-- The coefficients of the differential of a combination. -/
theorem extendD_apply (x : M.basis →₀ A.carrier) (i : M.basis) :
    extendD A M.differential x i =
      A.d (x i) + x.sum fun j c => twist A c * M.differential j i := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, map_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by simp [add_mul])]
    abel
  | single j c =>
    rw [extendD_single, Finsupp.sum_single_index (by simp), Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp

/-- If the common kernel of a family of maps out of the algebra is acyclic, so are the
combinations of generators with coefficients in it. -/
theorem exists_kernel_primitive {J : Type w} {B : J → DGAlgCat.{u} k} (χ : ∀ j, A ⟶ B j)
    (hA : ∀ (m : ℤ) (a : A.carrier), a ∈ A.deg (m - 1) → (∀ j, (χ j).toAlgHom a = 0) →
      A.d a = 0 → ∃ c ∈ A.deg m, (∀ j, (χ j).toAlgHom c = 0) ∧ A.d c = a)
    {n : ℤ} {x : M.basis →₀ A.carrier} (hx : x ∈ M.degSubgroup (n - 1))
    (hχ : ∀ i j, (χ j).toAlgHom (x i) = 0) (hd : extendD A M.differential x = 0) :
    ∃ y ∈ M.degSubgroup n, (∀ i j, (χ j).toAlgHom (y i) = 0) ∧
      extendD A M.differential y = x := by
  classical
  suffices H : ∀ (r : ℕ) (x : M.basis →₀ A.carrier), (∀ i, x i ≠ 0 → M.rank i < r) →
      x ∈ M.degSubgroup (n - 1) → (∀ i j, (χ j).toAlgHom (x i) = 0) →
      extendD A M.differential x = 0 → ∃ y ∈ M.degSubgroup n,
        (∀ i j, (χ j).toAlgHom (y i) = 0) ∧ extendD A M.differential y = x from
    H (x.support.sup M.rank + 1) x (fun i hi => Nat.lt_succ_of_le
      (Finset.le_sup (f := M.rank) (Finsupp.mem_support_iff.2 hi))) hx hχ hd
  intro r
  induction r with
  | zero =>
    intro x hr _ _ _
    obtain rfl : x = 0 := Finsupp.ext fun i => by_contra fun h => Nat.not_lt_zero _ (hr i h)
    exact ⟨0, zero_mem _, fun _ j => map_zero _, map_zero _⟩
  | succ r ih =>
    intro x hr hx hχ hd
    have hcycle : ∀ i, M.rank i = r → A.d (x i) = 0 := by
      intro i hi
      have h := congrArg (fun z : M.basis →₀ A.carrier => z i) hd
      simp only [Finsupp.zero_apply, M.extendD_apply] at h
      rw [Finsupp.sum, Finset.sum_eq_zero fun j hj => ?_, add_zero] at h
      · exact h
      · by_contra hne
        have h1 := M.rank_lt j i fun e => hne (by rw [e, mul_zero])
        have h2 := hr j (Finsupp.mem_support_iff.1 hj)
        omega
    have hc : ∀ i, ∃ c ∈ A.deg (n - M.degree i), (∀ j, (χ j).toAlgHom c = 0) ∧
        (M.rank i = r → A.d c = x i) := by
      intro i
      by_cases hi : M.rank i = r
      · have hxi : x i ∈ A.deg (n - M.degree i - 1) := by
          rw [sub_right_comm]; exact hx i
        obtain ⟨c, hc, hc₀, hdc⟩ := hA _ _ hxi (hχ i) (hcycle i hi)
        exact ⟨c, hc, hc₀, fun _ => hdc⟩
      · exact ⟨0, zero_mem _, fun j => map_zero _, fun h => absurd h hi⟩
    choose c hcm hc₀ hcd using hc
    let top := x.support.filter fun i => M.rank i = r
    let y : M.basis →₀ A.carrier := ∑ i ∈ top, Finsupp.single i (c i)
    have hy : y ∈ M.degSubgroup n :=
      sum_mem fun i _ => M.single_mem (hcm i) (sub_add_cancel n (M.degree i))
    have hyapp : ∀ i, y i = if i ∈ top then c i else 0 := fun i => by
      simp only [y, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_ite_eq' top i]
    have hy₀ : ∀ i j, (χ j).toAlgHom (y i) = 0 := fun i j => by
      rw [hyapp]; split
      exacts [hc₀ i j, map_zero _]
    have htw : ∀ (a : A.carrier) j, (χ j).toAlgHom a = 0 → (χ j).toAlgHom (twist A a) = 0 :=
      fun a j h => by rw [Twist.map_twist, h, map_zero]
    have hdy₀ : ∀ i j, (χ j).toAlgHom (extendD A M.differential y i) = 0 := fun i j => by
      rw [M.extendD_apply, map_add, DGAlgCat.Hom.map_d, hy₀, map_zero, zero_add,
        map_finsuppSum]
      exact Finset.sum_eq_zero fun l _ => by
        dsimp only
        rw [map_mul, htw _ _ (hy₀ l j), zero_mul]
    have hsupp : ∀ i, r ≤ M.rank i → extendD A M.differential y i = x i := by
      intro i hi
      rw [M.extendD_apply, Finsupp.sum, Finset.sum_eq_zero fun j hj => ?_, add_zero, hyapp]
      · split_ifs with h
        · exact hcd i (Finset.mem_filter.1 h).2
        · rw [map_zero]
          by_contra hne
          exact h (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (Ne.symm hne),
            le_antisymm (Nat.le_of_lt_succ (hr i (Ne.symm hne))) hi⟩)
      · have hj' : M.rank j = r := by
          have := Finsupp.mem_support_iff.1 hj
          rw [hyapp] at this
          split_ifs at this with h
          · exact (Finset.mem_filter.1 h).2
          · exact absurd rfl this
        by_contra hne
        have := M.rank_lt j i fun e => hne (by rw [e, mul_zero])
        omega
    obtain ⟨z, hz, hz₀, hdz⟩ := ih (x - extendD A M.differential y)
      (fun i hi => by
        by_contra hlt
        rw [Finsupp.sub_apply, hsupp i (not_lt.1 hlt), sub_self] at hi
        exact hi rfl)
      (sub_mem hx (M.extendD_mem hy))
      (fun i j => by rw [Finsupp.sub_apply, map_sub, hχ, hdy₀, sub_zero])
      (by rw [map_sub, hd, M.extendD_extendD, sub_zero])
    exact ⟨y + z, add_mem hy hz, fun i j => by
      rw [Finsupp.add_apply, map_add, hy₀, hz₀, add_zero],
      by rw [map_add, hdz, add_sub_cancel]⟩

end DerivedGeometry.SemifreeModule
