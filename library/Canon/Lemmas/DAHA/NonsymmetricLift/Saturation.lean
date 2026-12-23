/-
Freeness of saturated lattices over a ring with principal special fibres.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Saturated lattices are free

Let `p` be an element of a domain `S` whose quotient ring `B` is principal and has a section into
`S`.  If a free module `L` lies in a module `M` in which no element prime to `p` acts as a zero
divisor modulo `p`, then `L` grows to a free module containing everything of `M` which `p` moves
into `L` (`DAHA.RankOne.exists_free_step`).  Repeating this along a list of such elements shows
that `M` is free (`DAHA.RankOne.exists_basis_of_saturated`).
-/

namespace DAHA.RankOne

variable {S B V : Type*} [CommRing S] [IsDomain S] [CommRing B] [IsDomain B]
  [IsPrincipalIdealRing B] [AddCommGroup V] [Module S V]

/-- One step: divide a free submodule by `p` inside a saturated one. -/
theorem exists_free_step {n : ℕ} (M : Submodule S V) {p : S} (π : S →+* B) (ι : B →+* S)
    (hπι : ∀ x, π (ι x) = x) (hdec : ∀ x, ∃ t, x = ι (π x) + p * t)
    (htf : ∀ v : V, p • v = 0 → v = 0)
    (hsat : ∀ f : S, π f ≠ 0 → ∀ m ∈ M, (∃ m' ∈ M, f • m = p • m') → ∃ m' ∈ M, m = p • m')
    (b : Fin n → V) (hb : LinearIndependent S b) (hbM : ∀ i, b i ∈ M) :
    ∃ c : Fin n → V, LinearIndependent S c ∧ (∀ i, c i ∈ M) ∧
      Submodule.span S (Set.range b) ≤ Submodule.span S (Set.range c) ∧
      ∀ m ∈ M, p • m ∈ Submodule.span S (Set.range b) → m ∈ Submodule.span S (Set.range c) := by
  classical
  let lift : (Fin n → B) → V := fun v => Fintype.linearCombination S b fun i => ι (v i)
  have lift_add : ∀ v w, lift (v + w) = lift v + lift w := fun v w => by
    simp only [lift]
    rw [← map_add]
    exact congrArg _ (funext fun i => map_add ι _ _)
  have lift_smul : ∀ (a : B) v, lift (a • v) = ι a • lift v := fun a v => by
    simp only [lift, ← map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  have lift_sum : ∀ {κ : Type} (t : Finset κ) (a : κ → B) (w : κ → Fin n → B),
      lift (∑ j ∈ t, a j • w j) = ∑ j ∈ t, ι (a j) • lift (w j) := by
    intro κ t a w
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, lift]
      simp only [Pi.zero_apply, map_zero]
      exact map_zero _
    | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, lift_add, lift_smul, ih]
  have liftM : ∀ v, lift v ∈ M := fun v => by
    simp only [lift, Fintype.linearCombination_apply]
    exact M.sum_mem fun i _ => M.smul_mem _ (hbM i)
  -- the vectors of the special fibre divisible by `p` in `M`
  let P : Submodule B (Fin n → B) :=
    { carrier := {v | ∃ m ∈ M, lift v = p • m}
      zero_mem' := ⟨0, M.zero_mem, by simpa using lift_sum (∅ : Finset ℕ) (fun _ => 0) fun _ => 0⟩
      add_mem' := fun {v w} ⟨m, hm, hv⟩ ⟨m', hm', hw⟩ =>
        ⟨m + m', M.add_mem hm hm', by rw [lift_add, hv, hw, smul_add]⟩
      smul_mem' := fun a v ⟨m, hm, hv⟩ =>
        ⟨ι a • m, M.smul_mem _ hm, by rw [lift_smul, hv, smul_comm]⟩ }
  obtain ⟨r, snf⟩ := Submodule.smithNormalForm (Pi.basisFun B (Fin n)) P
  have hcoef : ∀ i, snf.a i ≠ 0 := fun i h => snf.bN.ne_zero i <| Subtype.ext <| by
    rw [snf.snf i, h, zero_smul]
    rfl
  -- saturation: the basis vectors under `P` lie in `P`
  have hmem : ∀ i, snf.bM (snf.f i) ∈ P := fun i => by
    obtain ⟨m, hm, h⟩ := (snf.bN i).2
    rw [snf.snf i, lift_smul] at h
    exact hsat (ι (snf.a i)) (by rw [hπι]; exact hcoef i) _ (liftM _) ⟨m, hm, h⟩
  choose g hgM hg using hmem
  let d : Fin n → V := fun j => lift (snf.bM j)
  let c : Fin n → V := fun j => if h : j ∈ Set.range snf.f then g h.choose else d j
  have hc : ∀ j, j ∈ Set.range snf.f → p • c j = d j := fun j h => by
    simp only [c, dif_pos h]
    rw [← hg, h.choose_spec]
  have hc' : ∀ j, j ∉ Set.range snf.f → c j = d j := fun j h => by simp only [c, dif_neg h]
  have hb_span : ∀ i, b i ∈ Submodule.span S (Set.range d) := fun i => by
    have h1 : (Pi.single i 1 : Fin n → B) = ∑ j, snf.bM.repr (Pi.single i 1) j • snf.bM j :=
      (snf.bM.sum_repr _).symm
    have h2 : b i = lift (Pi.single i 1) := by
      simp only [lift, Fintype.linearCombination_apply]
      rw [Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
      simp
    rw [h2, h1, lift_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hd : LinearIndependent S d := by
    let A : Matrix (Fin n) (Fin n) B := fun j => snf.bM j
    have hA : IsUnit (A.map ι) := by
      have : IsUnit A := by
        rw [A.isUnit_iff_isUnit_det]
        have h := ((Pi.basisFun B (Fin n)).isUnit_det snf.bM)
        rwa [Module.Basis.det_apply, show (Pi.basisFun B (Fin n)).toMatrix snf.bM = A.transpose from
          by ext i j; simp [Module.Basis.toMatrix_apply, A]; rfl,
          Matrix.det_transpose] at h
      exact this.map ι.mapMatrix
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h1 : (Fintype.linearCombination S b) (Matrix.vecMul a (A.map ι)) = 0 := by
      rw [← ha]
      simp only [d, lift, ← map_smul, ← map_sum]
      congr 1
      ext i
      simp [Matrix.vecMul, dotProduct, A]
      rfl
    have h2 : Matrix.vecMul a (A.map ι) = 0 := by
      funext i
      exact Fintype.linearIndependent_iff.1 hb _ (by
        simpa [Fintype.linearCombination_apply] using h1) i
    exact congrFun (Matrix.vecMul_injective_of_isUnit hA
      (h2.trans (Matrix.zero_vecMul _).symm))
  have hdc : ∀ a : Fin n → S, ∑ j, (if j ∈ Set.range snf.f then p * a j else a j) • c j =
      ∑ j, a j • d j := fun a => Finset.sum_congr rfl fun j _ => by
    by_cases h : j ∈ Set.range snf.f
    · rw [if_pos h, mul_comm, mul_smul, hc j h]
    · rw [if_neg h, hc' j h]
  refine ⟨c, ?_, fun j => ?_, ?_, fun m hm hpm => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h0 : ∑ i, (if i ∈ Set.range snf.f then a i else p * a i) • d i = 0 := by
      rw [← smul_zero p, ← ha, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ Set.range snf.f
      · rw [if_pos h, ← hc i h, smul_comm]
      · rw [if_neg h, hc' i h, mul_smul]
    have hp0 : b j ≠ 0 → p ≠ 0 := fun hbj h => hbj (htf _ (by rw [h, zero_smul]))
    have := Fintype.linearIndependent_iff.1 hd _ h0 j
    by_cases h : j ∈ Set.range snf.f
    · rwa [if_pos h] at this
    · rw [if_neg h] at this
      exact (mul_eq_zero.1 this).resolve_left (hp0 (hb.ne_zero j))
  · by_cases h : j ∈ Set.range snf.f
    · simp only [c, dif_pos h]
      exact hgM _
    · rw [hc' j h]
      exact liftM _
  · rw [Submodule.span_le, Set.range_subset_iff]
    refine fun i => (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (hb_span i)
    by_cases h : j ∈ Set.range snf.f
    · rw [← hc j h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [← hc' j h]
      exact Submodule.subset_span ⟨j, rfl⟩
  · obtain ⟨a, ha⟩ : ∃ a : Fin n → S, ∑ j, a j • d j = p • m :=
      (Submodule.mem_span_range_iff_exists_fun S).1 <|
        Submodule.span_le.2 (Set.range_subset_iff.2 hb_span) hpm
    choose t ht using fun j => hdec (a j)
    let z : Fin n → B := ∑ j, π (a j) • snf.bM j
    have hzP : z ∈ P := by
      refine ⟨m - ∑ j, t j • d j, M.sub_mem hm (M.sum_mem fun j _ => M.smul_mem _ (liftM _)), ?_⟩
      simp only [z, lift_sum, smul_sub, ← ha, Finset.smul_sum, smul_smul,
        ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      linear_combination -(ht j)
    have hzero : ∀ j, j ∉ Set.range snf.f → π (a j) = 0 := fun j hj => by
      have h := snf.repr_eq_zero_of_notMem_range ⟨z, hzP⟩ hj
      simpa [z, Finsupp.single_apply] using h
    refine (Submodule.mem_span_range_iff_exists_fun S).2
      ⟨fun j => if j ∈ Set.range snf.f then a j else t j, sub_eq_zero.1 (htf _ ?_)⟩
    rw [smul_sub, ← ha, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => sub_eq_zero.2 ?_
    show p • (if j ∈ Set.range snf.f then a j else t j) • c j = a j • d j
    by_cases h : j ∈ Set.range snf.f
    · rw [if_pos h, ← hc j h, smul_comm]
    · rw [if_neg h, hc' j h, smul_smul]
      conv_rhs => rw [ht j, hzero j h, map_zero, zero_add]

/-- A submodule `M` containing a free submodule with index dividing a product of elements at which
`M` is saturated is free. -/
theorem exists_basis_of_saturated {κ : Type*} {n : ℕ} (M : Submodule S V) (p : κ → S)
    (π : κ → S →+* B) (ι : B →+* S) (hπι : ∀ k x, π k (ι x) = x)
    (hdec : ∀ k x, ∃ t, x = ι (π k x) + p k * t) (htf : ∀ k (v : V), p k • v = 0 → v = 0)
    (hsat : ∀ k (f : S), π k f ≠ 0 → ∀ m ∈ M, (∃ m' ∈ M, f • m = p k • m') →
      ∃ m' ∈ M, m = p k • m')
    (l : List κ) (b : Fin n → V) (hb : LinearIndependent S b) (hbM : ∀ i, b i ∈ M)
    (hl : ∀ m ∈ M, (l.map p).prod • m ∈ Submodule.span S (Set.range b)) :
    ∃ c : Fin n → V, LinearIndependent S c ∧ Submodule.span S (Set.range c) = M := by
  induction l generalizing b with
  | nil =>
    exact ⟨b, hb, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hbM))
      fun m hm => by simpa using hl m hm⟩
  | cons k l ih =>
    obtain ⟨c, hc, hcM, -, hstep⟩ := exists_free_step M (π k) ι (hπι k) (hdec k) (htf k)
      (hsat k) b hb hbM
    refine ih c hc hcM fun m hm => hstep _ (M.smul_mem _ hm) ?_
    rw [smul_smul]
    simpa using hl m hm

end DAHA.RankOne
