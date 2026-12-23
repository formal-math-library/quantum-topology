/-
The statistics of the surface anyons of Walker–Wang models: proof.
-/
import Canon.Lemmas.LatticeConjectures.BranchingExistence
import Canon.Lemmas.FurtherTheorems.WalkerWang.BraidStatistics
import Canon.Lemmas.FurtherTheorems.WalkerWang.ClosedPath
import Canon.Lemmas.FurtherTheorems.WalkerWang.EndIndependence
import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.FusionStatistics
import Canon.Lemmas.FurtherTheorems.WalkerWang.SolidTorusCount
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.GroundDimension
import Canon.FurtherTheorems.WalkerWang.Statistics.Statements

/-!
# Surface anyons of Walker–Wang models: proof

The operator of a string is a product of one matrix for each vertex that it passes, and also a
contraction of one tensor for each vertex. At a vertex that two strings pass they fuse, if they run
along one curve, and otherwise they exchange. The changes of the junctions on an edge between two
vertices cancel, so that only those at the ends of the strings are left.

A closed path that winds once does not change the number of pieces of the surface: the jump of a
locally constant function across the path is zero, by the weight that detects the winding.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherNotions.BoundaryStrings.StringPath

open CombinatorialMapB FusionTheory LatticeConjectures.PlaquetteCurves FurtherTheorems.WalkerWang

universe u

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}}

/-- Strings that start in different states, on edges with any labels, are linearly independent. -/
private theorem linearIndependent_endOp_sigma (hC : C.stop ≠ C.start)
    (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1) (s : M) :
    LinearIndependent ℂ fun (ι κ : Σ x y, T.V s x y) => C.endOp T B b s κ ι := by
  refine Fintype.linearIndependent_iff.2 fun g hg ψ => ?_
  obtain ⟨c, hψ, hc⟩ := exists_label_start B hC hb ψ.1
  obtain ⟨h₁, h₂⟩ := ends_notMem_vertices hC
  have hc' : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w := fun w hw =>
    hc w (fun h => h₁ (by rwa [← C.source_eq, ← h])) fun h => h₂ (by rwa [← C.target_eq, ← h])
  have h : ∀ ψ₂, ∑ κ, Inner.inner ℂ (C.endOp T B b s κ ψ (EuclideanSpace.single c 1))
      (C.endOp T B b s κ ψ₂ (EuclideanSpace.single c 1)) = if ψ = ψ₂ then 1 else 0 := by
    intro ψ₂
    rw [sum_inner_endOp (s := s) hC hb hc' (ψ := ψ) hψ.symm]
    simp
  have hsum : ∑ ψ₂, g ψ₂ * (if ψ = ψ₂ then 1 else 0) = (0 : ℂ) := by
    simp only [← h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [← inner_smul_right, ← inner_sum]
    have hκ := congrArg (fun W => W (EuclideanSpace.single c 1)) (congrFun hg κ)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, sum_apply, smul_apply,
      zero_apply] at hκ
    exact (congrArg (Inner.inner ℂ _) hκ).trans (inner_zero_right _)
  simpa using hsum

set_option maxHeartbeats 1000000 in
/-- Pairs of strings that start side by side in different states, on edges with any labels, are
linearly independent. -/
private theorem linearIndependent_endOp_mul_endOp {C' : StringPath K} (hC : C.stop ≠ C.start)
    (hC' : C'.stop ≠ C'.start) (hd : C.start.1 = C'.start.1) (ht : C'.target ∉ C.vertices)
    (hb : b.1 (Γ.edge C.start.1) ≠ C.start.1) (hb' : b.1 (Γ.edge C'.start.1) ≠ C'.start.1)
    (s t : M) :
    LinearIndependent ℂ fun (r : Σ x y u, T.V s y u × T.V t x y)
      (κ : Σ x y, T.V s x y) (κ' : Σ x y, T.V t x y) =>
        C.endOp T B b s κ ⟨r.2.1, r.2.2.1, r.2.2.2.1⟩ *
          C'.endOp T B b t κ' ⟨r.1, r.2.1, r.2.2.2.2⟩ := by
  refine Fintype.linearIndependent_iff.2 fun g hg r₀ => ?_
  obtain ⟨x, y, u, k, j⟩ := r₀
  obtain ⟨c, hx, hc⟩ := exists_label_start B hC' hb' x
  obtain ⟨h₁, h₂⟩ := ends_notMem_vertices hC'
  have hc' : ∀ w ∈ C'.vertices, T.IsAdmissibleAt Γ b.1 c w := fun w hw =>
    hc w (fun h => h₁ (by rwa [← C'.source_eq, ← h])) fun h => h₂ (by rwa [← C'.target_eq, ← h])
  -- the string along `C` can be laid after the one along `C'`
  have key : ∀ κ' c₁,
      C'.endOp T B b t κ' ⟨x, y, j⟩ (EuclideanSpace.single c 1) c₁ ≠ 0 →
      ∑ r : Σ x y u, T.V s y u × T.V t x y, g r *
        (if (⟨y, u, k⟩ : Σ x y, T.V s x y) = ⟨r.2.1, r.2.2.1, r.2.2.2.1⟩ then
          C'.endOp T B b t κ' ⟨r.1, r.2.1, r.2.2.2.2⟩ (EuclideanSpace.single c 1) c₁
            else 0) = 0 := by
    intro κ' c₁ hne
    obtain ⟨c₂, hc₂, hoff, hv, ⟨-, -, hy⟩, -⟩ := exists_of_layOp_apply_ne_zero hC' hne
    have hcc : c₂ = c := by_contra fun h => hc₂ (by simp [h])
    rw [hcc] at hoff
    have hadm : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c₁ w := fun w hw => by
      by_cases hw' : w ∈ C'.vertices
      · exact (hv w hw').1
      have hs : w ≠ C'.source := fun h => (ends_notMem_vertices hC).1 (by
        rwa [hd, ← C'.source_eq, ← h])
      have ht : w ≠ C'.target := fun h => ht (h ▸ hw)
      exact isAdmissibleAt_of_agreeOff hoff hw' hs ht (hc w hs ht)
    have hy' : y = T.dartLabel Γ c₁ (b.1 (Γ.edge C.start.1)) := by
      rw [hd, ← hy, (labels_start hb' _).2.2]
    simp only [← sum_inner_endOp (B := B) (s := s) hC hb hadm (ψ := ⟨y, u, k⟩) hy',
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [← inner_smul_right, ← inner_sum]
    have h := congrArg (fun W => W (EuclideanSpace.single c 1)) (congrFun (congrFun hg κ) κ')
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, sum_apply, smul_apply,
      zero_apply] at h
    exact (congrArg (Inner.inner ℂ _) h).trans (inner_zero_right _)
  have h : ∀ ψ₂, ∑ κ', Inner.inner ℂ
      (C'.endOp T B b t κ' ⟨x, y, j⟩ (EuclideanSpace.single c 1))
      (C'.endOp T B b t κ' ψ₂ (EuclideanSpace.single c 1)) =
        if (⟨x, y, j⟩ : Σ x y, T.V t x y) = ψ₂ then 1 else 0 := by
    intro ψ₂
    rw [sum_inner_endOp (s := t) hC' hb' hc' (ψ := ⟨x, y, j⟩) hx.symm]
    simp
  have hsum : ∑ r : Σ x y u, T.V s y u × T.V t x y,
      (if (⟨y, u, k⟩ : Σ x y, T.V s x y) = ⟨r.2.1, r.2.2.1, r.2.2.2.1⟩ then g r else 0) *
        (if (⟨x, y, j⟩ : Σ x y, T.V t x y) = ⟨r.1, r.2.1, r.2.2.2.2⟩ then 1 else 0) =
          (0 : ℂ) := by
    simp only [← h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ' _ => ?_
    simp only [← inner_smul_right, ← inner_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun c₁ _ => ?_
    by_cases hw : C'.endOp T B b t κ' ⟨x, y, j⟩ (EuclideanSpace.single c 1) c₁ = 0
    · rw [hw, inner_zero_left]
    · refine Eq.trans (congrArg (Inner.inner ℂ _) ?_) (inner_zero_right _)
      refine Eq.trans ?_ (key κ' c₁ hw)
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ite_mul, zero_mul, mul_ite, mul_zero]
  refine Eq.trans ?_ hsum
  rw [Finset.sum_eq_single (⟨x, y, u, k, j⟩ : Σ x y u, T.V s y u × T.V t x y)]
  · simp
  · rintro ⟨x', y', u', k', j'⟩ - hr
    by_cases h₃ : (⟨y, u, k⟩ : Σ x y, T.V s x y) = ⟨y', u', k'⟩
    · by_cases h₄ : (⟨x, y, j⟩ : Σ x y, T.V t x y) = ⟨x', y', j'⟩
      · cases h₃
        cases h₄
        exact absurd rfl hr
      · exact mul_eq_zero_of_right _ (if_neg h₄)
    · exact mul_eq_zero_of_left (if_neg h₃) _
  · simp

end FurtherNotions.BoundaryStrings.StringPath

namespace FurtherTheorems.WalkerWang

universe u v

section Winding

/-- Some iterate of an injective map of a finite type is the identity. -/
private theorem exists_period {α : Type*} [Finite α] {N : α → α} (hN : Function.Injective N) :
    ∃ m, 0 < m ∧ ∀ x, N^[m] x = x := by
  classical
  have key : ∀ (π : Equiv.Perm α) (x : α), (⇑π)^[orderOf π] x = x := fun π x =>
    (congrFun (Equiv.Perm.iterate_eq_pow π _) x).trans
      (DFunLike.congr_fun (pow_orderOf_eq_one π) x)
  have hb : Function.Bijective N := Finite.injective_iff_bijective.1 hN
  exact ⟨orderOf (Equiv.ofBijective N hb), orderOf_pos _, key (Equiv.ofBijective N hb)⟩

/-- Let `N` be a product of two involutions, `J` odd under both, and `W` a weight that is odd under
one. If the weight of one orbit is 1, that of the others is 0, and `J` and `W` are orthogonal, then
`J` vanishes on that orbit. -/
private theorem eq_zero_of_winding {α : Type*} [Fintype α] {c j N : α → α}
    (hc : ∀ x, c (c x) = x) (hj : ∀ x, j (j x) = x) (hN : ∀ x, N x = j (c x)) {J W : α → ℤ}
    (hJc : ∀ x, J (c x) = -J x) (hJj : ∀ x, J (j x) = -J x) (hWj : ∀ x, W (j x) = -W x)
    (h₀ : ∑ x, J x * W x = 0) {s : α} {n : ℕ} (hn : N^[n] s = s)
    (h₁ : ∑ k ∈ Finset.range n, W (N^[k] s) = 1)
    (hcov : ∀ x, ∃ a, (a = s ∨ ∃ l, 0 < l ∧ N^[l] a = a ∧
      ∑ k ∈ Finset.range l, W (N^[k] a) = 0) ∧ ∃ k, N^[k] a = x ∨ N^[k] a = c x) :
    ∀ x k, N^[k] s = x ∨ N^[k] s = c x → J x = 0 := by
  have hinj : Function.Injective N := fun x y h => by
    have h' : j (c x) = j (c y) := (hN x).symm.trans (h.trans (hN y))
    have h'' : c x = c y := (hj _).symm.trans ((congrArg j h').trans (hj _))
    exact (hc _).symm.trans ((congrArg c h'').trans (hc _))
  have hbij : Function.Bijective N := Finite.injective_iff_bijective.1 hinj
  have hmul : ∀ (a : α) (l r : ℕ), N^[l] a = a →
      ∑ k ∈ Finset.range (l * r), W (N^[k] a) = r * ∑ k ∈ Finset.range l, W (N^[k] a) := by
    intro a l r h
    induction r with
    | zero => simp
    | succ r ih =>
      have h' : N^[l * r] a = a := (show Function.IsPeriodicPt N l a from h).mul_const r
      have h'' : ∀ k, N^[l * r + k] a = N^[k] a := fun k => by
        rw [Nat.add_comm, Function.iterate_add_apply, h']
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      simp only [h'']
  obtain ⟨m, hm, hms⟩ : ∃ m, (∀ x, N^[m] x = x) ∧
      ∑ k ∈ Finset.range m, W (N^[k] s) ≠ 0 := by
    obtain ⟨M, hM, hid⟩ := exists_period hinj
    refine ⟨n * M, fun x => (show Function.IsPeriodicPt N M x from hid x).const_mul n, ?_⟩
    rw [hmul s n M hn, h₁, mul_one]
    exact_mod_cast hM.ne'
  obtain ⟨S, hS⟩ : ∃ S : α → ℤ, ∀ x, S x = ∑ k ∈ Finset.range m, W (N^[k] x) :=
    ⟨_, fun _ => rfl⟩
  have hSN : ∀ x, S (N x) = S x := fun x => by
    have h : ∑ k ∈ Finset.range m, W (N^[k] (N x)) + W x =
        ∑ k ∈ Finset.range m, W (N^[k] x) + W (N^[m] x) :=
      (Finset.sum_range_succ' (fun k => W (N^[k] x)) m).symm.trans
        (Finset.sum_range_succ (fun k => W (N^[k] x)) m)
    rw [hm] at h
    rw [hS, hS]
    exact add_right_cancel h
  have hSi : ∀ (k : ℕ) (x : α), S (N^[k] x) = S x := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun x => (ih (N x)).trans (hSN x)
  have hJN : ∀ x, J (N x) = J x := fun x => by rw [hN, hJj, hJc, neg_neg]
  have hJi : ∀ (k : ℕ) (x : α), J (N^[k] x) = J x := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun x => (ih (N x)).trans (hJN x)
  have hanti : ∀ (k : ℕ) (x : α), N^[k] (c (N^[k] x)) = c x := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro x
      have h : N (c (N (N^[k] x))) = c (N^[k] x) := by simp only [hN, hc, hj]
      rw [Function.iterate_succ_apply' N k x, Function.iterate_succ_apply, h, ih]
  have hrefl : ∀ (k : ℕ) (x : α), k ≤ m → N^[m - k] (c x) = c (N^[k] x) := fun k x hk => by
    have h : N^[m - k] (N^[k] (c (N^[k] x))) = c (N^[k] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk, hm]
    rwa [hanti] at h
  have hSc : ∀ x, S (c x) = -S x := fun x => by
    have h : S (N (c x)) = -S (N x) := by
      rw [hS, hS, ← Finset.sum_neg_distrib,
        ← Finset.sum_range_reflect (fun k => W (N^[k] (N (c x)))) m]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have e₁ : N^[m - 1 - k] (N (c x)) = c (N^[k] x) := by
        rw [← Function.iterate_succ_apply, show (m - 1 - k).succ = m - k by omega,
          hrefl k x hk'.le]
      have e₂ : N^[k] (N x) = j (c (N^[k] x)) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hN]
      rw [e₁, e₂, hWj, neg_neg]
    rwa [hSN, hSN] at h
  have hsum : ∑ x, J x * S x = 0 := by
    simp only [hS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine Eq.trans ?_ (((hbij.iterate k).sum_comp fun x => J x * W x).trans h₀)
    exact Finset.sum_congr rfl fun x _ => by simp only [hJi]
  have hpos : ∀ x ∈ Finset.univ, 0 ≤ J x * S x * (J s * S s) := fun x _ => by
    obtain ⟨a, ha, k, hk⟩ := hcov x
    have hT : J x * S x = J a * S a := by
      rcases hk with hk | hk
      · rw [← hk, hJi, hSi]
      · have e₁ : J a = -J x := by rw [← hJi k a, hk, hJc]
        have e₂ : S a = -S x := by rw [← hSi k a, hk, hSc]
        rw [e₁, e₂, neg_mul_neg]
    rw [hT]
    rcases ha with rfl | ⟨l, hl, hla, hl₀⟩
    · exact mul_self_nonneg _
    · have e := hmul a l m hla
      rw [hl₀, mul_zero, Nat.mul_comm l m, hmul a m l (hm a), ← hS] at e
      have hl' : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne'
      rw [(mul_eq_zero.1 e).resolve_left hl', mul_zero, zero_mul]
  have hzero : ∑ x, J x * S x * (J s * S s) = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]
  have hs := (Finset.sum_eq_zero_iff_of_nonneg hpos).1 hzero s (Finset.mem_univ s)
  have hSs : S s ≠ 0 := by rw [hS]; exact hms
  have hJs : J s = 0 := (mul_eq_zero.1 (mul_self_eq_zero.1 hs)).resolve_right hSs
  intro x k hk
  rcases hk with hk | hk
  · rw [← hk, hJi, hJs]
  · have e : J s = -J x := by rw [← hJi k s, hk, hJc]
    rw [hJs] at e
    exact neg_eq_zero.1 e.symm

private theorem sum_iterate {α : Type*} (N : α → α) (W : α → ℤ) : ∀ (n : ℕ) (a : α),
    ((List.iterate N a n).map W).sum = ∑ k ∈ Finset.range n, W (N^[k] a)
  | 0, _ => rfl
  | n + 1, a => Eq.trans (congrArg (fun t => W a + t) (sum_iterate N W n (N a)))
      ((add_comm _ _).trans (Finset.sum_range_succ' (fun k => W (N^[k] a)) n).symm)

private theorem iterate_append {α : Type*} (N : α → α) : ∀ (n : ℕ) (a : α),
    List.iterate N a (n + 1) = List.iterate N a n ++ [N^[n] a]
  | 0, _ => rfl
  | n + 1, a => congrArg (fun l => a :: l) (iterate_append N n (N a))

private theorem sum_odd {α : Type*} [Fintype α] (σ : Equiv.Perm α) {F : α → ℤ}
    (h : ∀ u, F (σ u) = -F u) : ∑ u, F u = 0 := by
  have e := Equiv.sum_comp σ F
  simp only [h, Finset.sum_neg_distrib] at e
  linarith

private theorem sum_three {α : Type*} [Fintype α] [DecidableEq α] {F : α → ℤ} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ e, e ≠ a → e ≠ b → e ≠ c → F e = 0) : ∑ e, F e = F a + F b + F c := by
  have hs : ∑ e ∈ ({a, b, c} : Finset α), F e = ∑ e, F e :=
    Finset.sum_subset (Finset.subset_univ _) fun e _ he => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact h e he.1 he.2.1 he.2.2
  rw [← hs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

/-- Functions that are constant on the classes separate them. -/
private theorem quot_eq {α : Type*} {r : α → α → Prop} {a b : α}
    (h : ∀ g : α → ℤ, (∀ x y, r x y → g x = g y) → g a = g b) :
    Quot.mk r a = Quot.mk r b := by
  classical
  by_contra hne
  have h₂ : (if Quot.mk r a = Quot.mk r a then (1 : ℤ) else 0) =
      if Quot.mk r b = Quot.mk r a then 1 else 0 :=
    h (fun z => if Quot.mk r z = Quot.mk r a then (1 : ℤ) else 0) fun x y hxy =>
      congrArg (fun q => if q = Quot.mk r a then (1 : ℤ) else 0) (Quot.sound hxy)
  rw [if_pos rfl, if_neg fun e => hne e.symm] at h₂
  exact one_ne_zero h₂

end Winding

section Order

variable {n m n' m' : ℕ}

private theorem sum_jumps_below (g : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    ∑ i : Fin n, (if i.1 < k.1 then (1 : ℤ) else 0) * (g i.succ - g i.castSucc) = g k - g 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have h : ∀ i : Fin n, (if i.1 < j.succ.1 then (1 : ℤ) else 0) * (g i.succ - g i.castSucc) =
        (if i.1 < j.castSucc.1 then (1 : ℤ) else 0) * (g i.succ - g i.castSucc) +
          if i = j then g i.succ - g i.castSucc else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have h' : (i.1 < j.succ.1) = (i.1 < j.castSucc.1) := propext (by
          change i.1 < j.1 + 1 ↔ i.1 < j.1
          omega)
        rw [if_neg hij, add_zero]
        simp only [h']
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
    ring

private theorem sum_jumps (g : Fin (n + 1) → ℤ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  rw [← sum_jumps_below g (Fin.last n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (show i.1 < (Fin.last n).1 from i.isLt), one_mul]

/-- The number of old points below a gap between the new ones. -/
private def below (e : Fin n ↪o Fin m) (g : Fin (m + 1)) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun j => (e j).1 < g.1).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩

/-- The lowest gap between the new points in a gap between the old ones. -/
private def above (e : Fin n ↪o Fin m) (g : Fin (n + 1)) : Fin (m + 1) :=
  Fin.cases (motive := fun _ => Fin (m + 1)) 0 (fun j => (e j).succ) g

private theorem above_zero (e : Fin n ↪o Fin m) : above e 0 = 0 := by simp [above]

private theorem above_succ (e : Fin n ↪o Fin m) (j : Fin n) : above e j.succ = (e j).succ := by
  simp [above]

private theorem below_zero (e : Fin n ↪o Fin m) : below e 0 = 0 := Fin.ext (by simp [below])

private theorem below_last (e : Fin n ↪o Fin m) : below e (Fin.last m) = Fin.last n :=
  Fin.ext (by simp [below])

private theorem below_castSucc (e : Fin n ↪o Fin m) (j : Fin n) :
    below e (e j).castSucc = j.castSucc := by
  have h : (Finset.univ.filter fun i => (e i).1 < (e j).1) = Finset.Iio j := by
    ext i
    have hi : (e i).1 < (e j).1 ↔ i < j := show e i < e j ↔ i < j from e.lt_iff_lt
    rw [Finset.mem_filter, Finset.mem_Iio, hi]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  exact Fin.ext ((congrArg Finset.card h).trans (Fin.card_Iio j))

private theorem below_succ (e : Fin n ↪o Fin m) (j : Fin n) : below e (e j).succ = j.succ := by
  have h : (Finset.univ.filter fun i => (e i).1 < (e j).1 + 1) = Finset.Iic j := by
    ext i
    have hi : (e i).1 ≤ (e j).1 ↔ i ≤ j := show e i ≤ e j ↔ i ≤ j from e.le_iff_le
    rw [Finset.mem_filter, Finset.mem_Iic, Nat.lt_succ_iff, hi]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  exact Fin.ext ((congrArg Finset.card h).trans (Fin.card_Iic j))

private theorem below_new (e : Fin n ↪o Fin m) {i : Fin m} (hi : ∀ j, e j ≠ i) :
    below e i.succ = below e i.castSucc := by
  have h : (Finset.univ.filter fun j => (e j).1 < i.succ.1) =
      Finset.univ.filter fun j => (e j).1 < i.castSucc.1 :=
    Finset.filter_congr fun j _ => by
      have hne : (e j).1 ≠ i.1 := fun h => hi j (Fin.ext h)
      change (e j).1 < i.1 + 1 ↔ (e j).1 < i.1
      omega
  exact Fin.ext (congrArg Finset.card h)

private theorem below_above (e : Fin n ↪o Fin m) (g : Fin (n + 1)) : below e (above e g) = g := by
  induction g using Fin.cases with
  | zero => rw [above_zero, below_zero]
  | succ j => rw [above_succ, below_succ]

private theorem below_congr {e : Fin n ↪o Fin m} {e' : Fin n ↪o Fin m'}
    (h : ∀ j, (e j).1 = (e' j).1) {g : Fin (m + 1)} {g' : Fin (m' + 1)} (hg : g.1 = g'.1) :
    (below e g).1 = (below e' g').1 := by
  have hs : (Finset.univ.filter fun j => (e j).1 < g.1) =
      Finset.univ.filter fun j => (e' j).1 < g'.1 :=
    Finset.filter_congr fun j _ => by rw [h, hg]
  exact congrArg Finset.card hs

private theorem below_rev (e : Fin n ↪o Fin m) (e' : Fin n' ↪o Fin m') (hn : n = n')
    (he : ∀ j : Fin n, (e' (Fin.cast hn j.rev)).1 = m - ((e j).1 + 1)) (g : Fin (m + 1))
    (g' : Fin (m' + 1)) (hg : g'.1 = m - g.1) : (below e' g').1 = n - (below e g).1 := by
  subst hn
  have hmem : ∀ j : Fin n, (e' j.rev).1 < g'.1 ↔ ¬(e j).1 < g.1 := fun j => by
    have h₁ : (e' j.rev).1 = m - ((e j).1 + 1) := he j
    have h₂ := (e j).isLt
    have h₃ := g.isLt
    omega
  have h₁ : (Finset.univ.filter fun j => ¬(e j).1 < g.1).card =
      (Finset.univ.filter fun i => (e' i).1 < g'.1).card := by
    refine Finset.card_bij (fun j _ => Fin.rev j) (fun j hj => ?_)
      (fun _ _ _ _ h => Fin.rev_inj.1 h) fun i hi => ⟨i.rev, ?_, Fin.rev_rev i⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem j).2 (Finset.mem_filter.1 hj).2⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem _).1 ?_⟩
      rw [Fin.rev_rev]
      exact (Finset.mem_filter.1 hi).2
  change (Finset.univ.filter fun i => (e' i).1 < g'.1).card =
    n - (Finset.univ.filter fun j => (e j).1 < g.1).card
  rw [← h₁, ← Finset.compl_filter, Finset.card_compl, Fintype.card_fin]

private theorem lt_below (e : Fin n ↪o Fin m) (j : Fin n) (g : Fin (m + 1)) :
    (e j).1 < g.1 ↔ j.1 < (below e g).1 := by
  have hmono : ∀ a b : Fin n, a ≤ b → (e a).1 ≤ (e b).1 := fun a b h =>
    show e a ≤ e b from e.le_iff_le.2 h
  constructor
  · intro h
    have hs : Finset.Iic j ⊆ Finset.univ.filter fun i => (e i).1 < g.1 := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmono _ _ (Finset.mem_Iic.1 hi)).trans_lt h⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iic] at hc
    exact hc
  · intro h
    by_contra hn
    have hs : (Finset.univ.filter fun i => (e i).1 < g.1) ⊆ Finset.Iio j := fun i hi =>
      Finset.mem_Iio.2 (lt_of_not_ge fun hji =>
        hn ((hmono _ _ hji).trans_lt (Finset.mem_filter.1 hi).2))
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    exact absurd h (not_lt_of_ge hc)

/-- A function without jumps at the new points depends only on the gap between the old ones. -/
private theorem apply_above_below {β : Type*} (e : Fin n ↪o Fin m) (g : Fin (m + 1) → β)
    (h : ∀ i, (∀ j, e j ≠ i) → g i.succ = g i.castSucc) (k : Fin (m + 1)) :
    g (above e (below e k)) = g k := by
  induction k using Fin.induction with
  | zero => rw [below_zero, above_zero]
  | succ i ih =>
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [below_succ, above_succ]
    · have hi' : ∀ j, e j ≠ i := fun j hj => hi ⟨j, hj⟩
      rw [below_new e hi', ih, h i hi']

/-- Whether one place on a leg comes before another, as a number. -/
private def lexInd (c : Bool) (i : ℕ) (c' : Bool) (i' : ℕ) : ℤ :=
  if c.toNat < c'.toNat ∨ c.toNat = c'.toNat ∧ i < i' then 1 else 0

private theorem lexInd_self (c : Bool) (i i' : ℕ) :
    lexInd c i c i' = if i < i' then 1 else 0 := by simp [lexInd]

private theorem lexInd_false_true (i i' : ℕ) : lexInd false i true i' = 1 := by simp [lexInd]

private theorem lexInd_true_false (i i' : ℕ) : lexInd true i false i' = 0 := by simp [lexInd]

private theorem toNat_inj {c c' : Bool} (h : c.toNat = c'.toNat) : c = c' := by
  revert h
  cases c <;> cases c' <;> decide

private theorem lex_lt (c c' : Bool) (i i' : ℕ) : toLex (c, i) < toLex (c', i') ↔
    c.toNat < c'.toNat ∨ c.toNat = c'.toNat ∧ i < i' := by
  refine Prod.Lex.toLex_lt_toLex.trans ?_
  cases c <;> cases c' <;> simp

set_option maxHeartbeats 4000000 in
/-- The places on the rim of a disc between two given ones, by their legs and places on these. -/
private theorem arc_coeff {k q cu iu cx ix cy iy lu ly : ℕ} (hk : k ≤ 2) (hq : q ≤ 2)
    (hu : (k = 0 ∧ (cu < cx ∨ cu = cx ∧ iu < ix) ∧ lu = 3) ∨
      (k = 0 ∧ ¬(cu < cx ∨ cu = cx ∧ iu < ix) ∧ lu = 0) ∨ (0 < k ∧ lu = k))
    (hy : (q = 0 ∧ (cy < cx ∨ cy = cx ∧ iy < ix) ∧ ly = 3) ∨
      (q = 0 ∧ ¬(cy < cx ∨ cy = cx ∧ iy < ix) ∧ ly = 0) ∨ (0 < q ∧ ly = q))
    (hne : ¬(q = 0 ∧ cy = cx ∧ iy = ix)) :
    (if ¬(k = 0 ∧ cu = cx ∧ iu = ix) ∧
        (lu < ly ∨ lu = ly ∧ (cu < cy ∨ cu = cy ∧ iu < iy)) then (1 : ℤ) else 0) =
      (if k = q then 1 else 0) * (if cu < cy ∨ cu = cy ∧ iu < iy then 1 else 0) -
        (if k = 0 then 1 else 0) * (if cu < cx ∨ cu = cx ∧ iu < ix + 1 then 1 else 0) +
        ((if k < q then 1 else 0) +
          if q = 0 ∧ (cy < cx ∨ cy = cx ∧ iy < ix) then 1 else 0) := by
  split_ifs <;> omega

/-- The sum of the jumps along the three legs of a vertex. -/
private theorem legs_total {s H X M Z : ℕ → ℤ} {q : ℕ} {p : Prop} [Decidable p] (hq : q ≤ 2)
    (h : ∀ k ≤ 2, s k = (if k = q then (1 : ℤ) else 0) * H k -
      (if k = 0 then (1 : ℤ) else 0) * X k +
        ((if k < q then (1 : ℤ) else 0) + if q = 0 ∧ p then (1 : ℤ) else 0) * M k)
    (hM : ∀ k ≤ 2, M k = Z (k + 1) - Z k) (hZ : Z 3 = Z 0) :
    s 0 + s 1 + s 2 = H q + Z q - (X 0 + Z 0) := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have m0 : M 0 = Z 1 - Z 0 := hM 0 (by omega)
  have m1 : M 1 = Z 2 - Z 1 := hM 1 (by omega)
  have m2 : M 2 = Z 3 - Z 2 := hM 2 (by omega)
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · by_cases hp : p
    · simp [hp] at h0 h1 h2
      linarith
    · simp [hp] at h0 h1 h2
      linarith
  · simp at h0 h1 h2
    linarith
  · simp at h0 h1 h2
    linarith

end Order

section Leg

variable {a b : Bool → ℕ} (f : ∀ c, Fin (a c) ↪o Fin (b c)) (G : ∀ c, Fin (a c + 1) → ℤ)

/-- A weighted sum of the jumps of a function along a leg. -/
private def legSum (φ : Bool → ℕ → ℤ) : ℤ :=
  ∑ c, ∑ i : Fin (a c), φ c (f c i).1 * (G c i.succ - G c i.castSucc)

private theorem legSum_lin (r s t : ℤ) (φ ψ : Bool → ℕ → ℤ) :
    legSum f G (fun c m => r * φ c m - s * ψ c m + t) =
      r * legSum f G φ - s * legSum f G ψ + t * legSum f G (fun _ _ => 1) := by
  simp only [legSum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem legSum_one (hG : G false (Fin.last _) = G true 0) :
    legSum f G (fun _ _ => 1) = G true (Fin.last _) - G false 0 := by
  simp only [legSum, one_mul]
  rw [Fintype.sum_bool, sum_jumps (G true), sum_jumps (G false), hG]
  ring

private theorem legSum_lex (hG : G false (Fin.last _) = G true 0) (c : Bool) (K : Fin (b c + 1)) :
    legSum f G (fun c' m => lexInd c' m c K.1) = G c (below (f c) K) - G false 0 := by
  have hself : ∀ (c : Bool) (K : Fin (b c + 1)),
      ∑ i : Fin (a c), lexInd c (f c i).1 c K.1 * (G c i.succ - G c i.castSucc) =
        G c (below (f c) K) - G c 0 := fun c K => by
    rw [← sum_jumps_below (G c) (below (f c) K)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lexInd_self, if_congr (lt_below (f c) i K) rfl rfl]
  simp only [legSum]
  rw [Fintype.sum_bool]
  cases c with
  | false =>
    rw [hself false K]
    simp only [lexInd_true_false, zero_mul, Finset.sum_const_zero, zero_add]
  | true =>
    rw [hself true K]
    simp only [lexInd_false_true, one_mul]
    rw [sum_jumps (G false), hG]
    ring

end Leg

section Points

variable {D : Type*} {N : D → Bool → Bool → ℕ}

private theorem point_eq {d : D} {t c c' : Bool} {i : Fin (N d c t)} {i' : Fin (N d c' t)}
    (h : c.toNat = c'.toNat) (h' : i.1 = i'.1) :
    (⟨d, c, t, i⟩ : (d : D) × (c : Bool) × (top : Bool) × Fin (N d c top)) = ⟨d, c', t, i'⟩ := by
  obtain rfl := toNat_inj h
  obtain rfl := Fin.ext h'
  rfl

private theorem point_ext {d d' : D} {c t : Bool} {i : Fin (N d c t)} {i' : Fin (N d' c t)}
    (h : d = d') (h' : i.1 = i'.1) :
    (⟨d, c, t, i⟩ : (d : D) × (c : Bool) × (top : Bool) × Fin (N d c top)) = ⟨d', c, t, i'⟩ := by
  subst h
  obtain rfl := Fin.ext h'
  rfl

private theorem sum_points [Fintype D]
    (F : ((d : D) × (c : Bool) × (top : Bool) × Fin (N d c top)) → ℤ) (t : Bool)
    (h : ∀ u, u.2.2.1 ≠ t → F u = 0) :
    ∑ u, F u = ∑ d, ∑ c, ∑ i : Fin (N d c t), F ⟨d, c, t, i⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_sigma]
  exact Fintype.sum_eq_single t fun top ht => Finset.sum_eq_zero fun i _ => h _ ht

/-- The sign of a sheet. -/
private def sgn : Bool → ℤ
  | true => 1
  | false => -1

private theorem sgn_not (t : Bool) : sgn (!t) = -sgn t := by cases t <;> rfl

private theorem sgn_ne (t : Bool) : sgn t ≠ 0 := by cases t <;> decide

private theorem sum_jump_weight [Fintype D]
    (g : ((d : D) × (c : Bool) × (top : Bool) × Fin (N d c top + 1)) → ℤ) (v : D → ℤ)
    (hgap : ∀ d, g ⟨d, false, true, Fin.last _⟩ - g ⟨d, false, true, 0⟩ =
      g ⟨d, false, false, Fin.last _⟩ - g ⟨d, false, false, 0⟩) :
    ∑ x : (d : D) × (c : Bool) × (top : Bool) × Fin (N d c top),
      sgn x.2.2.1 * (g ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ -
        g ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.castSucc⟩) * (bif x.2.1 then 0 else v x.1) = 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun d _ => ?_
  have h : ∀ t, ∑ i : Fin (N d false t),
      sgn t * (g ⟨d, false, t, i.succ⟩ - g ⟨d, false, t, i.castSucc⟩) * v d =
        sgn t * v d * (g ⟨d, false, t, Fin.last _⟩ - g ⟨d, false, t, 0⟩) := fun t => by
    rw [← sum_jumps (fun i => g ⟨d, false, t, i⟩), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Fintype.sum_sigma, Fintype.sum_bool, cond_true, cond_false, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, h]
  rw [hgap d]
  simp only [sgn]
  ring

end Points

section Surface

open FurtherNotions.WalkerWang (mapPoint)

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P Q : Type*}

private theorem rot_three (h : Γ.IsTrivalent) (d : D) :
    Γ.rot (Γ.rot (Γ.rot d)) = d ∧ Γ.rot d ≠ d := by
  first
  | exact h d
  | exact ⟨(h d).2, (h d).1⟩
  | exact ⟨DFunLike.congr_fun h.1 d, h.2 d⟩
  | (unfold CombinatorialMapB.IsTrivalent at h; grind)

private theorem eq_of_vert (h3 : ∀ d, Γ.rot (Γ.rot (Γ.rot d)) = d) {d e : D}
    (h : Γ.vert d = Γ.vert e) : e = d ∨ e = Γ.rot d ∨ e = Γ.rot (Γ.rot d) := by
  have key : ∀ (i : ℤ) (d : D), (Γ.rot ^ i) d = d ∨ (Γ.rot ^ i) d = Γ.rot d ∨
      (Γ.rot ^ i) d = Γ.rot (Γ.rot d) := by
    intro i
    refine Int.induction_on i ?_ (fun n ih => ?_) (fun n ih => ?_)
    · intro d
      exact Or.inl (by rw [zpow_zero, Equiv.Perm.one_apply])
    · intro d
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      rcases ih (Γ.rot d) with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (h.trans (h3 d))
    · intro d
      have e' : Γ.rot⁻¹ d = Γ.rot (Γ.rot d) := Equiv.Perm.inv_eq_iff_eq.2 (h3 d).symm
      rw [zpow_sub_one, Equiv.Perm.mul_apply, e']
      rcases ih (Γ.rot (Γ.rot d)) with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (h.trans (h3 d))
      · exact Or.inr (Or.inl (h.trans (congrArg Γ.rot (h3 d))))
  obtain ⟨i, hi⟩ := (Γ.vert_eq_iff d e).1 h
  rw [← hi]
  exact key i d

private theorem vert_iterate (k : ℕ) (d : D) : Γ.vert ((⇑Γ.rot)^[k] d) = Γ.vert d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h : Γ.vert ((⇑Γ.rot)^[k] d) = Γ.vert (Γ.rot ((⇑Γ.rot)^[k] d)) :=
      (Γ.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩
    exact h.symm.trans ih

private theorem sidePoints_flip (mid : E → Bool → ℕ) (corner : D → ℕ) (d : D) (t : Bool) :
    Γ.sidePoints mid corner (Γ.flip d) false t = Γ.sidePoints mid corner d false t :=
  congrArg (fun e => mid e t) ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)).symm

private theorem join_join {mid : E → Bool → ℕ} {corner : D → ℕ} (x : Γ.SidePoint mid corner) :
    CombinatorialMapB.joinPoint (CombinatorialMapB.joinPoint x) = x := by
  obtain ⟨d, c, t, i⟩ := x
  cases c
  · refine point_ext (N := Γ.sidePoints mid corner) (Γ.flip_flip d) ?_
    have h := sidePoints_flip (Γ := Γ) mid corner d t
    have hi := i.isLt
    change Γ.sidePoints mid corner (Γ.flip d) false t -
      (Γ.sidePoints mid corner d false t - (i.1 + 1) + 1) = i.1
    omega
  · cases t <;> rfl

/-- The leg of a place, and how many legs are passed on the way to it. -/
private def LegSpec (k cu iu cx ix lu : ℕ) : Prop :=
  (k = 0 ∧ (cu < cx ∨ cu = cx ∧ iu < ix) ∧ lu = 3) ∨
    (k = 0 ∧ ¬(cu < cx ∨ cu = cx ∧ iu < ix) ∧ lu = 0) ∨ (0 < k ∧ lu = k)

private theorem legsPassed_spec {mid : E → Bool → ℕ} {corner : D → ℕ}
    (h3 : ∀ d, Γ.rot (Γ.rot (Γ.rot d)) = d) (h1 : ∀ d, Γ.rot d ≠ d)
    (x u : Γ.SidePoint mid corner) {k : ℕ} (hk : k ≤ 2) (hu : u.1 = (⇑Γ.rot)^[k] x.1) :
    LegSpec k u.2.1.toNat u.2.2.2.1 x.2.1.toNat x.2.2.2.1 (CombinatorialMapB.legsPassed x u) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have hu : x.1 = u.1 := hu.symm
    by_cases h : toLex (u.2.1, u.2.2.2.1) < toLex (x.2.1, x.2.2.2.1)
    · refine Or.inl ⟨rfl, (lex_lt _ _ _ _).1 h, ?_⟩
      unfold CombinatorialMapB.legsPassed
      rw [if_pos hu, if_pos h]
    · refine Or.inr (Or.inl ⟨rfl, fun h' => h ((lex_lt _ _ _ _).2 h'), ?_⟩)
      unfold CombinatorialMapB.legsPassed
      rw [if_pos hu, if_neg h]
  · have hu : Γ.rot x.1 = u.1 := hu.symm
    have hne : ¬x.1 = u.1 := fun h => h1 x.1 (hu.trans h.symm)
    refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    unfold CombinatorialMapB.legsPassed
    rw [if_neg hne, if_pos hu]
  · have hu : Γ.rot (Γ.rot x.1) = u.1 := hu.symm
    have hne : ¬x.1 = u.1 := fun h =>
      h1 x.1 ((congrArg Γ.rot (hu.trans h.symm)).symm.trans (h3 x.1))
    have hne' : ¬Γ.rot x.1 = u.1 := fun h => h1 (Γ.rot x.1) (hu.trans h.symm)
    refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    unfold CombinatorialMapB.legsPassed
    rw [if_neg hne, if_neg hne']

private theorem arc_lt {mid : E → Bool → ℕ} {corner : D → ℕ} (x u y : Γ.SidePoint mid corner) :
    CombinatorialMapB.arcPosition x u < CombinatorialMapB.arcPosition x y ↔
      CombinatorialMapB.legsPassed x u < CombinatorialMapB.legsPassed x y ∨
        CombinatorialMapB.legsPassed x u = CombinatorialMapB.legsPassed x y ∧
          (u.2.1.toNat < y.2.1.toNat ∨ u.2.1.toNat = y.2.1.toNat ∧ u.2.2.2.1 < y.2.2.2.1) := by
  unfold CombinatorialMapB.arcPosition
  refine Prod.Lex.toLex_lt_toLex.trans ?_
  exact or_congr Iff.rfl (and_congr Iff.rfl (lex_lt _ _ _ _))

/-- The gap after a point. -/
private def hiGap (K : PlaquetteCurves Γ P) (x : Γ.SidePoint K.mid K.corner) : K.Gap :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩

/-- The gap before a point. -/
private def loGap (K : PlaquetteCurves Γ P) (x : Γ.SidePoint K.mid K.corner) : K.Gap :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.castSucc⟩

/-- The jump of a function at a point. -/
private def jump (K : PlaquetteCurves Γ P) (g : K.Gap → ℤ) (x : Γ.SidePoint K.mid K.corner) : ℤ :=
  g (hiGap K x) - g (loGap K x)

private theorem gap_ext {K : PlaquetteCurves Γ P} {d : D} {c t : Bool}
    {i j : Fin (Γ.sidePoints K.mid K.corner d c t + 1)} (h : i.1 = j.1) :
    (⟨d, c, t, i⟩ : K.Gap) = ⟨d, c, t, j⟩ := by
  obtain rfl := Fin.ext h
  rfl

private theorem jump_chord {K : PlaquetteCurves Γ P} {g : K.Gap → ℤ}
    (hg : ∀ a b, K.AreAdjacent a b → g a = g b) (x : Γ.SidePoint K.mid K.corner) :
    jump K g (K.chord x) = -jump K g x := by
  have h : ∀ v, g (hiGap K v) = g (loGap K (K.chord v)) := fun v =>
    hg _ _ (Or.inr (Or.inr (Or.inr ⟨v, rfl, rfl⟩)))
  have h₁ := h x
  have h₂ := h (K.chord x)
  rw [K.chord_chord] at h₂
  unfold jump
  rw [h₂, h₁]
  ring

private theorem jump_join {K : PlaquetteCurves Γ P} {g : K.Gap → ℤ}
    (hg : ∀ a b, K.AreAdjacent a b → g a = g b) (x : Γ.SidePoint K.mid K.corner) :
    sgn (CombinatorialMapB.joinPoint x).2.2.1 * jump K g (CombinatorialMapB.joinPoint x) =
      -(sgn x.2.2.1 * jump K g x) := by
  obtain ⟨d, c, t, i⟩ := x
  cases c
  · have hi := i.isLt
    have e₁ : hiGap K (CombinatorialMapB.joinPoint ⟨d, false, t, i⟩) =
        K.joinGap (loGap K ⟨d, false, t, i⟩) := by
      refine gap_ext ?_
      change Γ.sidePoints K.mid K.corner d false t - (i.1 + 1) + 1 =
        Γ.sidePoints K.mid K.corner d false t + 1 - (i.1 + 1)
      omega
    have e₂ : loGap K (CombinatorialMapB.joinPoint ⟨d, false, t, i⟩) =
        K.joinGap (hiGap K ⟨d, false, t, i⟩) := by
      refine gap_ext ?_
      change Γ.sidePoints K.mid K.corner d false t - (i.1 + 1) =
        Γ.sidePoints K.mid K.corner d false t + 1 - (i.1 + 1 + 1)
      omega
    have h₁ := hg _ _ (Or.inl e₁)
    have h₂ := hg _ _ (Or.inl e₂)
    change sgn t * (g (hiGap K (CombinatorialMapB.joinPoint ⟨d, false, t, i⟩)) -
      g (loGap K (CombinatorialMapB.joinPoint ⟨d, false, t, i⟩))) =
        -(sgn t * (g (hiGap K ⟨d, false, t, i⟩) - g (loGap K ⟨d, false, t, i⟩)))
    rw [← h₁, ← h₂]
    ring
  · have h₁ : g (hiGap K ⟨d, true, t, i⟩) =
        g (hiGap K (CombinatorialMapB.joinPoint ⟨d, true, t, i⟩)) := hg _ _ (Or.inl rfl)
    have h₂ : g (loGap K ⟨d, true, t, i⟩) =
        g (loGap K (CombinatorialMapB.joinPoint ⟨d, true, t, i⟩)) := hg _ _ (Or.inl rfl)
    change sgn (!t) * (g (hiGap K (CombinatorialMapB.joinPoint ⟨d, true, t, i⟩)) -
      g (loGap K (CombinatorialMapB.joinPoint ⟨d, true, t, i⟩))) =
        -(sgn t * (g (hiGap K ⟨d, true, t, i⟩) - g (loGap K ⟨d, true, t, i⟩)))
    rw [← h₁, ← h₂, sgn_not]
    ring

/-- The weight of a point: that of the edge which the curve runs along there. -/
private def wt {mid : E → Bool → ℕ} {corner : D → ℕ} (w : D → ℤ) (x : Γ.SidePoint mid corner) :
    ℤ :=
  bif x.2.1 then 0 else w x.1 - w (Γ.flip x.1)

private theorem wt_join {mid : E → Bool → ℕ} {corner : D → ℕ} (w : D → ℤ)
    (x : Γ.SidePoint mid corner) : wt w (CombinatorialMapB.joinPoint x) = -wt w x := by
  obtain ⟨d, c, t, i⟩ := x
  cases c
  · change w (Γ.flip d) - w (Γ.flip (Γ.flip d)) = -(w d - w (Γ.flip d))
    rw [Γ.flip_flip]
    ring
  · exact neg_zero.symm

private theorem sum_countP {mid : E → Bool → ℕ} {corner : D → ℕ} (w : D → ℤ)
    (l : List (Γ.SidePoint mid corner)) :
    ∑ d, w d * ((l.countP (fun x => decide (x.2.1 = false ∧ x.1 = d)) : ℤ) -
      (l.countP (fun x => decide (x.2.1 = false ∧ x.1 = Γ.flip d)) : ℤ)) =
        (l.map (wt w)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : ∑ d, w d * ((if decide (x.2.1 = false ∧ x.1 = d) = true then (1 : ℤ) else 0) -
        if decide (x.2.1 = false ∧ x.1 = Γ.flip d) = true then (1 : ℤ) else 0) = wt w x := by
      obtain ⟨e, c, t, i⟩ := x
      have hflip : ∀ d, e = Γ.flip d ↔ Γ.flip e = d := fun d =>
        ⟨fun h => by rw [h, Γ.flip_flip], fun h => by rw [← h, Γ.flip_flip]⟩
      cases c
      · simp [wt, hflip, mul_sub, Finset.sum_sub_distrib]
      · simp [wt]
    rw [List.map_cons, List.sum_cons, ← ih, ← hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [List.countP_cons, List.countP_cons]
    push_cast
    ring

variable {L : PlaquetteCurves Γ P} {R : PlaquetteCurves Γ Q} {i : P → Q}
  {f : (d : D) → (c top : Bool) → Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints R.mid R.corner d c top)}

set_option maxHeartbeats 2000000 in
/-- A locally constant function has the same value at both ends of a chord that crosses none. -/
private theorem arc_core (hf : IsSubsystem i L R f) {g : L.Gap → ℤ}
    (hg : ∀ a b, L.AreAdjacent a b → g a = g b) {d e : D} {c c' t : Bool}
    {n : Fin (Γ.sidePoints R.mid R.corner d c t)} {m : Fin (Γ.sidePoints R.mid R.corner e c' t)}
    (hxy : R.chord ⟨d, c, t, n⟩ = ⟨e, c', t, m⟩) (hx : ∀ u, mapPoint f u ≠ ⟨d, c, t, n⟩) :
    g ⟨d, c, t, below (f d c t) n.succ⟩ = g ⟨e, c', t, below (f e c' t) m.castSucc⟩ := by
  classical
  have h3 : ∀ d, Γ.rot (Γ.rot (Γ.rot d)) = d := fun d => (rot_three L.trivalent d).1
  have h1 : ∀ d, Γ.rot d ≠ d := fun d => (rot_three L.trivalent d).2
  -- the old points between the ends of the chord
  obtain ⟨I, hI⟩ : ∃ I : Γ.SidePoint L.mid L.corner → Prop, ∀ u, I u ↔
      Γ.vert u.1 = Γ.vert d ∧ u.2.2.1 = t ∧
        CombinatorialMapB.arcPosition (⟨d, c, t, n⟩ : Γ.SidePoint R.mid R.corner) (mapPoint f u) <
          CombinatorialMapB.arcPosition (⟨d, c, t, n⟩ : Γ.SidePoint R.mid R.corner)
            ⟨e, c', t, m⟩ := ⟨_, fun _ => Iff.rfl⟩
  have hIc : ∀ u, I u → I (L.chord u) := fun u h => by
    obtain ⟨h₁, h₂, h₃⟩ := (hI u).1 h
    refine (hI _).2 ⟨(L.chord_vert u).trans h₁, (L.chord_sheet u).trans h₂, ?_⟩
    have h₄ := R.noncrossing ⟨d, c, t, n⟩ (mapPoint f u) h₁ h₂ (hx u)
    rw [hxy] at h₄
    rw [hf.1 u]
    exact h₄ h₃
  have hIc' : ∀ u, I (L.chord u) → I u := fun u h => by
    have h' := hIc _ h
    rwa [L.chord_chord] at h'
  have hT : ∑ u : (d : D) × (c : Bool) × (top : Bool) × Fin (Γ.sidePoints L.mid L.corner d c top),
      (if I u then (1 : ℤ) else 0) * jump L g u = 0 := by
    refine sum_odd L.chord fun u => ?_
    change (if I (L.chord u) then (1 : ℤ) else 0) * jump L g (L.chord u) =
      -((if I u then (1 : ℤ) else 0) * jump L g u)
    rw [jump_chord hg, mul_neg]
    by_cases hu : I u
    · rw [if_pos hu, if_pos (hIc u hu)]
    · rw [if_neg hu, if_neg fun h => hu (hIc' u h)]
  have hT' := (sum_points (N := Γ.sidePoints L.mid L.corner)
    (fun u => (if I u then (1 : ℤ) else 0) * jump L g u) t fun u hu =>
      mul_eq_zero_of_left (if_neg fun h => hu ((hI u).1 h).2.1) _).symm.trans hT
  obtain ⟨s, hs⟩ : ∃ s : D → ℤ, ∀ e, s e =
      ∑ b, ∑ k : Fin (Γ.sidePoints L.mid L.corner e b t),
        (if I ⟨e, b, t, k⟩ then (1 : ℤ) else 0) * jump L g ⟨e, b, t, k⟩ := ⟨_, fun _ => rfl⟩
  have hsum : ∑ e, s e = 0 := (Finset.sum_congr rfl fun e _ => hs e).trans hT'
  have hthree : ∑ e, s e = s d + s (Γ.rot d) + s (Γ.rot (Γ.rot d)) := by
    refine sum_three (h1 d).symm (fun h => h1 d ?_) (h1 (Γ.rot d)).symm fun e h₁ h₂ h₃ => ?_
    · exact (congrArg Γ.rot h).trans (h3 d)
    · rw [hs]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ =>
        mul_eq_zero_of_left (if_neg fun h => ?_) _
      rcases eq_of_vert h3 ((hI _).1 h).1.symm with h' | h' | h'
      · exact h₁ h'
      · exact h₂ h'
      · exact h₃ h'
  -- the leg on which the chord ends
  have hev : Γ.vert d = Γ.vert e := by
    have h := R.chord_vert ⟨d, c, t, n⟩
    rw [hxy] at h
    exact h.symm
  obtain ⟨q, hq, hqe⟩ : ∃ q, q ≤ 2 ∧ e = (⇑Γ.rot)^[q] d := by
    rcases eq_of_vert h3 hev with h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  subst hqe
  have hne : ¬(q = 0 ∧ c'.toNat = c.toNat ∧ m.1 = n.1) := by
    rintro ⟨rfl, h₁, h₂⟩
    exact R.chord_ne _ (hxy.trans
      (point_eq (N := Γ.sidePoints R.mid R.corner) (d := d) h₁ h₂))
  have hly : LegSpec q c'.toNat m.1 c.toNat n.1 (CombinatorialMapB.legsPassed
      (⟨d, c, t, n⟩ : Γ.SidePoint R.mid R.corner) ⟨(⇑Γ.rot)^[q] d, c', t, m⟩) :=
    legsPassed_spec h3 h1 ⟨d, c, t, n⟩ ⟨(⇑Γ.rot)^[q] d, c', t, m⟩ hq rfl
  have hnew : ∀ (b : Bool) (j : Fin (Γ.sidePoints L.mid L.corner d b t)),
      ¬(b.toNat = c.toNat ∧ (f d b t j).1 = n.1) := fun b j h =>
    hx ⟨d, b, t, j⟩ (point_eq (N := Γ.sidePoints R.mid R.corner) h.1 h.2)
  obtain ⟨S, hS⟩ : ∃ S : (Bool → ℕ → ℤ) → D → ℤ, ∀ φ e, S φ e =
      legSum (fun b => f e b t) (fun b j => g ⟨e, b, t, j⟩) φ :=
    ⟨fun φ e => legSum (fun b => f e b t) (fun b j => g ⟨e, b, t, j⟩) φ, fun _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : D → ℤ, ∀ e, Z e = g ⟨e, false, t, 0⟩ :=
    ⟨fun e => g ⟨e, false, t, 0⟩, fun _ => rfl⟩
  have hG : ∀ e, g ⟨e, false, t, Fin.last _⟩ = g ⟨e, true, t, 0⟩ := fun e =>
    hg _ _ (Or.inr (Or.inl ⟨e, t, rfl, rfl⟩))
  have hG' : ∀ e, g ⟨e, true, t, Fin.last _⟩ = g ⟨Γ.rot e, false, t, 0⟩ := fun e =>
    hg _ _ (Or.inr (Or.inr (Or.inl ⟨e, t, rfl, rfl⟩)))
  have hleg : ∀ k ≤ 2, s ((⇑Γ.rot)^[k] d) =
      (if k = q then (1 : ℤ) else 0) * S (fun b a => lexInd b a c' m.1) ((⇑Γ.rot)^[k] d) -
        (if k = 0 then (1 : ℤ) else 0) * S (fun b a => lexInd b a c (n.1 + 1)) ((⇑Γ.rot)^[k] d) +
        ((if k < q then (1 : ℤ) else 0) +
          if q = 0 ∧ (c'.toNat < c.toNat ∨ c'.toNat = c.toNat ∧ m.1 < n.1) then (1 : ℤ) else 0) *
            S (fun _ _ => 1) ((⇑Γ.rot)^[k] d) := by
    intro k hk
    rw [hs, hS, hS, hS]
    refine Eq.trans ?_ (legSum_lin _ _ _ _ _ _ _)
    unfold legSum
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    refine congrArg₂ (fun a b : ℤ => a * b) ?_ rfl
    have hlu : LegSpec k b.toNat (f ((⇑Γ.rot)^[k] d) b t j).1 c.toNat n.1
        (CombinatorialMapB.legsPassed (⟨d, c, t, n⟩ : Γ.SidePoint R.mid R.corner)
          (mapPoint f ⟨(⇑Γ.rot)^[k] d, b, t, j⟩)) :=
      legsPassed_spec h3 h1 ⟨d, c, t, n⟩ (mapPoint f ⟨(⇑Γ.rot)^[k] d, b, t, j⟩) hk rfl
    have hc := arc_coeff hk hq hlu hly hne
    refine Eq.trans ?_ hc
    refine if_congr ⟨fun h => ⟨?_, (arc_lt _ _ _).1 ((hI _).1 h).2.2⟩, fun h =>
      (hI _).2 ⟨vert_iterate k d, rfl, (arc_lt _ _ _).2 h.2⟩⟩ rfl rfl
    rintro ⟨rfl, h'⟩
    exact hnew b j h'
  have hM : ∀ k ≤ 2, S (fun _ _ => 1) ((⇑Γ.rot)^[k] d) =
      Z ((⇑Γ.rot)^[k + 1] d) - Z ((⇑Γ.rot)^[k] d) := by
    intro k _
    rw [Function.iterate_succ_apply', hS, hZ, hZ, ← hG']
    exact legSum_one _ _ (hG _)
  have htot : s d + s (Γ.rot d) + s (Γ.rot (Γ.rot d)) =
      S (fun b a => lexInd b a c' m.1) ((⇑Γ.rot)^[q] d) + Z ((⇑Γ.rot)^[q] d) -
        (S (fun b a => lexInd b a c (n.1 + 1)) d + Z d) :=
    legs_total (s := fun k => s ((⇑Γ.rot)^[k] d))
      (H := fun k => S (fun b a => lexInd b a c' m.1) ((⇑Γ.rot)^[k] d))
      (X := fun k => S (fun b a => lexInd b a c (n.1 + 1)) ((⇑Γ.rot)^[k] d))
      (M := fun k => S (fun _ _ => 1) ((⇑Γ.rot)^[k] d))
      (Z := fun k => Z ((⇑Γ.rot)^[k] d)) hq hleg hM (congrArg Z (h3 d))
  have hH : S (fun b a => lexInd b a c' m.1) ((⇑Γ.rot)^[q] d) =
      g ⟨(⇑Γ.rot)^[q] d, c', t, below (f ((⇑Γ.rot)^[q] d) c' t) m.castSucc⟩ -
        Z ((⇑Γ.rot)^[q] d) := by
    rw [hS, hZ]
    exact legSum_lex (fun b => f ((⇑Γ.rot)^[q] d) b t)
      (fun b j => g ⟨(⇑Γ.rot)^[q] d, b, t, j⟩) (hG _) c' m.castSucc
  have hX : S (fun b a => lexInd b a c (n.1 + 1)) d =
      g ⟨d, c, t, below (f d c t) n.succ⟩ - Z d := by
    rw [hS, hZ]
    exact legSum_lex (fun b => f d b t) (fun b j => g ⟨d, b, t, j⟩) (hG _) c n.succ
  rw [← hthree, hsum, hH, hX] at htot
  linarith

variable (L R f) in
/-- The gap between the old points that contains a gap between the new ones. -/
private def lower (a : R.Gap) : L.Gap :=
  ⟨a.1, a.2.1, a.2.2.1, below (f a.1 a.2.1 a.2.2.1) a.2.2.2⟩

variable (L R f) in
/-- A gap between the new points in a gap between the old ones. -/
private def raise (a : L.Gap) : R.Gap :=
  ⟨a.1, a.2.1, a.2.2.1, above (f a.1 a.2.1 a.2.2.1) a.2.2.2⟩

private theorem lower_raise (a : L.Gap) : lower L R f (raise L R f a) = a := by
  obtain ⟨d, c, t, k⟩ := a
  exact gap_ext (congrArg Fin.val (below_above (f d c t) k))

private theorem lower_last (d : D) (c t : Bool) :
    lower L R f ⟨d, c, t, Fin.last _⟩ = ⟨d, c, t, Fin.last _⟩ :=
  gap_ext (congrArg Fin.val (below_last (f d c t)))

private theorem lower_zero (d : D) (c t : Bool) :
    lower L R f ⟨d, c, t, 0⟩ = ⟨d, c, t, 0⟩ :=
  gap_ext (congrArg Fin.val (below_zero (f d c t)))

private theorem lower_hi (u : Γ.SidePoint L.mid L.corner) :
    lower L R f (hiGap R (mapPoint f u)) = hiGap L u :=
  gap_ext (congrArg Fin.val (below_succ (f u.1 u.2.1 u.2.2.1) u.2.2.2))

private theorem lower_lo (u : Γ.SidePoint L.mid L.corner) :
    lower L R f (loGap R (mapPoint f u)) = loGap L u :=
  gap_ext (congrArg Fin.val (below_castSucc (f u.1 u.2.1 u.2.2.1) u.2.2.2))

private theorem rev_val {m : ℕ} (k : Fin (m + 1)) : k.rev.1 = m - k.1 := by
  have h := Fin.val_rev k
  omega

private theorem lower_join (hf : IsSubsystem i L R f) (a : R.Gap) :
    lower L R f (R.joinGap a) = L.joinGap (lower L R f a) := by
  obtain ⟨d, c, t, k⟩ := a
  cases c
  · have hn := (sidePoints_flip (Γ := Γ) L.mid L.corner d t).symm
    have hr := (sidePoints_flip (Γ := Γ) R.mid R.corner d t).symm
    have key := below_rev (f d false t) (f (Γ.flip d) false t) hn
      (fun j => congrArg (fun z : Γ.SidePoint R.mid R.corner => z.2.2.2.1)
        (hf.2.1 ⟨d, false, t, j⟩)) k (Fin.cast (congrArg (· + 1) hr) k.rev) (rev_val k)
    refine gap_ext ?_
    exact key.trans (rev_val (below (f d false t) k)).symm
  · have key := below_congr (n := L.corner d) (m := R.corner d) (m' := R.corner d)
      (e := f d true (!t)) (e' := f d true t)
      (fun j => congrArg (fun z : Γ.SidePoint R.mid R.corner => z.2.2.2.1)
        (hf.2.1 ⟨d, true, t, j⟩)) (g := k) (g' := k) rfl
    refine gap_ext ?_
    exact key

private theorem arc_eq (hf : IsSubsystem i L R f) {g : L.Gap → ℤ}
    (hg : ∀ a b, L.AreAdjacent a b → g a = g b) (x : Γ.SidePoint R.mid R.corner)
    (hx : ∀ u, mapPoint f u ≠ x) :
    g (lower L R f (hiGap R x)) = g (lower L R f (loGap R (R.chord x))) := by
  obtain ⟨d, c, t, n⟩ := x
  obtain ⟨y, hy⟩ : ∃ y, R.chord ⟨d, c, t, n⟩ = y := ⟨_, rfl⟩
  have ht := R.chord_sheet ⟨d, c, t, n⟩
  rw [hy] at ht ⊢
  obtain ⟨e, c', t', m⟩ := y
  have ht' : t' = t := ht
  clear ht
  subst ht'
  exact arc_core hf hg hy hx

private theorem lower_adjacent (hf : IsSubsystem i L R f) (a b : R.Gap)
    (h : R.AreAdjacent a b) :
    Quot.mk L.AreAdjacent (lower L R f a) = Quot.mk L.AreAdjacent (lower L R f b) := by
  rcases h with rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact Quot.sound (Or.inl (lower_join hf a))
  · exact Quot.sound (Or.inr (Or.inl ⟨d, t, lower_last _ _ _, lower_zero _ _ _⟩))
  · exact Quot.sound (Or.inr (Or.inr (Or.inl ⟨d, t, lower_last _ _ _, lower_zero _ _ _⟩)))
  · change Quot.mk L.AreAdjacent (lower L R f (hiGap R x)) =
      Quot.mk L.AreAdjacent (lower L R f (loGap R (R.chord x)))
    by_cases hx : ∃ u, mapPoint f u = x
    · obtain ⟨u, rfl⟩ := hx
      rw [← hf.1 u, lower_hi, lower_lo]
      exact Quot.sound (Or.inr (Or.inr (Or.inr ⟨u, rfl, rfl⟩)))
    · exact quot_eq fun g hg => arc_eq hf hg x fun u hu => hx ⟨u, hu⟩

/-- If the new curves have the same piece on both sides, then they do not change the number of
pieces. -/
private theorem card_pieces_eq (hf : IsSubsystem i L R f)
    (hcross : ∀ x, (∀ u, mapPoint f u ≠ x) →
      Quot.mk R.AreAdjacent (hiGap R x) = Quot.mk R.AreAdjacent (loGap R x)) :
    Nat.card (Quot R.AreAdjacent) = Nat.card (Quot L.AreAdjacent) := by
  have hfac : ∀ a, Quot.mk R.AreAdjacent (raise L R f (lower L R f a)) =
      Quot.mk R.AreAdjacent a := by
    rintro ⟨d, c, t, k⟩
    refine apply_above_below (f d c t) (fun k => Quot.mk R.AreAdjacent ⟨d, c, t, k⟩)
      (fun j hj => hcross ⟨d, c, t, j⟩ ?_) k
    rintro ⟨d', c', t', j'⟩ h
    have h' : (⟨d', c', t', f d' c' t' j'⟩ : (d : D) × (c : Bool) × (top : Bool) ×
      Fin (Γ.sidePoints R.mid R.corner d c top)) = ⟨d, c, t, j⟩ := h
    clear h
    cases h'
    exact hj j' rfl
  have hl : ∀ a b, R.AreAdjacent a b →
      Quot.mk R.AreAdjacent (raise L R f (lower L R f a)) =
        Quot.mk R.AreAdjacent (raise L R f (lower L R f b)) := fun a b h =>
    ((hfac a).trans (Quot.sound h)).trans (hfac b).symm
  have hraise : ∀ a b, L.AreAdjacent a b →
      Quot.mk R.AreAdjacent (raise L R f a) = Quot.mk R.AreAdjacent (raise L R f b) := by
    intro a b h
    rcases h with rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · have h := hl (raise L R f a) (R.joinGap (raise L R f a)) (Or.inl rfl)
      rw [lower_join hf, lower_raise] at h
      exact h
    · have h := hl ⟨d, false, t, Fin.last _⟩ ⟨d, true, t, 0⟩ (Or.inr (Or.inl ⟨d, t, rfl, rfl⟩))
      rw [lower_last, lower_zero] at h
      exact h
    · have h := hl ⟨d, true, t, Fin.last _⟩ ⟨Γ.rot d, false, t, 0⟩
        (Or.inr (Or.inr (Or.inl ⟨d, t, rfl, rfl⟩)))
      rw [lower_last, lower_zero] at h
      exact h
    · have h := hl (hiGap R (mapPoint f u)) (loGap R (R.chord (mapPoint f u)))
        (Or.inr (Or.inr (Or.inr ⟨mapPoint f u, rfl, rfl⟩)))
      rw [← hf.1 u, lower_hi, lower_lo] at h
      exact h
  refine Nat.card_congr ⟨Quot.lift (fun a => Quot.mk L.AreAdjacent (lower L R f a))
    (lower_adjacent hf), Quot.lift (fun a => Quot.mk R.AreAdjacent (raise L R f a)) hraise, ?_, ?_⟩
  · rintro ⟨a⟩
    exact hfac a
  · rintro ⟨a⟩
    exact congrArg (Quot.mk L.AreAdjacent) (lower_raise a)

private theorem map_iterate (hf : IsSubsystem i L R f) (k : ℕ) :
    ∀ u, mapPoint f (L.next^[k] u) = R.next^[k] (mapPoint f u) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro u
    have h : mapPoint f (L.next u) = R.next (mapPoint f u) :=
      (hf.2.1 (L.chord u)).trans (congrArg CombinatorialMapB.joinPoint (hf.1 u))
    exact (ih (L.next u)).trans (congrArg (R.next^[k]) h)

/-- A curve that winds once has the same piece of the surface on both sides. -/
private theorem cross {S : PlaquetteCurves Γ (Option P)}
    {f : (d : D) → (c top : Bool) → Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
      Fin (Γ.sidePoints S.mid S.corner d c top)}
    (hf : IsSubsystem some L S f) {w : D → ℤ} (hw : ∀ p, ((L.loop p).map (wt w)).sum = 0) {n : ℕ}
    (hn : S.next^[n] (S.start none) = S.start none)
    (h₁ : ((List.iterate S.next (S.start none) n).map (wt w)).sum = 1)
    (x : Γ.SidePoint S.mid S.corner) (hx : ∀ u, mapPoint f u ≠ x) :
    Quot.mk S.AreAdjacent (hiGap S x) = Quot.mk S.AreAdjacent (loGap S x) := by
  letI : Fintype (Γ.SidePoint S.mid S.corner) := inferInstanceAs (Fintype
    ((d : D) × (c : Bool) × (top : Bool) × Fin (Γ.sidePoints S.mid S.corner d c top)))
  haveI : Finite (Γ.SidePoint L.mid L.corner) := inferInstanceAs (Finite
    ((d : D) × (c : Bool) × (top : Bool) × Fin (Γ.sidePoints L.mid L.corner d c top)))
  have hstart : ∀ p, mapPoint f (L.start p) = S.start (some p) := hf.2.2
  have hinj : Function.Injective L.next := fun a b h => by
    have h' : CombinatorialMapB.joinPoint (L.chord a) = CombinatorialMapB.joinPoint (L.chord b) :=
      h
    exact L.chord.injective ((join_join _).symm.trans
      ((congrArg CombinatorialMapB.joinPoint h').trans (join_join _)))
  obtain ⟨M, hM, hid⟩ := exists_period hinj
  have hcov : ∀ x, ∃ a, (a = S.start none ∨ ∃ l, 0 < l ∧ S.next^[l] a = a ∧
      ∑ k ∈ Finset.range l, wt w (S.next^[k] a) = 0) ∧
        ∃ k, S.next^[k] a = x ∨ S.next^[k] a = S.chord x := by
    intro x
    obtain ⟨q, ⟨k, hk⟩, -⟩ := S.cover x
    cases q with
    | none => exact ⟨S.start none, Or.inl rfl, k, hk⟩
    | some p =>
      refine ⟨S.start (some p), Or.inr ⟨Function.minimalPeriod L.next (L.start p), ?_, ?_, ?_⟩,
        k, hk⟩
      · exact Function.IsPeriodicPt.minimalPeriod_pos hM (hid (L.start p))
      · rw [← hstart, ← map_iterate hf, Function.iterate_minimalPeriod]
      · have h := (sum_iterate L.next (wt w) (Function.minimalPeriod L.next (L.start p))
          (L.start p)).symm.trans (hw p)
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
        rw [← hstart, ← map_iterate hf]
        rfl
  obtain ⟨q, ⟨k, hk⟩, -⟩ := S.cover x
  cases q with
  | some p =>
    have e : S.next^[k] (S.start (some p)) = mapPoint f (L.next^[k] (L.start p)) := by
      rw [map_iterate hf, hstart]
    rcases hk with hk | hk
    · exact absurd (e.symm.trans hk) (hx _)
    · exact absurd ((hf.1 _).trans ((congrArg S.chord (e.symm.trans hk)).trans (S.chord_chord x)))
        (hx _)
  | none =>
    refine quot_eq fun g hg => ?_
    have hgap : ∀ d, g ⟨d, false, true, Fin.last _⟩ - g ⟨d, false, true, 0⟩ =
        g ⟨d, false, false, Fin.last _⟩ - g ⟨d, false, false, 0⟩ := by
      intro d
      obtain ⟨e, rfl⟩ := Γ.rot.surjective d
      have a₁ : ∀ t, g ⟨Γ.rot e, false, t, Fin.last _⟩ = g ⟨Γ.rot e, true, t, 0⟩ := fun t =>
        hg _ _ (Or.inr (Or.inl ⟨_, t, rfl, rfl⟩))
      have a₂ : ∀ t, g ⟨e, true, t, Fin.last _⟩ = g ⟨Γ.rot e, false, t, 0⟩ := fun t =>
        hg _ _ (Or.inr (Or.inr (Or.inl ⟨e, t, rfl, rfl⟩)))
      have a₃ : g ⟨Γ.rot e, true, true, 0⟩ = g ⟨Γ.rot e, true, false, 0⟩ := hg _ _ (Or.inl rfl)
      have a₄ : g ⟨e, true, true, Fin.last _⟩ = g ⟨e, true, false, Fin.last _⟩ :=
        hg _ _ (Or.inl rfl)
      rw [a₁, a₁, ← a₂, ← a₂, a₃, a₄]
    have h₀ : ∑ x : Γ.SidePoint S.mid S.corner, sgn x.2.2.1 * jump S g x * wt w x = 0 :=
      sum_jump_weight (N := Γ.sidePoints S.mid S.corner) g (fun d => w d - w (Γ.flip d)) hgap
    have hJc : ∀ x, sgn (S.chord x).2.2.1 * jump S g (S.chord x) =
        -(sgn x.2.2.1 * jump S g x) := fun x => by
      rw [S.chord_sheet, jump_chord hg, mul_neg]
    have hz : sgn x.2.2.1 * jump S g x = 0 :=
      eq_zero_of_winding (c := ⇑S.chord) (j := CombinatorialMapB.joinPoint) (N := S.next)
        (J := fun x => sgn x.2.2.1 * jump S g x) (W := wt w) S.chord_chord join_join
        (fun _ => rfl) hJc (jump_join hg) (wt_join w) h₀ hn
        ((sum_iterate _ _ _ _).symm.trans h₁) hcov x k hk
    have hj : g (hiGap S x) - g (loGap S x) = 0 := (mul_eq_zero.1 hz).resolve_left (sgn_ne _)
    exact sub_eq_zero.1 hj

end Surface

set_option maxHeartbeats 4000000 in
/-- **Surface anyons carry the statistics of the category**, proved.

Route: the sources argue with pictures of strings that are moved, fused and braided near the
surface, and cite no results. A string violates the vertex terms at its ends
(`StringPath.createsExcitations_op`) and commutes with the terms away from them
(`SurfacePath.commutesExceptAt_op`). Departure: no string is moved. Two strings along one path fuse
at one vertex after the other, and strings that leave an edge side by side exchange there
(`StringPath.layOp_mul_layOp`, `SurfacePath.layOp_mul_layOp`). What they do to the junctions on an
edge at one of its ends is undone at the other, but for the edges at the ends of the strings, where
it is a change of basis by F- and R-symbols (`hasFusionStatistics_of_bondGauge`,
`hasBraidStatistics_of_edgeExchange`). Strings in different states are linearly independent as
laying a string is an isometry (`StringPath.sum_inner_endOp`). -/
theorem surfaceAnyons_statistics_proved {M D : Type u} [Fintype M] [DecidableEq M]
    {V E F : Type*} {P Q : Type v} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P] (T : FusionTheory M) (B : T.Braiding)
    (Γ : CombinatorialMapB D V E F) (L : PlaquetteCurves Γ P) (X : Type*) [TopologicalSpace X]
    (S : LatticeIn L X) (K : PlaquetteCurves Γ Q) (i : P → Q) :
    (∃ dir : E → D, Γ.IsBranching dir) ∧ ∀ b : {dir : E → D // Γ.IsBranching dir},
      (∀ {q} (C : SurfacePath S K i q) (s : M),
        CommutesExceptAt L T B b (C.op T B b s) C.source C.target ∧
        (C.IsOpenPath → s ≠ T.one →
          CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target)) ∧
      (∀ {q} (C : SurfacePath S K i q) (d d' : D), IsAligned C.toStringPath d d' →
        b.1 (Γ.edge d) ≠ d → b.1 (Γ.edge d') ≠ d' →
          HasFusionStatistics fun s κ ι => C.endOp T B b s κ ι) ∧
      (∀ {q q'} (C : SurfacePath S K i q) (C' : SurfacePath S K i q') (d : D),
        IsFork d C.toStringPath C'.toStringPath → b.1 (Γ.edge d) ≠ d → ∀ s t : M,
          (∀ κ κ', HasBraidStatistics B (C.endOp T B b s κ) (C'.endOp T B b t κ')) ∧
          LinearIndependent ℂ (fun (ι κ : Σ x y, T.V s x y) => C.endOp T B b s κ ι) ∧
          LinearIndependent ℂ (fun (ι κ : Σ x y, T.V t x y) => C'.endOp T B b t κ ι) ∧
          LinearIndependent ℂ (fun (r : Σ x y u, T.V s y u × T.V t x y)
            (κ : Σ x y, T.V s x y) (κ' : Σ x y, T.V t x y) =>
              C.endOp T B b s κ ⟨r.2.1, r.2.2.1, r.2.2.2.1⟩ *
                C'.endOp T B b t κ' ⟨r.1, r.2.1, r.2.2.2.2⟩)) ∧
      (B.IsNondegenerate →
        Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) →
          Module.finrank ℂ (L.groundSpace T B b) = Fintype.card M ∧
          ∀ (R : PlaquetteCurves Γ (Option P)) (C : SurfacePath S R some none),
            C.WindsOnce → ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b),
              ∀ s, C.op T B b s (e T.one) = e s) := by
  refine ⟨exists_isBranching Γ L.trivalent, fun b => ⟨fun C s => ?_,
    fun C d d' hA hb hb' => ?_, fun C C' d hCC' hb s t => ?_, ?_⟩⟩
  · have h := C.commutesExceptAt_op S.once (T := T) (B := B) (b := b) (s := s)
    exact ⟨h, fun hC hs => ⟨h, C.createsExcitations_op (C.isAbove.imp fun _ h => h.1) S.hasPassage
      S.once hC hs⟩⟩
  · obtain ⟨h₁, h₂⟩ := hA
    casesm* _ ∧ _, Exists _
    apply C.hasFusionStatistics_endOp <;>
      first
      | with_reducible assumption
      | assumption
      | (rw [‹C.start = _›]; assumption)
      | (rw [‹C.stop = _›]; assumption)
      | rw [‹C.start = _›, ‹C.stop = _›]
      | exact ‹C.IsOpenPath›.1
      | grind
  · obtain ⟨h₁, h₂⟩ := hCC'
    casesm* _ ∧ _, Exists _
    have hd : C.start.1 = d := by
      first | with_reducible assumption | rw [‹C.start = _›] | assumption | grind
    have hd' : C'.start.1 = d := by
      first | with_reducible assumption | rw [‹C'.start = _›] | assumption | grind
    have ht : C.target ∉ C'.vertices := by first | with_reducible assumption | assumption
    have ht' : C'.target ∉ C.vertices := by first | with_reducible assumption | assumption
    have hC : C.stop ≠ C.start := fun hC => ht (by
      rw [C.target_eq, hC, hd, ← hd']
      exact StringPath.vert_mem_vertices List.mem_cons_self)
    have hC' : C'.stop ≠ C'.start := fun hC => ht' (by
      rw [C'.target_eq, hC, hd', ← hd]
      exact StringPath.vert_mem_vertices List.mem_cons_self)
    have hs : C'.start.1 = C.start.1 := hd'.trans hd.symm
    have hb₁ : b.1 (Γ.edge C.start.1) ≠ C.start.1 := by rwa [hd]
    have hb₂ : b.1 (Γ.edge C'.start.1) ≠ C'.start.1 := by rwa [hd']
    refine ⟨fun κ κ' => ?_, ?_, ?_, ?_⟩
    · apply SurfacePath.hasBraidStatistics <;>
        first | with_reducible assumption | assumption
    · exact StringPath.linearIndependent_endOp_sigma hC hb₁ s
    · exact StringPath.linearIndependent_endOp_sigma hC' hb₂ t
    · exact StringPath.linearIndependent_endOp_mul_endOp hC hC' hs.symm ht' hb₁ hb₂ s t
  · rintro hB ⟨e⟩
    have hcard := card_add_one_eq L S e
    have := Fintype.ofFinite (Quot L.AreAdjacent)
    refine ⟨FurtherNotions.WalkerWang.finrank_groundSpace_eq_card L b hB hcard, fun R C hC =>
      C.exists_orthonormalBasis_op T B b hB S.once hcard hC.1 ?_⟩
    obtain ⟨hstop, w, hw, hw₁⟩ := hC
    obtain ⟨f, hf, -⟩ := C.isAbove
    have h : (C.start :: C.inner) ++ [C.stop] =
        List.iterate R.next C.start (C.inner.length + 1) ++
          [R.next^[C.inner.length + 1] C.start] :=
      C.follows.trans (iterate_append R.next (C.inner.length + 1) C.start)
    obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    have h₃ : C.stop = R.next^[C.inner.length + 1] C.start := (List.cons.inj h₂).1
    have h₄ := (sum_countP w (C.start :: C.inner)).symm.trans hw₁
    rw [h₁] at h₄
    rw [hstop] at h₃
    rw [C.start_eq] at h₃ h₄
    exact card_pieces_eq hf (cross hf
      (fun p => (sum_countP w (L.loop p)).symm.trans (hw p)) h₃.symm h₄)

end FurtherTheorems.WalkerWang
