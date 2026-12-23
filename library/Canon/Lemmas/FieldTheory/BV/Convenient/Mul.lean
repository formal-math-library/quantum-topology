/-
The product of observables is bounded.
-/
import Canon.Lemmas.Analysis.SummableBound
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete

/-!
# Boundedness of the product

Two pointwise bounded families of functionals with supports in compact sets are jointly bounded on
an array in separate points.  This is uniform boundedness on `ℓ¹`, as absolutely summable
combinations of the second family are functionals and Fubini's theorem moves them outside.  So
the products of two bounded sets of observables form a bounded set.

## Main results

* `BVTheory.exists_abs_bound_apply_apply`: joint boundedness.
* `BVTheory.isScalarlyBounded_image2_observableMul`: the product is bounded.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k l : ℕ}

omit [T2Space M] in
/-- A functional applied in the last places of a smooth array gives a smooth array. -/
theorem IsDistribution.isSmoothKernel_apply_last {G : Functional E l} (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    IsSmoothKernel
      (fun x α => G fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E k) := by
  refine contMDiff_pi_space.2 fun α => ?_
  exact (hG.contMDiff_apply_family hGc (m := 0)
    (fun _ x y β => s (Fin.append x y) (Fin.append α β)) (contMDiff_pi_space.2 fun β =>
      (contMDiff_pi_space.1 hs _).comp (contMDiff_append.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))).comp
    ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

omit [T2Space M] in
/-- A functional applied in the first places of a smooth array gives a smooth array. -/
theorem IsDistribution.isSmoothKernel_apply_first {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    IsSmoothKernel
      (fun y β => F fun x α => s (Fin.append x y) (Fin.append α β) : Kernel E l) := by
  refine contMDiff_pi_space.2 fun β => ?_
  exact (hF.contMDiff_apply_family hFc (m := 0)
    (fun _ y x α => s (Fin.append x y) (Fin.append α β)) (contMDiff_pi_space.2 fun α =>
      (contMDiff_pi_space.1 hs _).comp (contMDiff_append.comp
        (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))))).comp
    ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

/-- **Joint boundedness**: two families of functionals, each with supports in a compact set and
bounded on each smooth array, are jointly bounded on an array in separate points. -/
theorem exists_abs_bound_apply_apply {ι κ : Type*} {F : ι → Functional E k}
    {G : κ → Functional E l} (hF : ∀ i, IsDistribution (F i)) (hG : ∀ j, IsDistribution (G j))
    {P : Set (Fin k → M)} (hP : IsCompact P) (hFP : ∀ i, distSupport (F i) ⊆ P)
    {Q : Set (Fin l → M)} (hQ : IsCompact Q) (hGQ : ∀ j, distSupport (G j) ⊆ Q)
    (hFb : ∀ s, IsSmoothKernel s → ∃ c, ∀ i, |F i s| ≤ c)
    (hGb : ∀ s, IsSmoothKernel s → ∃ c, ∀ j, |G j s| ≤ c)
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    ∃ c, ∀ i j, |F i fun x α => G j fun y β => s (Fin.append x y) (Fin.append α β)| ≤ c := by
  classical
  have hFc : ∀ i, IsCompact (distSupport (F i)) :=
    fun i => hP.of_isClosed_subset (isClosed_distSupport _) (hFP i)
  have hGc : ∀ j, IsCompact (distSupport (G j)) :=
    fun j => hQ.of_isClosed_subset (isClosed_distSupport _) (hGQ j)
  by_contra hn
  push Not at hn
  choose i j hij using fun m : ℕ => hn m
  let v : ι → ℕ → ℝ := fun a m => F a fun x α => G (j m) fun y β =>
    s (Fin.append x y) (Fin.append α β)
  have hcomm : ∀ a {H : Functional E l}, IsDistribution H → IsCompact (distSupport H) →
      (F a fun x α => H fun y β => s (Fin.append x y) (Fin.append α β)) =
        H fun y β => F a fun x α => s (Fin.append x y) (Fin.append α β) :=
    fun a _ hH hHc => (hF a).apply_comm (hFc a) hH hHc hs
  obtain ⟨c, hc⟩ := exists_abs_bound_of_tsum_mul (v := v) (fun a => by
      obtain ⟨c, hc⟩ := hGb _ ((hF a).isSmoothKernel_apply_first (hFc a) hs)
      exact ⟨c, fun m => (congrArg abs (hcomm a (hG _) (hGc _))).trans_le (hc (j m))⟩)
    fun w hw => by
      -- the combination with coefficients `w` is a functional
      let S : ℕ → Functional E l := fun N =>
        ∑ m ∈ Finset.range N, mulFunctional (fun _ => w m) (G (j m))
      have hterm : ∀ m, IsDistribution (mulFunctional (fun _ => w m) (G (j m))) ∧
          distSupport (mulFunctional (fun _ => w m) (G (j m))) ⊆ Q := fun m =>
        have h := (hG (j m)).mulFunctional_spec (hGc _) (φ := fun _ => w m) contMDiff_const
        ⟨h.1, fun x hx => hGQ _ (h.2 hx).1⟩
      have hS : ∀ N, IsDistribution (S N) ∧ distSupport (S N) ⊆ Q := fun N => by
        obtain ⟨h1, h2⟩ := exists_isDistribution_sum (Finset.range N) (fun m _ => (hterm m).1)
          fun m _ => hQ.of_isClosed_subset (isClosed_distSupport _) (hterm m).2
        exact ⟨h1, h2.trans (iUnion₂_subset fun m _ => (hterm m).2)⟩
      have hSv : ∀ t, IsSmoothKernel t → ∀ N, S N t = ∑ m ∈ Finset.range N, w m * G (j m) t :=
        fun t ht N => by
          simp only [S, Finset.sum_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mulFunctional_apply ht]
          exact (hG _).map_smul (w m) t ((isAdmissible_iff (hGc _)).2 ht)
      have hsum : ∀ t, IsSmoothKernel t → Summable fun m => w m * G (j m) t := fun t ht => by
        obtain ⟨b, hb⟩ := hGb t ht
        refine Summable.of_norm_bounded (hw.mul_right b) fun m => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
      obtain ⟨H, hH, hHQ, hHlim⟩ := exists_isDistribution_of_tendsto (fun N => (hS N).1) hQ
        (fun N => (hS N).2) fun t ht =>
          ⟨_, ((hsum t ht).hasSum.tendsto_sum_nat).congr fun N => (hSv t ht N).symm⟩
      have hHc := hQ.of_isClosed_subset (isClosed_distSupport _) hHQ
      obtain ⟨b, hb⟩ := hFb _ (hH.isSmoothKernel_apply_last hHc hs)
      refine ⟨b, fun a => ?_⟩
      have ht := (hF a).isSmoothKernel_apply_first (hFc a) hs
      calc |∑' m, w m * v a m|
          = |F a fun x α => H fun y β => s (Fin.append x y) (Fin.append α β)| := by
            rw [hcomm a hH hHc, tendsto_nhds_unique (hHlim _ ht)
              (((hsum _ ht).hasSum.tendsto_sum_nat).congr fun N => (hSv _ ht N).symm)]
            exact congrArg abs (tsum_congr fun m => congrArg (w m * ·)
              (hcomm a (hG _) (hGc _)))
        _ ≤ b := hb a
  obtain ⟨m, hm⟩ := exists_nat_gt c
  exact absurd (hij m) (not_lt.2 ((hc (i m) m).trans hm.le))

variable [SecondCountableTopology M] {U : Set M} {d e : ℤ}

/-- **The product of observables is bounded.** -/
theorem isScalarlyBounded_image2_observableMul (hU : IsOpen U) {B B' : Set (Jet E)}
    (hB : ∀ O ∈ B, IsClassicalObservable U d O) (hB' : ∀ O ∈ B', IsClassicalObservable U e O)
    (hbd : IsScalarlyBounded (observableValue U) B)
    (hbd' : IsScalarlyBounded (observableValue U) B') :
    IsScalarlyBounded (observableValue U) (Set.image2 observableMul B B') := by
  classical
  intro a
  set m := a.degree with hm
  choose C hCU hC hs using exists_common_support hU hB hbd
  choose C' hC'U hC' hs' using exists_common_support hU hB' hbd'
  let D : Set M := ⋃ i ∈ Finset.range (m + 1), C i ∪ C' i
  have hD : IsCompact D := Finset.isCompact_biUnion _ fun i _ => (hC i).union (hC' i)
  have hDU : D ⊆ U := iUnion₂_subset fun i _ => union_subset (hCU i) (hC'U i)
  obtain ⟨w, hw, hrep⟩ := exists_representative hU a (K := univ.pi fun _ => D)
    (isCompact_univ_pi fun _ => hD) (pi_mono fun _ _ => hDU)
  have hb : ∀ (q : ℕ × ℕ), ∃ c, q ∈ Finset.antidiagonal m → ∀ A ∈ B, ∀ A' ∈ B',
      |mulTerm m (A q.1) (A' q.2) w| ≤ c := by
    rintro ⟨k, l⟩
    by_cases hq : (k, l) ∈ Finset.antidiagonal m
    swap
    · exact ⟨0, fun h => absurd h hq⟩
    have hkl : k + l = m := Finset.mem_antidiagonal.1 hq
    let sgn : (Fin k → Fin E.size) → (Fin l → Fin E.size) → ℝ :=
      fun α β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β)
    let u : Equiv.Perm (Fin (k + l)) → Kernel E (k + l) := fun π z γ =>
      sgn (γ ∘ Fin.castAdd l) (γ ∘ Fin.natAdd k) * reindex π (castKernel hkl.symm w) z γ
    have hu : ∀ π, IsSmoothKernel (u π) := fun π => contMDiff_pi_space.2 fun γ =>
      contMDiff_const.mul (contMDiff_pi_space.1 ((hw.castKernel hkl.symm).reindex π) γ)
    choose c hc using fun π => exists_abs_bound_apply_apply (ι := B) (κ := B')
      (F := fun A => (A : Jet E) k) (G := fun A => (A : Jet E) l)
      (fun A => (hB A A.2).isDistribution k) (fun A => (hB' A A.2).isDistribution l)
      (isCompact_univ_pi fun _ => hC k) (fun A => hs k A A.2)
      (isCompact_univ_pi fun _ => hC' l) (fun A => hs' l A A.2)
      (fun t ht => (exists_bound_of_isScalarlyBounded hU hB hbd ht).imp fun c h A => h A A.2)
      (fun t ht => (exists_bound_of_isScalarlyBounded hU hB' hbd' ht).imp fun c h A => h A A.2)
      (hu π)
    refine ⟨∑ π ∈ shuffles k l, c π, fun _ A hA A' hA' => ?_⟩
    rw [mulTerm, dif_pos hkl, onSmooth_apply _ hw]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ =>
      le_of_eq_of_le (congrArg abs (congrArg (A k) ?_)) (hc π ⟨A, hA⟩ ⟨A', hA'⟩))
    funext x α
    refine congrArg (A' l) (funext fun y => funext fun β => ?_)
    simp [u, sgn, Function.comp_def]
  choose c hc using hb
  refine ⟨∑ q ∈ Finset.antidiagonal m, c q, ?_⟩
  rintro _ ⟨A, hA, A', hA', rfl⟩
  let cut : Jet E → Jet E := fun O i => if i ≤ m then O i else 0
  have hcut : ∀ {f : ℤ} {O : Jet E}, IsClassicalObservable U f O →
      (∀ i ≤ m, distSupport (O i) ⊆ univ.pi fun _ => D) → IsClassicalObservable D f (cut O) :=
    fun hO h => isClassicalObservable_of_coeff fun i => by
      simp only [cut]
      split_ifs with hi
      · exact hO.coeff_of_subset hD (h i hi)
      · exact zero_mem _
  have hmem := observableMul_mem
    (hcut (hB A hA) fun i hi => (hs i A hA).trans (pi_mono fun _ _ => subset_union_left.trans
      (subset_biUnion_of_mem (u := fun i => C i ∪ C' i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))))
    (hcut (hB' A' hA') fun i hi => (hs' i A' hA').trans (pi_mono fun _ _ =>
      subset_union_right.trans (subset_biUnion_of_mem (u := fun i => C i ∪ C' i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))))
  have he : observableMul A A' m = observableMul (cut A) (cut A') m := by
    rw [observableMul_eq_sum, observableMul_eq_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_antidiagonal.1 hq
    simp only [cut, if_pos (show q.1 ≤ m by omega), if_pos (show q.2 ≤ m by omega)]
  rw [hrep _ (he ▸ hmem.isDistribution m)
    (he ▸ (hmem.hasCompactSupportIn m).distSupport_subset), observableMul_eq_sum,
    Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q hq => hc q hq A hA A' hA')

end BVTheory
