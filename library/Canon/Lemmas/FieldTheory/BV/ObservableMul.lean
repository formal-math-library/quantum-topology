/-
The commutative algebra of classical observables.
-/
import Canon.FieldTheory.BV.Observables
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.Tensor
import Mathlib.Algebra.Field.NegOnePow
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Sigma

/-!
# The product of classical observables

The product of classical observables is the one of the completed symmetric algebra: it is
unital, graded commutative and associative, and the product of observables on opens inside an
open is an observable there.

## Main results

* `BVTheory.observableMul_mem`, `BVTheory.observableOne_mem`
* `BVTheory.observableMul_comm`, `BVTheory.observableMul_assoc`
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ}

/-! ### Arrays that are not smooth -/

/-- On a smooth array `onSmooth` changes nothing. -/
theorem onSmooth_apply (F : Functional E k) {s : Kernel E k} (hs : IsSmoothKernel s) :
    onSmooth F s = F s :=
  if_pos hs

/-- Off the smooth arrays `onSmooth` is zero. -/
theorem onSmooth_of_not (F : Functional E k) {s : Kernel E k} (hs : ¬IsSmoothKernel s) :
    onSmooth F s = 0 :=
  if_neg hs

/-- Two functions that agree on smooth arrays agree after `onSmooth`. -/
theorem onSmooth_congr {F G : Functional E k} (h : ∀ s, IsSmoothKernel s → F s = G s) :
    onSmooth F = onSmooth G :=
  funext fun s => by
    by_cases hs : IsSmoothKernel s
    · rw [onSmooth_apply F hs, onSmooth_apply G hs, h s hs]
    · rw [onSmooth_of_not F hs, onSmooth_of_not G hs]

/-- `onSmooth` is additive. -/
theorem onSmooth_sum {ι : Type*} (t : Finset ι) (F : ι → Functional E k) :
    onSmooth (∑ i ∈ t, F i) = ∑ i ∈ t, onSmooth (F i) :=
  funext fun s => by
    rw [Finset.sum_apply]
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs, Finset.sum_apply]
    · simp [onSmooth_of_not _ hs]

/-! ### The product of two coefficients -/

/-- The part of degree `m` of the product of coefficients of degrees `k` and `l`. -/
def mulTerm (m : ℕ) (F : Functional E k) (G : Functional E l) : Functional E m :=
  if h : k + l = m then onSmooth (castFunctional h (shuffleProduct F G)) else 0

/-- The product term in the degree that it has. -/
theorem mulTerm_add (F : Functional E k) (G : Functional E l) :
    mulTerm (k + l) F G = onSmooth (shuffleProduct F G) := by
  rw [mulTerm, dif_pos rfl]
  rfl

/-- The product term vanishes in the other degrees. -/
theorem mulTerm_of_ne (F : Functional E k) (G : Functional E l) (h : k + l ≠ m) :
    mulTerm m F G = 0 :=
  dif_neg h

/-- The product of observables as the sum of the product terms. -/
theorem observableMul_eq_sum (A B : Jet E) (m : ℕ) :
    observableMul A B m = ∑ p ∈ antidiagonal m, mulTerm m (A p.1) (B p.2) := by
  rw [observableMul, jetMul, onSmooth_sum, ← Finset.sum_coe_sort (antidiagonal m)]
  exact Finset.sum_congr rfl fun p _ =>
    (by rw [mulTerm, dif_pos (Finset.mem_antidiagonal.mp p.2)])

/-- The product term is additive in the first factor. -/
theorem mulTerm_sum_left {ι : Type*} (t : Finset ι) (F : ι → Functional E k)
    (G : Functional E l) : mulTerm m (∑ i ∈ t, F i) G = ∑ i ∈ t, mulTerm m (F i) G := by
  by_cases h : k + l = m
  · subst h
    simp only [mulTerm_add, ← onSmooth_sum]
    refine onSmooth_congr fun s _ => ?_
    simp only [shuffleProduct, tensor, Finset.sum_apply]
    exact Finset.sum_comm
  · simp [mulTerm_of_ne _ _ h]

/-- The product term commutes with scalars in the first factor. -/
theorem mulTerm_smul_left (c : ℝ) (F : Functional E k) (G : Functional E l) :
    mulTerm m (c • F) G = c • mulTerm m F G := by
  by_cases h : k + l = m
  · subst h
    rw [mulTerm_add, mulTerm_add]
    funext s
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs, shuffleProduct, tensor, Finset.mul_sum]
    · simp [onSmooth_of_not _ hs]
  · simp [mulTerm_of_ne _ _ h]

/-- The product of observables is additive in the first factor. -/
theorem observableMul_add_left (A A' B : Jet E) :
    observableMul (A + A') B = observableMul A B + observableMul A' B := funext fun m => by
  simp only [Pi.add_apply, observableMul_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simpa [Fin.sum_univ_two] using mulTerm_sum_left (m := m) Finset.univ ![A p.1, A' p.1] (B p.2)

/-- The product of observables commutes with scalars in the first factor. -/
theorem observableMul_smul_left (c : ℝ) (A B : Jet E) :
    observableMul (c • A) B = c • observableMul A B := funext fun m => by
  simp only [Pi.smul_apply, observableMul_eq_sum, mulTerm_smul_left, Finset.smul_sum]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {U V W : Set M} {d e : ℤ}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- An observable is the same as a sequence of coefficients. -/
theorem IsClassicalObservable.coeff {O : Jet E} (h : IsClassicalObservable U d O)
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (k : ℕ) : O k ∈ observableTerms E k U d :=
  ⟨h.isDistribution k, h.hasCompactSupportIn k, h.isSymmetric k, h.isOfDegree k⟩

/-- A sequence of coefficients is an observable. -/
theorem isClassicalObservable_of_coeff {O : Jet E} (h : ∀ k, O k ∈ observableTerms E k U d) :
    IsClassicalObservable U d O :=
  ⟨fun k => (h k).1, fun k => (h k).2.2.1, fun k => (h k).2.2.2, fun k => (h k).2.1⟩

/-- The product term of coefficients is a coefficient. -/
theorem mulTerm_mem {F : Functional E k} {G : Functional E l}
    (hF : F ∈ observableTerms E k U d) (hG : G ∈ observableTerms E l U e) :
    mulTerm m F G ∈ observableTerms E m U (d + e) := by
  by_cases h : k + l = m
  swap
  · rw [mulTerm_of_ne _ _ h]
    exact Submodule.zero_mem _
  subst h
  rw [mulTerm_add]
  obtain ⟨hF, hFU, hFs, hFd⟩ := hF
  obtain ⟨hG, hGU, hGs, hGd⟩ := hG
  have hFc := hFU.isCompact_distSupport
  have hGc := hGU.isCompact_distSupport
  have hH : ∀ s, IsSmoothKernel s → onSmooth (shuffleProduct F G) s = shuffleProduct F G s :=
    fun s hs => onSmooth_apply _ hs
  obtain ⟨h1, h2⟩ := hF.shuffleProduct_spec hFc hG hGc hH fun s hs => onSmooth_of_not _ hs
  refine ⟨h1, ?_, hFs.shuffleProduct hGs hF hFc hG hGc hH,
    hFd.shuffleProduct hGd hF hFc hG hGc hH⟩
  obtain ⟨C, hCU, hC, hFC⟩ := hFU
  obtain ⟨D, hDU, hD, hGD⟩ := hGU
  refine ⟨C ∪ D, union_subset hCU hDU, hC.union hD, h2.trans (iUnion₂_subset fun π _ => ?_)⟩
  rintro _ ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩ i -
  refine Fin.addCases (motive := fun j => Fin.append x y j ∈ C ∪ D) (fun j => ?_) (fun j => ?_) (π i)
  · rw [Fin.append_left]
    exact .inl (hFC hx j trivial)
  · rw [Fin.append_right]
    exact .inr (hGD hy j trivial)

/-- **The product of observables is an observable.** -/
theorem observableMul_mem {A B : Jet E} (hA : IsClassicalObservable U d A)
    (hB : IsClassicalObservable U e B) :
    IsClassicalObservable U (d + e) (observableMul A B) :=
  isClassicalObservable_of_coeff fun m => by
    rw [observableMul_eq_sum]
    exact Submodule.sum_mem _ fun p _ => mulTerm_mem (hA.coeff p.1) (hB.coeff p.2)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Every array on the power zero is smooth. -/
theorem isSmoothKernel_zero_power (s : Kernel E 0) : IsSmoothKernel s := by
  have e : s = fun _ => s Fin.elim0 := funext fun x => congrArg s (Subsingleton.elim _ _)
  rw [e]
  exact contMDiff_const

/-- **The unit is an observable of degree zero on every set.** -/
theorem observableOne_mem (U : Set M) : IsClassicalObservable U 0 (observableOne E) :=
  isClassicalObservable_of_coeff fun k => match k with
    | k + 1 => Submodule.zero_mem _
    | 0 => by
      have e : ∀ s : Kernel E 0, E.projectKernel s = s := fun s => funext fun x => funext fun α => by
        simp only [FieldBundle.projectKernel, Finset.univ_unique, Finset.sum_singleton,
          Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        rw [Subsingleton.elim (default : Fin 0 → Fin E.size) α]
      obtain ⟨h, -⟩ := isDistribution_of_localised (H := observableOne E 0)
        (K := (Set.univ : Set (Fin 0 → M))) isCompact_univ (fun s t _ _ => rfl)
        (fun c s _ => rfl) (fun s hs => absurd (isSmoothKernel_zero_power s) hs)
        (fun φ _ h1 s _ => by simp [observableOne, (h1 Fin.elim0 trivial).self_of_nhds])
        (fun s _ => by rw [e])
        fun m σ hσ => by
          have h := contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hσ Fin.elim0).comp
            ((contMDiff_id (I := 𝓡 m)).prodMk (contMDiff_const (c := (Fin.elim0 : Fin 0 → M)))))
          exact h
      refine ⟨h, ⟨∅, empty_subset U, isCompact_empty, fun x _ i => i.elim0⟩, fun π s _ => ?_,
        fun s _ h0 => h0 Fin.elim0 Fin.elim0 (by simp [FieldBundle.wordDegree])⟩
      rw [Subsingleton.elim π 1, reindex_one]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- **The unit is neutral.** -/
theorem observableOne_mul {A : Jet E} (hA : IsClassicalObservable U d A) :
    observableMul (observableOne E) A = A := funext fun m => by
  rw [observableMul_eq_sum, Finset.sum_eq_single (0, m)]
  · funext s
    rw [mulTerm, dif_pos (Nat.zero_add m)]
    by_cases hs : IsSmoothKernel s
    · rw [onSmooth_apply _ hs, castFunctional, shuffleProduct]
      have h1 : shuffles 0 m = {1} := by
        refine Finset.ext fun π => ?_
        simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hm : StrictMono (π.symm : Fin (0 + m) → Fin (0 + m)) := fun a b hab => by
            have := h.2 (show Fin.cast (Nat.zero_add m) a < Fin.cast (Nat.zero_add m) b from hab)
            simpa [show ∀ c : Fin (0 + m), Fin.natAdd 0 (Fin.cast (Nat.zero_add m) c) = c from
              fun c => Fin.ext (by simp)] using this
          have := hm.id_le
          refine Equiv.ext fun a => ?_
          have h' := hm.range_inj (g := id) strictMono_id |>.1 (by simp [π.symm.surjective.range_eq])
          exact (π.symm_apply_eq.1 (congrFun h' a)).symm
        · subst h
          exact ⟨fun i => i.elim0, fun a b hab => Nat.add_lt_add_left hab 0⟩
      rw [h1, Finset.sum_singleton, reindex_one, tensor_apply]
      refine congrArg (A m) (funext fun y => funext fun β => ?_)
      simp [tensorSlice, castKernel, FieldBundle.wordDegree, Fin.elim0_append, Function.comp_def]
    · rw [onSmooth_of_not _ hs]
      exact ((hA.isDistribution m).apply_of_not_isAdmissible s fun h => hs h.1).symm
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    obtain _ | a := a
    · exact absurd (by simp only [zero_add] at hab; rw [hab]) hne
    · show mulTerm m (0 : Functional E (a + 1)) _ = 0
      simpa using mulTerm_sum_left (m := m) (∅ : Finset ℕ) (fun _ => (0 : Functional E (a + 1))) (A b)
  · simp

/-- **The product is graded commutative.** -/
theorem observableMul_comm {A B : Jet E} (hA : IsClassicalObservable U d A)
    (hB : IsClassicalObservable V e B) :
    observableMul A B = (d * e).negOnePow • observableMul B A := funext fun m => by
  rw [Units.smul_def, Pi.smul_apply, observableMul_eq_sum, observableMul_eq_sum, Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (fun p => by simp [Finset.mem_antidiagonal, add_comm]) fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  subst hp
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  funext s
  rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_negOnePow ℝ]
  rw [mulTerm_add, mulTerm, dif_pos (Nat.add_comm p.2 p.1)]
  by_cases hs : IsSmoothKernel s
  · rw [onSmooth_apply _ hs, onSmooth_apply _ hs, castFunctional,
      shuffleProduct_comm (hA.isOfDegree _) (hB.isOfDegree _) (hA.isDistribution _)
        (hA.hasCompactSupportIn _).isCompact_distSupport (hB.isDistribution _)
        (hB.hasCompactSupportIn _).isCompact_distSupport hs,
      ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  · simp [onSmooth_of_not _ hs]

omit [T2Space M] in
/-- The product term is additive in the second factor. -/
theorem mulTerm_sum_right {ι : Type*} {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (t : Finset ι) {G : ι → Functional E l}
    (hG : ∀ i ∈ t, IsDistribution (G i)) (hGc : ∀ i ∈ t, IsCompact (distSupport (G i))) :
    mulTerm m F (∑ i ∈ t, G i) = ∑ i ∈ t, mulTerm m F (G i) := by
  by_cases h : k + l = m
  · subst h
    simp only [mulTerm_add, ← onSmooth_sum]
    refine onSmooth_congr fun s hs => ?_
    simp only [shuffleProduct, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [tensor_apply]
    rw [← hF.map_sum hFc t fun i hi =>
      isSmoothKernel_apply_tensorSlice (hG i hi) (hGc i hi) (hs.reindex π)]
    exact congrArg F (funext fun x => funext fun α => by simp [Finset.sum_apply])
  · simp [mulTerm_of_ne _ _ h]

/-- The product terms associate. -/
theorem mulTerm_assoc {F : Functional E k} {G : Functional E l} {j : ℕ} {H : Functional E j}
    {f : ℤ} (hF : F ∈ observableTerms E k U d) (hG : G ∈ observableTerms E l V e)
    (hH : H ∈ observableTerms E j W f) :
    mulTerm m (mulTerm (k + l) F G) H = mulTerm m F (mulTerm (l + j) G H) := by
  by_cases h : k + l + j = m
  swap
  · rw [mulTerm_of_ne _ _ h, mulTerm_of_ne _ _ (by omega)]
  subst h
  obtain ⟨hF, hFU, hFs, -⟩ := hF
  obtain ⟨hG, hGU, hGs, -⟩ := hG
  obtain ⟨hH, hHU, hHs, -⟩ := hH
  have hFc := hFU.isCompact_distSupport
  have hGc := hGU.isCompact_distSupport
  have hHc := hHU.isCompact_distSupport
  rw [mulTerm_add, mulTerm_add, mulTerm, dif_pos (Nat.add_assoc k l j).symm, mulTerm_add]
  refine onSmooth_congr fun s hs => ?_
  calc shuffleProduct (onSmooth (shuffleProduct F G)) H s
      = shuffleProduct (shuffleProduct F G) H s := Finset.sum_congr rfl fun π _ =>
        onSmooth_apply (shuffleProduct F G)
          (isSmoothKernel_apply_tensorSlice hH hHc (hs.reindex π))
    _ = shuffleProduct F (shuffleProduct G H) (castKernel (Nat.add_assoc k l j) s) :=
        shuffleProduct_assoc hF hFc hG hGc hH hHc hFs hGs hHs hs
    _ = shuffleProduct F (onSmooth (shuffleProduct G H)) (castKernel (Nat.add_assoc k l j) s) :=
        Finset.sum_congr rfl fun π _ => congrArg F (funext fun x => funext fun α =>
          (onSmooth_apply (shuffleProduct G H)
            (((hs.castKernel _).reindex π).tensorSlice x α)).symm)

/-- **The product is associative.** -/
theorem observableMul_assoc {A B C : Jet E} {f : ℤ} (hA : IsClassicalObservable U d A)
    (hB : IsClassicalObservable V e B) (hC : IsClassicalObservable W f C) :
    observableMul (observableMul A B) C = observableMul A (observableMul B C) := funext fun m => by
  have hBC : ∀ r : ℕ, ∀ q ∈ antidiagonal r, mulTerm r (B q.1) (C q.2) ∈
      observableTerms E r (V ∪ W) (e + f) := fun r q _ =>
    mulTerm_mem (observableTerms_mono Set.subset_union_left (hB.coeff q.1))
      (observableTerms_mono Set.subset_union_right (hC.coeff q.2))
  have hL : observableMul (observableMul A B) C m = ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1,
      mulTerm m (mulTerm (q.1 + q.2) (A q.1) (B q.2)) (C p.2) := by
    rw [observableMul_eq_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [observableMul_eq_sum, mulTerm_sum_left]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    rw [← hq]
  have hR : observableMul A (observableMul B C) m = ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2,
      mulTerm m (A p.1) (mulTerm (q.1 + q.2) (B q.1) (C q.2)) := by
    rw [observableMul_eq_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [observableMul_eq_sum, mulTerm_sum_right (hA.isDistribution _)
      (hA.hasCompactSupportIn _).isCompact_distSupport _ (fun q hq => (hBC p.2 q hq).1)
      fun q hq => (hBC p.2 q hq).2.1.isCompact_distSupport]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    rw [← hq]
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂ h₁
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂ h₁
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ _
    exact mulTerm_assoc (hA.coeff i) (hB.coeff j) (hC.coeff c)

end BVTheory
