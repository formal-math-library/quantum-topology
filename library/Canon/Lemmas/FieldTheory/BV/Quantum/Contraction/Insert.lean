/-
The contraction of a functional with a smooth kernel.
-/
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible

/-!
# The contraction with a kernel

For a smooth kernel `P` and a functional `F` with compact support `∂_P F` is a functional with
compact support, symmetric if `F` is and of the degree of `F` if `P` has degree `0`.  For a
functional with proper support the contraction is linear in the kernel on test kernels of
positive length.

## Main results

* `BVTheory.contract_spec`, `BVTheory.contract_mem`
* `BVTheory.isAdmissible_insertKernel`: admissibility for functionals with proper support.
* `BVTheory.IsDistribution.apply_eq_sum`: linear relations on test kernels extend.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {P P' : Kernel E 2} {w w' : Kernel E m}

/-! ### Arrays with a kernel in front -/

/-- An array with a smooth kernel in front is smooth, also in families. -/
theorem contMDiff_insertKernel_family (hP : IsSmoothKernel P) {j : ℕ}
    {σ : EuclideanSpace ℝ (Fin j) → Kernel E m}
    (hσ : ContMDiff ((𝓡 j).prod (powModel n m)) 𝓘(ℝ, (Fin m → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin j) × (Fin m → M) => σ p.1 p.2) :
    ContMDiff ((𝓡 j).prod (powModel n (2 + m))) 𝓘(ℝ, (Fin (2 + m) → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin j) × (Fin (2 + m) → M) => insertKernel P (σ p.1) p.2 :=
  contMDiff_pi_space.2 fun α =>
    ((contMDiff_pi_space.1 hP (α ∘ Fin.castAdd m)).comp
      ((contMDiff_pow_comp (Fin.castAdd m)).comp contMDiff_snd)).mul
    ((contMDiff_pi_space.1 hσ (α ∘ Fin.natAdd 2)).comp
      (contMDiff_fst.prodMk ((contMDiff_pow_comp (Fin.natAdd 2)).comp contMDiff_snd)))

/-- An array with a smooth kernel in front is smooth. -/
theorem IsSmoothKernel.insertKernel (hP : IsSmoothKernel P) (hw : IsSmoothKernel w) :
    IsSmoothKernel (BVTheory.insertKernel P w) :=
  (contMDiff_insertKernel_family hP (j := 0) (σ := fun _ => w) (hw.comp contMDiff_snd)).comp
    ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

/-- The support of an array with a kernel in front lies over both supports. -/
theorem tsupport_insertKernel_subset (P : Kernel E 2) (w : Kernel E m) :
    tsupport (insertKernel P w) ⊆
      {z | z ∘ Fin.castAdd m ∈ tsupport P ∧ z ∘ Fin.natAdd 2 ∈ tsupport w} := by
  have h₁ : Continuous fun z : Fin (2 + m) → M => z ∘ Fin.castAdd m :=
    continuous_pi fun i => continuous_apply (Fin.castAdd m i)
  have h₂ : Continuous fun z : Fin (2 + m) → M => z ∘ Fin.natAdd 2 :=
    continuous_pi fun i => continuous_apply (Fin.natAdd 2 i)
  exact closure_minimal (fun z hz =>
    ⟨subset_closure fun h => hz (by funext α; simp [insertKernel, h]),
      subset_closure fun h => hz (by funext α; simp [insertKernel, h])⟩)
    (((isClosed_tsupport P).preimage h₁).inter ((isClosed_tsupport w).preimage h₂))

/-- Insertion is additive in the array. -/
theorem insertKernel_add (P : Kernel E 2) (w w' : Kernel E m) :
    insertKernel P (w + w') = insertKernel P w + insertKernel P w' := by
  funext z α
  simp [insertKernel, mul_add]

/-- Insertion commutes with scalars in the array. -/
theorem insertKernel_smul (P : Kernel E 2) (c : ℝ) (w : Kernel E m) :
    insertKernel P (c • w) = c • insertKernel P w := by
  funext z α
  simp [insertKernel, mul_left_comm]

/-- Insertion is additive in the kernel. -/
theorem insertKernel_add_left (P P' : Kernel E 2) (w : Kernel E m) :
    insertKernel (P + P') w = insertKernel P w + insertKernel P' w := by
  funext z α
  simp [insertKernel, add_mul]

/-- Insertion commutes with the products with functions of the other points. -/
theorem insertKernel_mul_fun (P : Kernel E 2) (φ : (Fin m → M) → ℝ) (w : Kernel E m) :
    insertKernel P (φ • w) =
      (fun z => φ (z ∘ Fin.natAdd 2) : (Fin (2 + m) → M) → ℝ) • insertKernel P w := by
  funext z α
  simp [insertKernel, mul_left_comm]

/-- Insertion carries permutations to permutations of the places behind the kernel. -/
theorem reindex_blockPerm_insertKernel (P : Kernel E 2) (θ : Equiv.Perm (Fin m))
    (w : Kernel E m) :
    reindex (blockPerm (1 : Equiv.Perm (Fin 2)) θ) (insertKernel P w) =
      insertKernel P (reindex θ w) := by
  funext z α
  obtain ⟨a, b, rfl⟩ : ∃ a b, z = Fin.append a b :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  obtain ⟨β, γ, rfl⟩ : ∃ β γ, α = Fin.append β γ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := α)).symm⟩
  have hl : ∀ {A : Type u} (f : Fin 2 → A) (g : Fin m → A),
      Fin.append f g ∘ Fin.castAdd m = f ∧ Fin.append f g ∘ Fin.natAdd 2 = g := fun f g =>
    ⟨funext fun i => Fin.append_left f g i, funext fun i => Fin.append_right f g i⟩
  have hl' : ∀ (f : Fin 2 → Fin E.size) (g : Fin m → Fin E.size),
      Fin.append f g ∘ Fin.castAdd m = f ∧ Fin.append f g ∘ Fin.natAdd 2 = g := fun f g =>
    ⟨funext fun i => Fin.append_left f g i, funext fun i => Fin.append_right f g i⟩
  simp only [reindex, insertKernel, append_comp_blockPerm, koszulSign_blockPerm, koszulSign_one,
    one_mul, Equiv.Perm.coe_one, Function.comp_id, (hl _ _).1, (hl _ _).2, (hl' _ _).1,
    (hl' _ _).2]
  ring

/-- Insertion carries projections to the projection. -/
theorem projectKernel_insertKernel (P : Kernel E 2) (w : Kernel E m) :
    E.projectKernel (insertKernel P w) = insertKernel (E.projectKernel P) (E.projectKernel w) := by
  funext z α
  simp only [FieldBundle.projectKernel, insertKernel]
  rw [Finset.sum_mul_sum, ← (Fin.appendEquiv 2 m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Function.comp_apply]
  rw [show Fin.append β γ ∘ Fin.castAdd m = β from funext fun i => Fin.append_left β γ i,
    show Fin.append β γ ∘ Fin.natAdd 2 = γ from funext fun i => Fin.append_right β γ i]
  ring

/-! ### Proper supports -/

/-- An array with a kernel in front of one whose points each meet a compact set is admissible
for functionals with proper support. -/
theorem isAdmissible_insertKernel_of_meets [T2Space M] {F : Functional E (2 + m)}
    (hF : HasProperSupport F) (hP : IsSmoothKernel P) (hw : IsSmoothKernel w)
    (h : ∃ C : Set M, IsCompact C ∧ ∀ x ∈ tsupport w, ∃ i, x i ∈ C) :
    IsAdmissible F (insertKernel P w) := by
  obtain ⟨C, hC, hCw⟩ := h
  refine ⟨hP.insertKernel hw,
    (isCompact_iUnion fun i : Fin m => hF (Fin.natAdd 2 i) C hC).of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_distSupport F)) fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := hCw _ (tsupport_insertKernel_subset P w hz.1).2
  exact mem_iUnion.2 ⟨i, hz.2, hi⟩

/-- The points of a compact subset of a power of positive length meet a compact set. -/
theorem exists_meets_compact {K : Set (Fin m → M)} (hK : IsCompact K)
    (hm : 0 < m) : ∃ C : Set M, IsCompact C ∧ ∀ x ∈ K, ∃ i, x i ∈ C :=
  ⟨_, hK.image (continuous_apply (⟨0, hm⟩ : Fin m)), fun x hx => ⟨_, x, hx, rfl⟩⟩

/-- **An array with a kernel in front of a test kernel of positive length** is admissible for
functionals with proper support. -/
theorem isAdmissible_insertKernel [T2Space M] {F : Functional E (2 + m)} (hF : HasProperSupport F)
    (hP : IsSmoothKernel P) (hw : IsTestKernel w) (hm : 0 < m) :
    IsAdmissible F (insertKernel P w) :=
  isAdmissible_insertKernel_of_meets hF hP hw.1 (exists_meets_compact hw.2 hm)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A linear relation between functionals on test kernels holds on the arrays admissible for
all of them. -/
theorem IsDistribution.apply_eq_sum {ι : Type*} {t : Finset ι} {c : ι → ℝ} {F : Functional E k}
    {G : ι → Functional E k} (hF : IsDistribution F) (hG : ∀ a ∈ t, IsDistribution (G a))
    (h : ∀ s, IsTestKernel s → F s = ∑ a ∈ t, c a * G a s) {s : Kernel E k}
    (hs : IsAdmissible F s) (hs' : ∀ a ∈ t, IsAdmissible (G a) s) :
    F s = ∑ a ∈ t, c a * G a s := by
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n)
    (hs.2.union (t.isCompact_biUnion fun a ha => (hs' a ha).2)) isOpen_univ (subset_univ _)
  rw [← hF.apply_mul_fun_of_isAdmissible hs hχ fun x hx => h1 x (.inl hx),
    h _ (hs.1.isTestKernel_mul_fun hχ hc)]
  refine Finset.sum_congr rfl fun a ha => congrArg (c a * ·) ?_
  exact (hG a ha).apply_mul_fun_of_isAdmissible (hs' a ha) hχ fun x hx =>
    h1 x (.inr (mem_biUnion ha hx))

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A functional with compact support has proper support. -/
theorem hasProperSupport_of_isCompact [T2Space M] {F : Functional E k}
    (hF : IsCompact (distSupport F)) : HasProperSupport F :=
  fun j _ hC => hF.inter_right (hC.isClosed.preimage (continuous_apply j))

/-! ### Compact supports -/

/-- **The contraction of a functional with compact support** is one, supported in the last places
of the points of its support whose first two lie in the support of the kernel. -/
theorem contract_spec {F : Functional E (2 + m)} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hP : IsSmoothKernel P) :
    IsDistribution (onSmooth (contract P F)) ∧
      distSupport (onSmooth (contract P F)) ⊆
        (fun z : Fin (2 + m) → M => z ∘ Fin.natAdd 2) ''
          (distSupport F ∩ {z | z ∘ Fin.castAdd m ∈ tsupport P}) := by
  have hc : ∀ z : Fin (2 + m) → M, Continuous fun z : Fin (2 + m) → M => z ∘ Fin.natAdd 2 :=
    fun _ => continuous_pi fun _ => continuous_apply _
  have hK : IsCompact ((fun z : Fin (2 + m) → M => z ∘ Fin.natAdd 2) ''
      (distSupport F ∩ {z | z ∘ Fin.castAdd m ∈ tsupport P})) :=
    (hFc.inter_right ((isClosed_tsupport P).preimage
      (continuous_pi fun i => continuous_apply (Fin.castAdd m i)))).image
      (continuous_pi fun i => continuous_apply (Fin.natAdd 2 i))
  have hadm : ∀ {s : Kernel E m}, IsSmoothKernel s → IsAdmissible F (insertKernel P s) :=
    fun hs => (isAdmissible_iff hFc).2 (hP.insertKernel hs)
  refine isDistribution_of_localised hK (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => onSmooth_of_not _ hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun j σ hσ => ?_
  · rw [onSmooth_apply _ (hs.add ht), onSmooth_apply _ hs, onSmooth_apply _ ht, contract, contract,
      contract, insertKernel_add, hF.map_add _ _ (hadm hs) (hadm ht), mul_add]
  · rw [onSmooth_apply _ (hs.const_smul c), onSmooth_apply _ hs, contract, contract,
      insertKernel_smul, hF.map_smul c _ (hadm hs), mul_left_comm]
  · rw [onSmooth_apply _ (hs.mul_fun hφ), onSmooth_apply _ hs, contract, contract]
    refine congrArg (_ * ·) (hF.apply_congr hFc (hP.insertKernel (hs.mul_fun hφ))
      (hP.insertKernel hs) fun z hz => ?_)
    rw [insertKernel_mul_fun]
    by_cases hzP : z ∘ Fin.castAdd m ∈ tsupport P
    · filter_upwards [(hc z).continuousAt.eventually (h1 _ ⟨z, ⟨hz, hzP⟩, rfl⟩)] with y hy
      simp [hy]
    · have hcast : ContinuousAt (fun z : Fin (2 + m) → M => z ∘ Fin.castAdd m) z :=
        (continuous_pi fun i => continuous_apply (Fin.castAdd m i)).continuousAt
      filter_upwards [hcast.eventually (notMem_tsupport_iff_eventuallyEq.1 hzP)] with y hy
      funext α
      simp [insertKernel, hy]
  · rw [onSmooth_apply _ hs.projectKernel, onSmooth_apply _ hs, contract, contract,
      ← hF.apply_projectKernel _ (hadm hs.projectKernel), ← hF.apply_projectKernel _ (hadm hs),
      projectKernel_insertKernel, projectKernel_insertKernel, projectKernel_projectKernel]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    simp only [onSmooth_apply _ (hσ' _), contract]
    exact contDiff_const.mul (hF.contDiff_family j (fun t => insertKernel P (σ t))
      (contMDiff_insertKernel_family hP hσ) fun _ => ⟨univ, univ_mem, _, hFc,
        fun _ _ => inter_subset_right⟩)

/-- The contraction of a symmetric functional with compact support is symmetric. -/
theorem IsSymmetric.contract {F : Functional E (2 + m)} (hFs : IsSymmetric F)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hP : IsSmoothKernel P) :
    IsSymmetric (onSmooth (BVTheory.contract P F)) := fun θ s hs => by
  rw [onSmooth_apply _ (hs.1.reindex θ), onSmooth_apply _ hs.1, BVTheory.contract,
    BVTheory.contract, ← reindex_blockPerm_insertKernel,
    hFs.apply_reindex hF hFc _ (hP.insertKernel hs.1)]

/-- The contraction with a kernel of degree `c` raises the degree by `c`. -/
theorem IsOfDegree.contract {F : Functional E (2 + m)} {d c : ℤ} (hFd : IsOfDegree F d)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hP : IsSmoothKernel P)
    (hPc : ∀ x α, E.wordDegree α ≠ c → P x α = 0) :
    IsOfDegree (onSmooth (BVTheory.contract P F)) (d + c) := fun s hs h0 => by
  rw [onSmooth_apply _ hs.1, BVTheory.contract,
    hFd.apply_eq_zero hF hFc (hP.insertKernel hs.1) fun z α hα => ?_, mul_zero]
  have e : E.wordDegree α = E.wordDegree (α ∘ Fin.castAdd m) + E.wordDegree (α ∘ Fin.natAdd 2) := by
    simp [FieldBundle.wordDegree, Fin.sum_univ_add]
  by_cases h : E.wordDegree (α ∘ Fin.castAdd m) = c
  · simp [BVTheory.insertKernel, h0 _ (α ∘ Fin.natAdd 2) (by omega)]
  · simp [BVTheory.insertKernel, hPc _ _ h]

/-- **The contraction of a coefficient of observables** is one, with points among those of its
support. -/
theorem contract_mem {F : Functional E (2 + m)} {U : Set M} {d : ℤ}
    (hF : F ∈ observableTerms E (2 + m) U d) (hP : IsSmoothKernel P)
    (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0) :
    onSmooth (contract P F) ∈ observableTerms E m U d := by
  obtain ⟨h, hU, hs, hd⟩ := hF
  obtain ⟨h', hs'⟩ := contract_spec h hU.isCompact_distSupport hP
  refine ⟨h', ?_, hs.contract h hU.isCompact_distSupport hP,
    by simpa using hd.contract h hU.isCompact_distSupport hP hP0⟩
  obtain ⟨C, hCU, hC, hFC⟩ := hU
  refine ⟨C, hCU, hC, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hs' hy
  exact fun i _ => hFC hz.1 _ trivial

end BVTheory
