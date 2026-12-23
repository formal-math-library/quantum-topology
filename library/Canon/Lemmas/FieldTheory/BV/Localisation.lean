/-
Functionals with compact support: multiplication by functions and decomposition along covers.
-/
import Canon.FieldTheory.BV.Functional
import Canon.Lemmas.FieldTheory.BV.Power
import Mathlib.Tactic.Linarith

/-!
# Localisation of functionals on fields

A functional with compact support in an open `U` is a finite sum of functionals with compact
support in the members of a cover of `U` in which every finite subset of `U` lies in some member.
The parts are products with symmetric cut-off functions, so they keep symmetry and degree.

## Main results

* `BVTheory.mulFunctional`: the product of a functional with a function on `M^k`.
* `BVTheory.exists_symmetric_cutoffs`: the cut-off functions of a cover.
* `BVTheory.IsDistribution.eq_sum_mulFunctional`: the decomposition.
* `BVTheory.IsDistribution.ext_testKernel`: functionals with compact support are determined by
  their values on test kernels.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {F G : Functional E k} {U : Set M} {d : ℤ}
  {s : Kernel E k} {φ : (Fin k → M) → ℝ}

/-! ### Arrays -/

/-- A test kernel is smooth. -/
theorem IsTestKernel.isSmoothKernel (h : IsTestKernel s) : IsSmoothKernel s := h.1

/-- The product of a smooth array with a smooth function is smooth. -/
theorem IsSmoothKernel.mul_fun (hs : IsSmoothKernel s)
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) :
    IsSmoothKernel (E := E) (φ • s : Kernel E k) :=
  contMDiff_pi_space.2 fun α => hφ.mul (contMDiff_pi_space.1 hs α)

/-- The sum of smooth arrays is smooth. -/
theorem IsSmoothKernel.add {t : Kernel E k} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    IsSmoothKernel (s + t) :=
  contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hs α).add (contMDiff_pi_space.1 ht α)

/-- A constant multiple of a smooth array is smooth. -/
theorem IsSmoothKernel.const_smul (hs : IsSmoothKernel s) (c : ℝ) : IsSmoothKernel (c • s) :=
  contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hs α)

/-- The zero array is smooth. -/
theorem isSmoothKernel_zero : IsSmoothKernel (0 : Kernel E k) := contMDiff_const

/-- A finite sum of smooth arrays is smooth. -/
theorem isSmoothKernel_sum {ι : Type*} (t : Finset ι) {f : ι → Kernel E k}
    (h : ∀ i ∈ t, IsSmoothKernel (f i)) : IsSmoothKernel (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSmoothKernel_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The projection to the sections of the bundle keeps smoothness. -/
theorem IsSmoothKernel.projectKernel (hs : IsSmoothKernel s) :
    IsSmoothKernel (E.projectKernel s) :=
  contMDiff_pi_space.2 fun α => contMDiff_finsetSum fun β _ =>
    (contMDiff_finsetProd fun i _ => (E.contMDiff_proj (α i) (β i)).comp
      (contMDiff_pow_apply i)).mul (contMDiff_pi_space.1 hs β)

/-- Projecting commutes with multiplying by a function. -/
theorem projectKernel_mul_fun (φ : (Fin k → M) → ℝ) (s : Kernel E k) :
    E.projectKernel (φ • s) = φ • E.projectKernel s := by
  funext x α
  simp [FieldBundle.projectKernel, Finset.mul_sum, mul_left_comm]

/-- The projection to the sections of the bundle is idempotent. -/
theorem projectKernel_projectKernel (s : Kernel E k) :
    E.projectKernel (E.projectKernel s) = E.projectKernel s := by
  funext x α
  simp only [FieldBundle.projectKernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have h : ∀ i, E.proj (x i) (α i) (γ i) =
      ∑ b, E.proj (x i) (α i) b * E.proj (x i) b (γ i) := fun i =>
    (congrFun (congrFun (E.proj_mul_proj (x i)) (α i)) (γ i)).symm
  simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Permuting the factors keeps smoothness. -/
theorem IsSmoothKernel.reindex (hs : IsSmoothKernel s) (π : Equiv.Perm (Fin k)) :
    IsSmoothKernel (reindex π s) :=
  contMDiff_pi_space.2 fun α =>
    contMDiff_const.mul ((contMDiff_pi_space.1 hs (α ∘ π)).comp (contMDiff_pow_comp π))

/-- Permuting the factors commutes with multiplying by a symmetric function. -/
theorem reindex_mul_fun {π : Equiv.Perm (Fin k)} (hφ : ∀ x, φ (x ∘ π) = φ x) (s : Kernel E k) :
    reindex π (φ • s) = φ • reindex π s := by
  funext x α
  simp [reindex, hφ, mul_left_comm]

/-! ### Supports -/

/-- The support of a functional is closed. -/
theorem isClosed_distSupport (F : Functional E k) : IsClosed (distSupport F) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  simp only [mem_compl_iff, distSupport, mem_ofPred_eq, not_forall] at hx
  obtain ⟨W, hW, hxW, hn⟩ := hx
  exact ⟨W, fun y hy h => hn (h W hW hy), hW, hxW⟩

/-- A point with a neighbourhood on whose test kernels a functional vanishes is outside its
support. -/
theorem notMem_distSupport {x : Fin k → M} {W : Set (Fin k → M)} (hW : IsOpen W) (hx : x ∈ W)
    (h : ∀ s, IsTestKernel s → tsupport s ⊆ W → F s = 0) : x ∉ distSupport F := fun hs => by
  obtain ⟨s, h1, h2, h3⟩ := hs W hW hx
  exact h3 (h s h1 h2)

/-- A support inside the power of a compact set is compact. -/
theorem HasCompactSupportIn.isCompact_distSupport (h : HasCompactSupportIn F U) :
    IsCompact (distSupport F) := by
  obtain ⟨C, -, hC, hs⟩ := h
  exact (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport F) hs

/-- Compact support in an open persists in a larger one. -/
theorem HasCompactSupportIn.mono {V : Set M} (h : HasCompactSupportIn F U) (hUV : U ⊆ V) :
    HasCompactSupportIn F V := by
  obtain ⟨C, hCU, hC, hs⟩ := h
  exact ⟨C, hCU.trans hUV, hC, hs⟩

/-- For a functional with compact support the admissible arrays are the smooth ones. -/
theorem isAdmissible_iff (hF : IsCompact (distSupport F)) :
    IsAdmissible F s ↔ IsSmoothKernel s :=
  ⟨fun h => h.1, fun h => ⟨h, hF.inter_left (isClosed_tsupport s)⟩⟩

/-- A test kernel is admissible for every functional. -/
theorem IsTestKernel.isAdmissible (h : IsTestKernel s) (F : Functional E k) : IsAdmissible F s :=
  ⟨h.1, h.2.inter_right (isClosed_distSupport F)⟩

/-- A functional takes the value zero at the zero array. -/
theorem IsDistribution.map_zero (h : IsDistribution F) : F 0 = 0 := by
  have ha : IsAdmissible F (0 : Kernel E k) := ⟨isSmoothKernel_zero, by simp⟩
  simpa using h.map_smul 0 0 ha

/-- A functional with compact support is additive on finite sums of smooth arrays. -/
theorem IsDistribution.map_sum (h : IsDistribution F) (hF : IsCompact (distSupport F))
    {ι : Type*} (t : Finset ι) {f : ι → Kernel E k} (hf : ∀ i ∈ t, IsSmoothKernel (f i)) :
    F (∑ i ∈ t, f i) = ∑ i ∈ t, F (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.map_zero
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 : ∀ i ∈ t, IsSmoothKernel (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.map_add _ _ ((isAdmissible_iff hF).2 h1)
      ((isAdmissible_iff hF).2 (isSmoothKernel_sum t h2)), ih h2]

/-! ### Products with functions -/

open scoped Classical in
/-- The product of a functional with a function on `M^k`: its value on a smooth array is the value
of the functional on the product. -/
def mulFunctional (φ : (Fin k → M) → ℝ) (F : Functional E k) : Functional E k :=
  fun s => if IsSmoothKernel s then F (φ • s) else 0

/-- The value of a product on a smooth array. -/
theorem mulFunctional_apply (hs : IsSmoothKernel s) : mulFunctional φ F s = F (φ • s) :=
  if_pos hs

/-- Arrays that vanish outside the open where a function is one are unchanged by it. -/
theorem mul_fun_eq_self {O : Set (Fin k → M)} (h1 : ∀ x ∈ O, φ x = 1) (hs : tsupport s ⊆ O) :
    φ • s = s := funext fun x => by
  by_cases hx : x ∈ O
  · simp [h1 x hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]

/-- The product of a smooth array with a compactly supported smooth function is a test kernel. -/
theorem IsSmoothKernel.isTestKernel_mul_fun (hs : IsSmoothKernel s)
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) (hc : IsCompact (tsupport φ)) :
    IsTestKernel (φ • s : Kernel E k) :=
  ⟨hs.mul_fun hφ, hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left φ s)⟩

/-- A functional with compact support takes equal values on smooth arrays equal near its
support. -/
theorem IsDistribution.apply_congr (h : IsDistribution F) (hF : IsCompact (distSupport F))
    {t : Kernel E k} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t)
    (he : ∀ x ∈ distSupport F, s =ᶠ[𝓝 x] t) : F s = F t := by
  have hd : IsSmoothKernel (s + (-1 : ℝ) • t) := hs.add (ht.const_smul _)
  have hz : F (s + (-1 : ℝ) • t) = 0 := by
    refine h.apply_of_disjoint _ ((isAdmissible_iff hF).2 hd) (disjoint_left.2 fun x hx hxF => ?_)
    exact notMem_tsupport_iff_eventuallyEq.2 ((he x hxF).mono fun y hy => by simp [hy]) hx
  rw [h.map_add _ _ ((isAdmissible_iff hF).2 hs) ((isAdmissible_iff hF).2 (ht.const_smul _)),
    h.map_smul _ _ ((isAdmissible_iff hF).2 ht)] at hz
  linarith

/-- A functional with compact support does not change when the array is multiplied by a function
equal to one near its support. -/
theorem IsDistribution.apply_mul_fun (h : IsDistribution F) (hF : IsCompact (distSupport F))
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) (h1 : ∀ x ∈ distSupport F, φ =ᶠ[𝓝 x] 1)
    (hs : IsSmoothKernel s) : F (φ • s) = F s :=
  h.apply_congr hF (hs.mul_fun hφ) hs fun x hx => (h1 x hx).mono fun y hy => by simp [hy]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **Recognition of functionals with compact support.** A linear form on the smooth arrays, zero
on the others, that sees only the projection, takes smooth families to smooth functions and does
not feel a factor equal to one near a compact set `K`, is a functional with support in `K`. -/
theorem isDistribution_of_localised {H : Functional E k} {K : Set (Fin k → M)} (hK : IsCompact K)
    (hadd : ∀ s t, IsSmoothKernel s → IsSmoothKernel t → H (s + t) = H s + H t)
    (hsmul : ∀ (c : ℝ) s, IsSmoothKernel s → H (c • s) = c * H s)
    (hoff : ∀ s, ¬IsSmoothKernel s → H s = 0)
    (hloc : ∀ φ : (Fin k → M) → ℝ, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ →
      (∀ x ∈ K, φ =ᶠ[𝓝 x] 1) → ∀ s, IsSmoothKernel s → H (φ • s) = H s)
    (hproj : ∀ s, IsSmoothKernel s → H (E.projectKernel s) = H s)
    (hfam : ∀ (m : ℕ) (σ : EuclideanSpace ℝ (Fin m) → Kernel E k),
      ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
          (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2) →
        ContDiff ℝ ∞ fun t => H (σ t)) :
    IsDistribution H ∧ distSupport H ⊆ K := by
  have h0 : H 0 = 0 := by simpa using hsmul 0 0 isSmoothKernel_zero
  have hsub : distSupport H ⊆ K := fun x hx => by
    by_contra hxK
    refine notMem_distSupport hK.isClosed.isOpen_compl hxK (fun t ht hts => ?_) hx
    obtain ⟨χ, hχ, -, hχW, h1⟩ := exists_pow_cutoff (n := n) hK
      (isClosed_tsupport t).isOpen_compl fun y hy hyt => hts hyt hy
    rw [← hloc χ hχ h1 t ht.1, ← h0]
    congr 1
    funext y
    by_cases hy : y ∈ tsupport t
    · simp [image_eq_zero_of_notMem_tsupport fun h => hχW h hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hHc := hK.of_isClosed_subset (isClosed_distSupport H) hsub
  refine ⟨⟨fun s t hs ht => hadd s t hs.1 ht.1, fun c s hs => hsmul c s hs.1,
    fun s hs => hoff s fun hc => hs ((isAdmissible_iff hHc).2 hc), fun s hs hd => ?_,
    fun s hs => hproj s hs.1, fun m σ hσ _ => hfam m σ hσ⟩, hsub⟩
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hK isOpen_univ (subset_univ K)
  rw [← hloc χ hχ h1 s hs.1]
  have ht := hs.1.isTestKernel_mul_fun hχ hc
  -- the vanishing near each point is glued by cut-off functions
  have hnear : ∀ x ∈ tsupport (χ • s), ∃ W : Set (Fin k → M), IsOpen W ∧ x ∈ W ∧
      ∀ t : Kernel E k, IsTestKernel t → tsupport t ⊆ W → H t = 0 := by
    intro x hx
    by_contra hn
    refine disjoint_left.1 hd (tsupport_smul_subset_right χ s hx) fun W hW hxW => ?_
    by_contra hz
    refine hn ⟨W, hW, hxW, fun t ht hts => ?_⟩
    by_contra hne
    exact hz ⟨t, ht, hts, hne⟩
  choose! W hW hxW hzero using hnear
  choose! b hb hbc hbW hb1 using fun x hx => exists_pow_bump (n := n) (hW x hx) (hxW x hx)
  obtain ⟨T, ψ, hT, hψ, O, -, hKO, hsum⟩ := exists_cutoffs ht.2 b hb hb1
  have e : χ • s = ∑ p ∈ T, ψ p • χ • s := by
    rw [← Finset.sum_smul]
    exact (mul_fun_eq_self (φ := ∑ p ∈ T, ψ p) (fun y hy => by
      rw [Finset.sum_apply]; exact hsum y hy) hKO).symm
  have hsumH : ∀ t' ⊆ T, H (∑ p ∈ t', ψ p • χ • s) = 0 := by
    intro t' ht'
    classical
    induction t' using Finset.induction_on with
    | empty => simpa using h0
    | @insert a t' ha ih =>
      have hm : ∀ p ∈ insert a t', IsSmoothKernel (ψ p • χ • s) := fun p hp =>
        ht.1.mul_fun (hψ p (ht' hp)).1
      rw [Finset.sum_insert ha, hadd _ _ (hm a (Finset.mem_insert_self a t'))
        (isSmoothKernel_sum t' fun p hp => hm p (Finset.mem_insert_of_mem hp)),
        ih ((Finset.subset_insert a t').trans ht'), add_zero]
      have ha' := ht' (Finset.mem_insert_self a t')
      exact hzero a (hT ha') _
        ⟨ht.1.mul_fun (hψ a ha').1, ht.2.mono (Function.support_smul_subset_right _ _)⟩
        ((tsupport_smul_subset_left _ _).trans ((hψ a ha').2.1.trans (hbW a (hT ha'))))
  rw [e]
  exact hsumH T subset_rfl

/-- The product with a smooth function of a functional with compact support is a functional with
support in both supports. -/
theorem IsDistribution.mulFunctional_spec (h : IsDistribution F) (hF : IsCompact (distSupport F))
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) :
    IsDistribution (mulFunctional φ F) ∧
      distSupport (mulFunctional φ F) ⊆ distSupport F ∩ tsupport φ := by
  refine isDistribution_of_localised (hF.inter_right (isClosed_tsupport φ)) (fun s t hs ht => ?_)
    (fun c s hs => ?_) (fun s hs => if_neg hs) (fun ψ hψ h1 s hs => ?_) (fun s hs => ?_)
    fun m σ hσ => ?_
  · rw [mulFunctional_apply hs, mulFunctional_apply ht, mulFunctional_apply (hs.add ht),
      ← h.map_add _ _ ((isAdmissible_iff hF).2 (hs.mul_fun hφ))
      ((isAdmissible_iff hF).2 (ht.mul_fun hφ)), smul_add]
  · rw [mulFunctional_apply hs, mulFunctional_apply (hs.const_smul c),
      ← h.map_smul c _ ((isAdmissible_iff hF).2 (hs.mul_fun hφ)), smul_comm]
  · rw [mulFunctional_apply hs, mulFunctional_apply (hs.mul_fun hψ)]
    refine h.apply_congr hF ((hs.mul_fun hψ).mul_fun hφ) (hs.mul_fun hφ) fun x hx => ?_
    by_cases hxφ : x ∈ tsupport φ
    · exact (h1 x ⟨hx, hxφ⟩).mono fun y hy => by simp [hy]
    · exact (notMem_tsupport_iff_eventuallyEq.1 hxφ).mono fun y hy => by simp [hy]
  · rw [mulFunctional_apply hs.projectKernel, mulFunctional_apply hs,
      ← projectKernel_mul_fun, h.apply_projectKernel _ ((isAdmissible_iff hF).2 (hs.mul_fun hφ))]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    simp only [mulFunctional_apply (hσ' _)]
    refine h.contDiff_family m (fun t => φ • σ t) ?_ fun t₀ => ⟨univ, Filter.univ_mem, _, hF,
      fun t _ => inter_subset_right⟩
    exact contMDiff_pi_space.2 fun α =>
      (hφ.comp contMDiff_snd).mul (contMDiff_pi_space.1 hσ α)

/-- The sum of functionals with compact support is one, with support in both supports. -/
theorem IsDistribution.add_spec (hF : IsDistribution F) (hG : IsDistribution G)
    (hFc : IsCompact (distSupport F)) (hGc : IsCompact (distSupport G)) :
    IsDistribution (F + G) ∧ distSupport (F + G) ⊆ distSupport F ∪ distSupport G := by
  refine isDistribution_of_localised (hFc.union hGc) (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => ?_) (fun ψ hψ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · simp only [Pi.add_apply, hF.map_add s t ((isAdmissible_iff hFc).2 hs)
      ((isAdmissible_iff hFc).2 ht), hG.map_add s t ((isAdmissible_iff hGc).2 hs)
      ((isAdmissible_iff hGc).2 ht)]
    ring
  · simp only [Pi.add_apply, hF.map_smul c s ((isAdmissible_iff hFc).2 hs),
      hG.map_smul c s ((isAdmissible_iff hGc).2 hs), mul_add]
  · simp [hF.apply_of_not_isAdmissible s fun ha => hs ha.1,
      hG.apply_of_not_isAdmissible s fun ha => hs ha.1]
  · simp only [Pi.add_apply, hF.apply_mul_fun hFc hψ (fun x hx => h1 x (.inl hx)) hs,
      hG.apply_mul_fun hGc hψ (fun x hx => h1 x (.inr hx)) hs]
  · simp only [Pi.add_apply, hF.apply_projectKernel s ((isAdmissible_iff hFc).2 hs),
      hG.apply_projectKernel s ((isAdmissible_iff hGc).2 hs)]
  · exact (hF.contDiff_family m σ hσ fun t₀ => ⟨univ, Filter.univ_mem, _, hFc,
      fun t _ => inter_subset_right⟩).add (hG.contDiff_family m σ hσ
      fun t₀ => ⟨univ, Filter.univ_mem, _, hGc, fun t _ => inter_subset_right⟩)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The product with a symmetric function of a symmetric functional is symmetric. -/
theorem IsSymmetric.mulFunctional (h : IsSymmetric F) (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ)
    (hsymm : ∀ (π : Equiv.Perm (Fin k)) (x : Fin k → M), φ (x ∘ π) = φ x) :
    IsSymmetric (mulFunctional φ F) := fun π t ht => by
  rw [mulFunctional_apply ht.1, mulFunctional_apply (ht.1.reindex π),
    ← reindex_mul_fun (hsymm π),
    h π _ ⟨ht.1.mul_fun hφ, ht.2.mono (Function.support_smul_subset_right φ t)⟩]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The product with a function keeps the degree. -/
theorem IsOfDegree.mulFunctional (h : IsOfDegree F d)
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) : IsOfDegree (mulFunctional φ F) d :=
  fun t ht ht0 => by
    rw [mulFunctional_apply ht.1]
    exact h _ ⟨ht.1.mul_fun hφ, ht.2.mono (Function.support_smul_subset_right φ t)⟩
      fun x α hd => by simp [ht0 x α hd]

/-- **Functionals with compact support are determined by their values on test kernels.** -/
theorem IsDistribution.ext_testKernel (hF : IsDistribution F) (hG : IsDistribution G)
    (hFc : IsCompact (distSupport F)) (hGc : IsCompact (distSupport G))
    (h : ∀ t, IsTestKernel t → F t = G t) : F = G := by
  funext s
  by_cases hs : IsSmoothKernel s
  · obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) (hFc.union hGc) isOpen_univ
      (subset_univ _)
    rw [← hF.apply_mul_fun hFc hχ (fun x hx => h1 x (.inl hx)) hs,
      ← hG.apply_mul_fun hGc hχ (fun x hx => h1 x (.inr hx)) hs,
      h _ (hs.isTestKernel_mul_fun hχ hc)]
  · rw [hF.apply_of_not_isAdmissible s fun ha => hs ha.1,
      hG.apply_of_not_isAdmissible s fun ha => hs ha.1]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Multiplying by functions whose sum is one near the support decomposes a functional with
compact support. -/
theorem IsDistribution.eq_sum_mulFunctional (h : IsDistribution F)
    (hF : IsCompact (distSupport F)) {ι : Type*} (t : Finset ι) {ψ : ι → (Fin k → M) → ℝ}
    (hψ : ∀ p ∈ t, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (ψ p))
    (hsum : ∀ x ∈ distSupport F, ∀ᶠ y in 𝓝 x, ∑ p ∈ t, ψ p y = 1) :
    F = ∑ p ∈ t, BVTheory.mulFunctional (ψ p) F := by
  funext s
  rw [Finset.sum_apply]
  by_cases hs : IsSmoothKernel s
  · rw [Finset.sum_congr rfl fun p _ => mulFunctional_apply hs,
      ← h.map_sum hF t fun p hp => hs.mul_fun (hψ p hp), ← Finset.sum_smul]
    refine (h.apply_mul_fun hF ?_ (fun x hx => ?_) hs).symm
    · rw [show (∑ p ∈ t, ψ p) = fun y => ∑ p ∈ t, ψ p y from funext fun y => Finset.sum_apply ..]
      exact contMDiff_finsetSum hψ
    · filter_upwards [hsum x hx] with y hy
      simpa [Finset.sum_apply] using hy
  · rw [h.apply_of_not_isAdmissible s fun ha => hs ha.1]
    exact (Finset.sum_eq_zero fun p _ => if_neg hs).symm

/-- **Symmetric cut-off functions of a cover.** If every finite subset of `C` lies in a member of
the family of opens `W`, there are finitely many symmetric functions on `M^k` with sum one near
`C^k`, each supported in the power of a compact subset of a member. -/
theorem exists_symmetric_cutoffs {ι : Type*} (W : ι → Set M) (hW : ∀ j, IsOpen (W j)) {C : Set M}
    (hC : IsCompact C) (hcover : ∀ s ⊆ C, s.Finite → ∃ j, s ⊆ W j) :
    ∃ (t : Finset (Fin k → M)) (ψ : (Fin k → M) → (Fin k → M) → ℝ) (j : (Fin k → M) → ι),
      (∀ p ∈ t, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (ψ p) ∧
        (∀ (π : Equiv.Perm (Fin k)) x, ψ p (x ∘ π) = ψ p x) ∧
        ∃ D ⊆ W (j p), IsCompact D ∧ tsupport (ψ p) ⊆ univ.pi fun _ => D) ∧
      ∀ x ∈ univ.pi (fun _ => C), ∀ᶠ y in 𝓝 x, ∑ p ∈ t, ψ p y = 1 := by
  -- an index for every point, found by covering the coordinates
  obtain ⟨j₀, -⟩ := hcover ∅ (empty_subset C) finite_empty
  have hex : ∀ p : Fin k → M, ∃ j, p ∈ univ.pi (fun _ => C) → range p ⊆ W j := fun p => by
    by_cases hp : p ∈ univ.pi (fun _ => C)
    · exact (hcover _ (range_subset_iff.2 fun i => hp i trivial) (finite_range p)).imp fun _ h _ => h
    · exact ⟨j₀, fun h => absurd h hp⟩
  choose j hj using hex
  choose! χ hχ hc hsub h1 using fun p (hp : p ∈ univ.pi (fun _ : Fin k => C)) =>
    exists_bump_eq_one (n := n) (hW (j p)) (finite_range p) (hj p hp)
  let b : (Fin k → M) → (Fin k → M) → ℝ := fun p y => ∏ i, χ p (y i)
  have hb : ∀ p ∈ univ.pi (fun _ : Fin k => C), _ := fun p hp =>
    prod_bump (n := n) (x := p) (fun _ => χ p) (fun _ => hχ p hp)
      fun i => h1 p hp _ (mem_range_self i)
  obtain ⟨t, ψ, ht, hψ, O, hO, hKO, hsum⟩ := exists_cutoffs (isCompact_univ_pi fun _ => hC) b
    (fun p hp => (hb p hp).1) fun p hp => (hb p hp).2.1
  exact ⟨t, ψ, j, fun p hp => ⟨(hψ p hp).1,
    fun π x => (hψ p hp).2.2 (fun y => y ∘ π)
      (fun q _ y => Equiv.prod_comp π fun i => χ q (y i)) x,
    tsupport (χ p), hsub p (ht hp), hc p (ht hp), (hψ p hp).2.1.trans (hb p (ht hp)).2.2⟩,
    fun x hx => Filter.eventually_of_mem (hO.mem_nhds (hKO hx)) hsum⟩

end BVTheory
