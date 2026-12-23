/-
Linear forms on test kernels and their extensions to functionals.
-/
import Canon.FieldTheory.BV.Functional
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible

/-!
# Functionals given on test kernels

A contraction or a product of functionals with supports that are only proper is first known on
test kernels.  A linear form on test kernels that sees only the projection and is smooth on
families with locally uniform compact support has exactly one extension to a functional: on an
array whose support meets that of the form in a compact set it is evaluated after multiplying by
a compact cut-off function.  Uniqueness is `BVTheory.IsDistribution.ext_of_testKernel`.

## Main definitions and results

* `BVTheory.IsTestFunctional`: such linear forms.
* `BVTheory.extendTest`: the extension; `BVTheory.IsTestFunctional.extendTest_spec`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {F G H : Functional E k} {s : Kernel E k}

/-- A linear form on test kernels that sees only the projection to the sections and sends smooth
families with locally uniform compact supports to smooth functions. -/
structure IsTestFunctional (H : Functional E k) : Prop where
  /-- It is additive on test kernels. -/
  map_add : ∀ s t, IsTestKernel s → IsTestKernel t → H (s + t) = H s + H t
  /-- It commutes with scalars on test kernels. -/
  map_smul : ∀ (c : ℝ) s, IsTestKernel s → H (c • s) = c * H s
  /-- It sees only the projection. -/
  apply_projectKernel : ∀ s, IsTestKernel s → H (E.projectKernel s) = H s
  /-- It is smooth on families. -/
  contDiff_family : ∀ (m : ℕ) (σ : EuclideanSpace ℝ (Fin m) → Kernel E k),
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2) →
      (∀ t₀, ∃ V ∈ 𝓝 t₀, ∃ C, IsCompact C ∧ ∀ t ∈ V, tsupport (σ t) ⊆ C) →
        ContDiff ℝ ∞ fun t => H (σ t)

/-- A functional restricts to a linear form on test kernels. -/
theorem IsDistribution.isTestFunctional (hF : IsDistribution F) : IsTestFunctional F where
  map_add s t hs ht := hF.map_add s t (hs.isAdmissible F) (ht.isAdmissible F)
  map_smul c s hs := hF.map_smul c s (hs.isAdmissible F)
  apply_projectKernel s hs := hF.apply_projectKernel s (hs.isAdmissible F)
  contDiff_family m σ hσ hloc := hF.contDiff_family m σ hσ fun t₀ =>
    let ⟨V, hV, C, hC, h⟩ := hloc t₀
    ⟨V, hV, C, hC, fun t ht => inter_subset_left.trans (h t ht)⟩

/-- Sums of test kernels are test kernels. -/
theorem IsTestKernel.add {t : Kernel E k} (hs : IsTestKernel s) (ht : IsTestKernel t) :
    IsTestKernel (s + t) :=
  ⟨hs.1.add ht.1, hs.2.add ht.2⟩

/-- Multiples of test kernels are test kernels. -/
theorem IsTestKernel.const_smul (hs : IsTestKernel s) (c : ℝ) : IsTestKernel (c • s) :=
  ⟨hs.1.const_smul c, hs.2.mono (Function.support_const_smul_subset c s)⟩

/-- The product of a test kernel with a smooth function is a test kernel. -/
theorem IsTestKernel.mul_fun (hs : IsTestKernel s) {φ : (Fin k → M) → ℝ}
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) : IsTestKernel (φ • s : Kernel E k) :=
  ⟨hs.1.mul_fun hφ, hs.2.mono (Function.support_smul_subset_right φ s)⟩

/-- The zero array is a test kernel. -/
theorem isTestKernel_zero : IsTestKernel (0 : Kernel E k) :=
  ⟨isSmoothKernel_zero, HasCompactSupport.zero⟩

/-- A finite sum of test kernels is a test kernel. -/
theorem isTestKernel_sum {ι : Type*} (t : Finset ι) {f : ι → Kernel E k}
    (hf : ∀ i ∈ t, IsTestKernel (f i)) : IsTestKernel (∑ i ∈ t, f i) :=
  Finset.sum_induction f IsTestKernel (fun _ _ => IsTestKernel.add) isTestKernel_zero hf

/-- The projection of a test kernel is a test kernel. -/
theorem IsTestKernel.projectKernel (hs : IsTestKernel s) : IsTestKernel (E.projectKernel s) :=
  ⟨hs.1.projectKernel, hs.2.mono fun x hx hz => hx (by
    funext α
    simp [FieldBundle.projectKernel, hz])⟩

namespace IsTestFunctional

/-- The value at zero is zero. -/
theorem map_zero (hH : IsTestFunctional H) : H 0 = 0 := by
  simpa using hH.map_smul 0 0 isTestKernel_zero

/-- It is additive on finite sums of test kernels. -/
theorem map_sum (hH : IsTestFunctional H) {ι : Type*} (t : Finset ι) {f : ι → Kernel E k}
    (hf : ∀ i ∈ t, IsTestKernel (f i)) : H (∑ i ∈ t, f i) = ∑ i ∈ t, H (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hH.map_zero
  | @insert a t ha ih =>
    have h : ∀ i ∈ t, IsTestKernel (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hH.map_add _ _
      (hf a (Finset.mem_insert_self a t)) (isTestKernel_sum t h), ih h]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A form vanishes on the test kernels supported away from its support. -/
theorem apply_of_disjoint (hH : IsTestFunctional H) (hs : IsTestKernel s)
    (hd : Disjoint (tsupport s) (distSupport H)) : H s = 0 := by
  classical
  have hnear : ∀ x ∈ tsupport s, ∃ W : Set (Fin k → M), IsOpen W ∧ x ∈ W ∧
      ∀ t : Kernel E k, IsTestKernel t → tsupport t ⊆ W → H t = 0 := by
    intro x hx
    by_contra hn
    push Not at hn
    exact disjoint_left.1 hd hx fun W hW hxW => hn W hW hxW
  choose! W hW hxW hzero using hnear
  choose! b hb _ hbW hb1 using fun x hx => exists_pow_bump (n := n) (hW x hx) (hxW x hx)
  obtain ⟨T, ψ, hT, hψ, O, -, hKO, hsum⟩ := exists_cutoffs hs.2 b hb hb1
  have e : s = ∑ p ∈ T, ψ p • s := by
    rw [← Finset.sum_smul]
    exact (mul_fun_eq_self (φ := ∑ p ∈ T, ψ p)
      (fun y hy => by rw [Finset.sum_apply]; exact hsum y hy) hKO).symm
  rw [e, hH.map_sum T fun p hp => hs.mul_fun (hψ p hp).1]
  exact Finset.sum_eq_zero fun p hp => hzero p (hT hp) _ (hs.mul_fun (hψ p hp).1)
    ((tsupport_smul_subset_left _ _).trans ((hψ p hp).2.1.trans (hbW p (hT hp))))

/-- Test kernels that agree near the support have equal values. -/
theorem apply_congr (hH : IsTestFunctional H) {t : Kernel E k} (hs : IsTestKernel s)
    (ht : IsTestKernel t) (he : ∀ x ∈ distSupport H, s =ᶠ[𝓝 x] t) : H s = H t := by
  have hz : H (s + (-1 : ℝ) • t) = 0 := by
    refine hH.apply_of_disjoint (hs.add (ht.const_smul _)) (disjoint_left.2 fun x hx hxF => ?_)
    exact notMem_tsupport_iff_eventuallyEq.2 ((he x hxF).mono fun y hy => by simp [hy]) hx
  rw [hH.map_add _ _ hs (ht.const_smul _), hH.map_smul _ _ ht] at hz
  linarith

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The support lies in every closed set off which the form vanishes on test kernels. -/
theorem _root_.BVTheory.distSupport_subset_of_eq_zero {K : Set (Fin k → M)} (hK : IsClosed K)
    (h : ∀ t, IsTestKernel t → Disjoint (tsupport t) K → H t = 0) : distSupport H ⊆ K :=
  fun x hx => by
    by_contra hxK
    exact notMem_distSupport hK.isOpen_compl hxK
      (fun t ht hts => h t ht (disjoint_left.2 fun y hy hyK => hts hy hyK)) hx

end IsTestFunctional

open scoped Classical in
/-- The extension of a form on test kernels to a functional: on an array whose support meets that
of the form in a compact set, the value on its product with a compactly supported function equal
to one near that set; zero on the other arrays. -/
def extendTest (H : Functional E k) : Functional E k := fun s =>
  if IsAdmissible H s then
    H ((Classical.epsilon fun χ : (Fin k → M) → ℝ =>
      ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧
        ∀ x ∈ tsupport s ∩ distSupport H, χ =ᶠ[𝓝 x] 1) • s)
  else 0

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The extension is computed by any cut-off function. -/
theorem IsTestFunctional.extendTest_apply (hH : IsTestFunctional H) (hs : IsAdmissible H s)
    {χ : (Fin k → M) → ℝ} (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : IsCompact (tsupport χ)) (h1 : ∀ x ∈ tsupport s ∩ distSupport H, χ =ᶠ[𝓝 x] 1) :
    extendTest H s = H (χ • s) := by
  obtain ⟨χ₀, hχ₀, hc₀, -, h₀⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
  rw [extendTest, if_pos hs]
  obtain ⟨hε, hεc, hε1⟩ := Classical.epsilon_spec
    (p := fun χ : (Fin k → M) → ℝ => ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧
      IsCompact (tsupport χ) ∧ ∀ x ∈ tsupport s ∩ distSupport H, χ =ᶠ[𝓝 x] 1)
    ⟨χ₀, hχ₀, hc₀, h₀⟩
  refine hH.apply_congr (hs.1.isTestKernel_mul_fun hε hεc) (hs.1.isTestKernel_mul_fun hχ hc)
    fun x hx => ?_
  by_cases hxs : x ∈ tsupport s
  · filter_upwards [hε1 x ⟨hxs, hx⟩, h1 x ⟨hxs, hx⟩] with y hy hy'
    rw [Pi.smul_apply', Pi.smul_apply', hy, hy']
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
    simp [hy]

/-- On test kernels the extension does not change the form. -/
theorem IsTestFunctional.extendTest_apply_testKernel (hH : IsTestFunctional H)
    (hs : IsTestKernel s) : extendTest H s = H s := by
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
  rw [hH.extendTest_apply (hs.isAdmissible H) hχ hc fun x hx => h1 x hx.1]
  refine hH.apply_congr (hs.mul_fun hχ) hs fun x _ => ?_
  by_cases hxs : x ∈ tsupport s
  · filter_upwards [h1 x hxs] with y hy
    simp [hy]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
    simp [hy]

/-- **The extension is a functional** with the same values on test kernels and the same
support. -/
theorem IsTestFunctional.extendTest_spec (hH : IsTestFunctional H) :
    IsDistribution (extendTest H) ∧ distSupport (extendTest H) = distSupport H := by
  have hS : distSupport (extendTest H) = distSupport H :=
    distSupport_congr fun t ht => hH.extendTest_apply_testKernel ht
  have hadm : ∀ {s}, IsAdmissible (extendTest H) s ↔ IsAdmissible H s := by
    simp [IsAdmissible, hS]
  refine ⟨⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => if_neg (mt hadm.2 hs),
    fun s hs hd => ?_, fun s hs => ?_, fun m σ hσ hloc => ?_⟩, hS⟩
  · rw [hadm] at hs ht
    obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) (hs.2.union ht.2) isOpen_univ
      (subset_univ _)
    have hst : IsAdmissible H (s + t) := by
      refine ⟨hs.1.add ht.1, (hs.2.union ht.2).of_isClosed_subset
        ((isClosed_tsupport _).inter (isClosed_distSupport H)) fun x hx => ?_⟩
      exact (tsupport_add s t hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
    rw [hH.extendTest_apply hs hχ hc fun x hx => h1 x (.inl hx),
      hH.extendTest_apply ht hχ hc fun x hx => h1 x (.inr hx),
      hH.extendTest_apply hst hχ hc fun x hx => h1 x ((tsupport_add s t hx.1).imp
        (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩),
      smul_add, hH.map_add _ _ (hs.1.isTestKernel_mul_fun hχ hc) (ht.1.isTestKernel_mul_fun hχ hc)]
  · rw [hadm] at hs
    obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
    have hsub : tsupport (c • s) ⊆ tsupport s := tsupport_smul_subset_right (fun _ => c) s
    have hcs : IsAdmissible H (c • s) := ⟨hs.1.const_smul c, hs.2.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_distSupport H)) (inter_subset_inter_left _ hsub)⟩
    rw [hH.extendTest_apply hs hχ hc h1,
      hH.extendTest_apply hcs hχ hc fun x hx => h1 x ⟨hsub hx.1, hx.2⟩, smul_comm,
      hH.map_smul _ _ (hs.1.isTestKernel_mul_fun hχ hc)]
  · rw [hadm] at hs
    rw [hS] at hd
    obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
    rw [hH.extendTest_apply hs hχ hc h1]
    exact hH.apply_of_disjoint (hs.1.isTestKernel_mul_fun hχ hc)
      (hd.mono_left (tsupport_smul_subset_right χ s))
  · rw [hadm] at hs
    obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
    have hsub : tsupport (E.projectKernel s) ⊆ tsupport s :=
      closure_mono fun x hx hz => hx (by funext α; simp [FieldBundle.projectKernel, hz])
    have hps : IsAdmissible H (E.projectKernel s) := ⟨hs.1.projectKernel,
      hs.2.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_distSupport H))
        (inter_subset_inter_left _ hsub)⟩
    rw [hH.extendTest_apply hs hχ hc h1,
      hH.extendTest_apply hps hχ hc fun x hx => h1 x ⟨hsub hx.1, hx.2⟩,
      ← projectKernel_mul_fun, hH.apply_projectKernel _ (hs.1.isTestKernel_mul_fun hχ hc)]
  · refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
    obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hC isOpen_univ (subset_univ _)
    have hσs : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    refine (hH.contDiff_family m (fun t => χ • σ t) (contMDiff_pi_space.2 fun α =>
      (hχ.comp contMDiff_snd).mul (contMDiff_pi_space.1 hσ α)) fun t => ⟨univ, univ_mem, _, hc,
        fun t' _ => tsupport_smul_subset_left χ (σ t')⟩).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    have ha : IsAdmissible H (σ t) := ⟨hσs t, hC.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_distSupport H)) (hS ▸ hVC t ht)⟩
    exact hH.extendTest_apply ha hχ hc fun x hx => h1 x (hVC t ht (hS.symm ▸ hx))

end BVTheory
