/-
Functionals whose supports are only proper: cut-offs, uniqueness, and tensor products of them.
-/
import Canon.Lemmas.FieldTheory.BV.Koszul

/-!
# Functionals with proper support

A functional is evaluated on a smooth array whose support meets its own in a compact set, and
there it is additive and local.  The product with a compactly supported function is a functional
with compact support.  For two functionals `F` and `G` on separate points a smooth array is
admissible (`BVTheory.IsTensorAdmissible`) when its slices meet the support of `G` in compact
sets, uniformly over compact sets, and what remains meets the support of `F` in a compact set;
then `tensor F G` is linear in all three arguments.

## Main definitions and results

* `BVTheory.IsDistribution.apply_congr_of_isAdmissible`, `BVTheory.IsDistribution.cutoff_spec`
* `BVTheory.IsDistribution.ext_of_testKernel`: values on test kernels determine a functional.
* `BVTheory.IsTensorAdmissible`, `BVTheory.IsTensorAdmissible.of_related`: the criterion for
  supports related in one pair of places.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ} {F : Functional E k} {G : Functional E l} {s t : Kernel E k}

/-- The sum of admissible arrays is admissible. -/
theorem IsAdmissible.add (hs : IsAdmissible F s) (ht : IsAdmissible F t) :
    IsAdmissible F (s + t) :=
  ⟨hs.1.add ht.1, (hs.2.union ht.2).of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_distSupport F))
    fun _ hx => (tsupport_add s t hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩⟩

/-- Multiples of admissible arrays are admissible. -/
theorem IsAdmissible.const_smul (hs : IsAdmissible F s) (c : ℝ) : IsAdmissible F (c • s) :=
  ⟨hs.1.const_smul c, hs.2.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_distSupport F))
    (inter_subset_inter_left _ (tsupport_smul_subset_right (fun _ => c) s))⟩

/-- The product of an admissible array with a smooth function is admissible. -/
theorem IsAdmissible.mul_fun (hs : IsAdmissible F s) {φ : (Fin k → M) → ℝ}
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) : IsAdmissible F (φ • s) :=
  ⟨hs.1.mul_fun hφ, hs.2.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_distSupport F))
    (inter_subset_inter_left _ (tsupport_smul_subset_right φ s))⟩

/-- A functional takes equal values on admissible arrays that agree near its support. -/
theorem IsDistribution.apply_congr_of_isAdmissible (hF : IsDistribution F) (hs : IsAdmissible F s)
    (ht : IsAdmissible F t) (he : ∀ x ∈ distSupport F, s =ᶠ[𝓝 x] t) : F s = F t := by
  have hz : F (s + (-1 : ℝ) • t) = 0 := by
    refine hF.apply_of_disjoint _ (hs.add (ht.const_smul _))
      (disjoint_left.2 fun x hx hxF => ?_)
    exact notMem_tsupport_iff_eventuallyEq.2 ((he x hxF).mono fun y hy => by simp [hy]) hx
  rw [hF.map_add _ _ hs (ht.const_smul _), hF.map_smul _ _ ht] at hz
  linarith

/-- An admissible array may be multiplied by a function equal to one near the part of the support
that it meets. -/
theorem IsDistribution.apply_mul_fun_of_isAdmissible (hF : IsDistribution F)
    (hs : IsAdmissible F s) {φ : (Fin k → M) → ℝ} (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ)
    (h1 : ∀ x ∈ tsupport s ∩ distSupport F, φ =ᶠ[𝓝 x] 1) : F (φ • s) = F s := by
  refine hF.apply_congr_of_isAdmissible (hs.mul_fun hφ) hs fun x hx => ?_
  by_cases hxs : x ∈ tsupport s
  · exact (h1 x ⟨hxs, hx⟩).mono fun y hy => by simp [hy]
  · exact (notMem_tsupport_iff_eventuallyEq.1 hxs).mono fun y hy => by simp [hy]

/-- Forms with equal values on test kernels have the same support. -/
theorem distSupport_congr {F' : Functional E k} (h : ∀ t, IsTestKernel t → F t = F' t) :
    distSupport F = distSupport F' := by
  ext x
  exact forall₃_congr fun W _ _ => exists_congr fun t =>
    ⟨fun ⟨ht, hs, hne⟩ => ⟨ht, hs, h t ht ▸ hne⟩,
      fun ⟨ht, hs, hne⟩ => ⟨ht, hs, (h t ht).symm ▸ hne⟩⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The product of a functional with a compactly supported function** is a functional with
compact support. -/
theorem IsDistribution.cutoff_spec (hF : IsDistribution F) {φ : (Fin k → M) → ℝ}
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) (hc : IsCompact (tsupport φ)) :
    IsDistribution (mulFunctional φ F) ∧
      distSupport (mulFunctional φ F) ⊆ distSupport F ∩ tsupport φ := by
  have hK : IsCompact (distSupport F ∩ tsupport φ) := hc.inter_left (isClosed_distSupport F)
  have hadm : ∀ {s : Kernel E k}, IsSmoothKernel s → IsAdmissible F (φ • s) := fun hs =>
    (hs.isTestKernel_mul_fun hφ hc).isAdmissible F
  refine isDistribution_of_localised hK (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun ψ hψ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [mulFunctional_apply hs, mulFunctional_apply ht, mulFunctional_apply (hs.add ht),
      ← hF.map_add _ _ (hadm hs) (hadm ht), smul_add]
  · rw [mulFunctional_apply hs, mulFunctional_apply (hs.const_smul c),
      ← hF.map_smul c _ (hadm hs), smul_comm]
  · rw [mulFunctional_apply hs, mulFunctional_apply (hs.mul_fun hψ)]
    refine hF.apply_congr_of_isAdmissible (hadm (hs.mul_fun hψ)) (hadm hs) fun x hx => ?_
    by_cases hxφ : x ∈ tsupport φ
    · exact (h1 x ⟨hx, hxφ⟩).mono fun y hy => by simp [hy]
    · exact (notMem_tsupport_iff_eventuallyEq.1 hxφ).mono fun y hy => by simp [hy]
  · rw [mulFunctional_apply hs.projectKernel, mulFunctional_apply hs, ← projectKernel_mul_fun,
      hF.apply_projectKernel _ (hadm hs)]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    simp only [mulFunctional_apply (hσ' _)]
    exact hF.contDiff_family m (fun t => φ • σ t)
      (contMDiff_pi_space.2 fun α => (hφ.comp contMDiff_snd).mul (contMDiff_pi_space.1 hσ α))
      fun t₀ => ⟨univ, univ_mem, _, hc,
        fun t _ => inter_subset_left.trans (tsupport_smul_subset_left φ (σ t))⟩

/-- **Functionals are determined by their values on test kernels**, whatever their supports. -/
theorem IsDistribution.ext_of_testKernel {F' : Functional E k} (hF : IsDistribution F)
    (hF' : IsDistribution F') (h : ∀ t, IsTestKernel t → F t = F' t) : F = F' := by
  have hS := distSupport_congr h
  funext s
  by_cases hs : IsAdmissible F s
  · obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
    rw [← hF.apply_mul_fun_of_isAdmissible hs hχ h1,
      ← hF'.apply_mul_fun_of_isAdmissible ⟨hs.1, hS ▸ hs.2⟩ hχ (hS ▸ h1)]
    exact h _ (hs.1.isTestKernel_mul_fun hχ hc)
  · rw [hF.apply_of_not_isAdmissible s hs,
      hF'.apply_of_not_isAdmissible s fun hs' => hs ⟨hs'.1, hS.symm ▸ hs'.2⟩]

/-! ### Arrays admissible for a tensor product -/

/-- The smooth array `s` is **admissible for `tensor F G`**: over a compact set of the first
points its slices meet the support of `G` in one compact set, and the points over which they
meet it lie in the support of `F` only in a compact set. -/
structure IsTensorAdmissible (F : Functional E k) (G : Functional E l) (s : Kernel E (k + l)) :
    Prop where
  /-- The array is smooth. -/
  isSmoothKernel : IsSmoothKernel s
  /-- The slices meet the support of `G` in compact sets, uniformly over compact sets. -/
  isCompact_over : ∀ X : Set (Fin k → M), IsCompact X →
    IsCompact {y ∈ distSupport G | ∃ x ∈ X, Fin.append x y ∈ tsupport s}
  /-- The points over which they meet it lie in the support of `F` in a compact set. -/
  isCompact : IsCompact {x ∈ distSupport F | ∃ y ∈ distSupport G, Fin.append x y ∈ tsupport s}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The support of a slice lies over that of the array. -/
theorem tsupport_tensorSlice_subset (s : Kernel E (k + l)) (x : Fin k → M)
    (α : Fin k → Fin E.size) :
    tsupport (tensorSlice x α s) ⊆ {y | Fin.append x y ∈ tsupport s} :=
  closure_minimal (fun y hy => subset_closure fun hz => hy (by funext β; simp [tensorSlice, hz]))
    ((isClosed_tsupport s).preimage
      ((contMDiff_append (n := n)).continuous.comp (continuous_const.prodMk continuous_id)))

namespace IsTensorAdmissible

variable {s t : Kernel E (k + l)}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The slices are admissible. -/
theorem isAdmissible_slice (h : IsTensorAdmissible F G s) (x : Fin k → M)
    (α : Fin k → Fin E.size) : IsAdmissible G (tensorSlice x α s) :=
  ⟨h.isSmoothKernel.tensorSlice x α, (h.isCompact_over {x} isCompact_singleton).of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_distSupport G))
    fun _ hy => ⟨hy.2, x, rfl, tsupport_tensorSlice_subset s x α hy.1⟩⟩

/-- The functional on the slices gives a smooth array. -/
theorem isSmoothKernel_apply (h : IsTensorAdmissible F G s) (hG : IsDistribution G) :
    IsSmoothKernel (fun x α => G (tensorSlice x α s) : Kernel E k) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  intro x₀
  obtain ⟨X, hX, hX₀⟩ := exists_compact_mem_nhds x₀
  obtain ⟨ψ, hψ, hψc, -, h1⟩ := exists_pow_cutoff (n := n) (h.isCompact_over X hX) isOpen_univ
    (subset_univ _)
  obtain ⟨hG', hGs⟩ := hG.cutoff_spec hψ hψc
  refine (isSmoothKernel_apply_tensorSlice hG' ((hψc.inter_left
    (isClosed_distSupport G)).of_isClosed_subset (isClosed_distSupport _) hGs)
    h.isSmoothKernel x₀).congr_of_eventuallyEq ?_
  filter_upwards [hX₀] with x hx
  funext α
  rw [mulFunctional_apply (h.isSmoothKernel.tensorSlice x α)]
  exact (hG.apply_mul_fun_of_isAdmissible (h.isAdmissible_slice x α) hψ fun y hy =>
    h1 y ⟨hy.2, x, hx, tsupport_tensorSlice_subset s x α hy.1⟩).symm

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The functional on the slices gives an array supported where slices meet its support. -/
theorem tsupport_apply_subset (h : IsTensorAdmissible F G s) (hG : IsDistribution G) :
    tsupport (fun x α => G (tensorSlice x α s) : Kernel E k) ⊆
      {x | ∃ y ∈ distSupport G, Fin.append x y ∈ tsupport s} := by
  intro x₀ hx₀
  by_contra hn
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨X, hX, hX₀⟩ := exists_compact_mem_nhds x₀
  have hC := h.isCompact_over X hX
  obtain ⟨u, v, hu, -, hxu, hCv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := x₀)) hC
    ((isClosed_tsupport s).isOpen_compl.preimage
      (contMDiff_append (n := n)).continuous) (by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
    obtain rfl : x = x₀ := hx
    exact hn ⟨y, hy.1, hxy⟩)
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx₀
  filter_upwards [hX₀, hu.mem_nhds (hxu rfl)] with x hx hxu
  funext α
  refine hG.apply_of_disjoint _ (h.isAdmissible_slice x α) (disjoint_left.2 fun y hy hyG => ?_)
  have hxy := tsupport_tensorSlice_subset s x α hy
  exact huv (mk_mem_prod hxu (hCv ⟨hyG, x, hx, hxy⟩)) hxy

/-- The functional on the slices gives an array admissible for the other functional. -/
theorem isAdmissible_apply (h : IsTensorAdmissible F G s) (hG : IsDistribution G) :
    IsAdmissible F (fun x α => G (tensorSlice x α s)) :=
  ⟨h.isSmoothKernel_apply hG, h.isCompact.of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_distSupport F))
    fun _ hx => ⟨hx.2, h.tsupport_apply_subset hG hx.1⟩⟩

/-- The tensor product is additive in the array. -/
theorem tensor_add (hs : IsTensorAdmissible F G s) (ht : IsTensorAdmissible F G t)
    (hF : IsDistribution F) (hG : IsDistribution G) :
    tensor F G (s + t) = tensor F G s + tensor F G t := by
  rw [tensor_apply, tensor_apply, tensor_apply,
    ← hF.map_add _ _ (hs.isAdmissible_apply hG) (ht.isAdmissible_apply hG)]
  congr 1
  funext x α
  show G _ = G _ + G _
  rw [← hG.map_add _ _ (hs.isAdmissible_slice x α) (ht.isAdmissible_slice x α)]
  congr 1
  funext y β
  simp [tensorSlice, mul_add]

/-- The tensor product is additive in the second functional. -/
theorem tensor_add_right {G' : Functional E l} (hs : IsTensorAdmissible F G s)
    (hs' : IsTensorAdmissible F G' s) (hF : IsDistribution F) (hG : IsDistribution G)
    (hG' : IsDistribution G') : tensor F (G + G') s = tensor F G s + tensor F G' s := by
  rw [tensor_apply, tensor_apply, tensor_apply,
    ← hF.map_add _ _ (hs.isAdmissible_apply hG) (hs'.isAdmissible_apply hG')]
  rfl

/-- A function equal to one near the points that count may be put into the first functional. -/
theorem tensor_mulFunctional (h : IsTensorAdmissible F G s) (hF : IsDistribution F)
    (hG : IsDistribution G) {χ : (Fin k → M) → ℝ} (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ)
    (h1 : ∀ x ∈ distSupport F, (∃ y ∈ distSupport G, Fin.append x y ∈ tsupport s) →
      χ =ᶠ[𝓝 x] 1) : tensor (mulFunctional χ F) G s = tensor F G s := by
  rw [tensor_apply, tensor_apply, mulFunctional_apply (h.isSmoothKernel_apply hG)]
  exact hF.apply_mul_fun_of_isAdmissible (h.isAdmissible_apply hG) hχ fun x hx =>
    h1 x hx.2 (h.tsupport_apply_subset hG hx.1)

end IsTensorAdmissible

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The criterion for supports related in one pair of places.** The array vanishes unless the
`a`-th point of `F` and the `b`-th of `G` are related by a relation proper on both sides, the
functionals have proper support, and one of them has compact support or the array vanishes
unless some point lies in a fixed compact set. -/
theorem IsTensorAdmissible.of_related {s : Kernel E (k + l)} (hs : IsSmoothKernel s)
    {R : Set (M × M)} (hR₁ : ∀ C : Set M, IsCompact C → IsCompact (R ∩ Prod.fst ⁻¹' C))
    (hR₂ : ∀ C : Set M, IsCompact C → IsCompact (R ∩ Prod.snd ⁻¹' C)) (a : Fin k) (b : Fin l)
    (hrel : ∀ x y, Fin.append x y ∈ tsupport s → (x a, y b) ∈ R)
    (hF : HasProperSupport F) (hG : HasProperSupport G)
    (hc : IsCompact (distSupport F) ∨ IsCompact (distSupport G) ∨
      ∃ C : Set M, IsCompact C ∧ ∀ z ∈ tsupport s, ∃ p, z p ∈ C) :
    IsTensorAdmissible F G s := by
  have hcl := (isClosed_tsupport s).preimage (contMDiff_append (n := n) (k := k) (l := l)).continuous
  -- the part of the support of `G` related to points over a compact set
  let right : Set (Fin k → M) → Set (Fin l → M) := fun X =>
    distSupport G ∩ {y | y b ∈ Prod.snd '' (R ∩ Prod.fst ⁻¹' ((fun x => x a) '' X))}
  have hright : ∀ X, IsCompact X → IsCompact (right X) := fun X hX =>
    hG b _ ((hR₁ _ (hX.image (continuous_apply a))).image continuous_snd)
  have hmemR : ∀ X x y, x ∈ X → y ∈ distSupport G → Fin.append x y ∈ tsupport s → y ∈ right X :=
    fun X x y hx hy hxy => ⟨hy, ⟨(x a, y b), ⟨hrel x y hxy, x, hx, rfl⟩, rfl⟩⟩
  let left : Set (Fin l → M) → Set (Fin k → M) := fun Y =>
    distSupport F ∩ {x | x a ∈ Prod.fst '' (R ∩ Prod.snd ⁻¹' ((fun y => y b) '' Y))}
  have hleft : ∀ Y, IsCompact Y → IsCompact (left Y) := fun Y hY =>
    hF a _ ((hR₂ _ (hY.image (continuous_apply b))).image continuous_fst)
  have hmemL : ∀ Y x y, y ∈ Y → x ∈ distSupport F → Fin.append x y ∈ tsupport s → x ∈ left Y :=
    fun Y x y hy hx hxy => ⟨hx, ⟨(x a, y b), ⟨hrel x y hxy, y, hy, rfl⟩, rfl⟩⟩
  refine ⟨hs, fun X hX => ?_, ?_⟩
  · convert ((hX.prod (hright X hX)).inter_right hcl).image continuous_snd using 1
    ext y
    exact ⟨fun ⟨hy, x, hx, hxy⟩ => ⟨(x, y), ⟨⟨hx, hmemR X x y hx hy hxy⟩, hxy⟩, rfl⟩,
      fun ⟨p, ⟨⟨hx, hy⟩, hxy⟩, e⟩ => e ▸ ⟨hy.1, p.1, hx, hxy⟩⟩
  · obtain ⟨KF, hKF, hKFs, hmem⟩ : ∃ KF : Set (Fin k → M), IsCompact KF ∧ KF ⊆ distSupport F ∧
        ∀ x y, x ∈ distSupport F → y ∈ distSupport G → Fin.append x y ∈ tsupport s → x ∈ KF := by
      rcases hc with hFc | hGc | ⟨C, hC, hCs⟩
      · exact ⟨_, hFc, subset_rfl, fun _ _ hx _ _ => hx⟩
      · exact ⟨left _, hleft _ hGc, inter_subset_left,
          fun x y hx hy hxy => hmemL _ x y hy hx hxy⟩
      · have hF₀ : IsCompact (⋃ i, distSupport F ∩ {x | x i ∈ C}) :=
          isCompact_iUnion fun i => hF i C hC
        have hG₀ : IsCompact (⋃ i, distSupport G ∩ {y | y i ∈ C}) :=
          isCompact_iUnion fun i => hG i C hC
        refine ⟨_, hF₀.union (hleft _ hG₀),
          union_subset (iUnion_subset fun i => inter_subset_left) inter_subset_left,
          fun x y hx hy hxy => ?_⟩
        obtain ⟨p, hp⟩ := hCs _ hxy
        revert hp
        refine Fin.addCases (fun i hp => ?_) (fun i hp => ?_) p
        · exact .inl (mem_iUnion.2 ⟨i, hx, by simpa using hp⟩)
        · exact .inr (hmemL _ x y (mem_iUnion.2 ⟨i, hy, by simpa using hp⟩) hx hxy)
    convert ((hKF.prod (hright KF hKF)).inter_right hcl).image continuous_fst using 1
    ext x
    refine ⟨fun ⟨hx, y, hy, hxy⟩ => ?_, fun ⟨p, ⟨⟨hx, hy⟩, hxy⟩, e⟩ => ?_⟩
    · have hx' := hmem x y hx hy hxy
      exact ⟨(x, y), ⟨⟨hx', hmemR KF x y hx' hy hxy⟩, hxy⟩, rfl⟩
    · exact e ▸ ⟨hKFs hx, p.2, hy.1, hxy⟩

end BVTheory
