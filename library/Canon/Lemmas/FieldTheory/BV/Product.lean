/-
Tensor products, permutations and finite sums of functionals with compact support.
-/
import Canon.Lemmas.FieldTheory.BV.Slice
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact

/-!
# Products of functionals with compact support

The tensor product of two functionals with compact support is one, with support in the product of
the supports; so are the permutations of the factors and finite sums, hence the shuffle product.
The operations of `Canon.FieldTheory.BV.Functional` are only meant on smooth arrays, so the
statements are about any function that agrees with them there and vanishes elsewhere.

## Main results

* `BVTheory.IsDistribution.tensor_spec`, `BVTheory.IsDistribution.reindex_spec`
* `BVTheory.exists_isDistribution_sum`, `BVTheory.IsDistribution.shuffleProduct_spec`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ}

/-! ### Appending -/

/-- Appending tuples of points is smooth. -/
theorem contMDiff_append :
    ContMDiff ((powModel n k).prod (powModel n l)) (powModel n (k + l)) ∞
      fun p : (Fin k → M) × (Fin l → M) => Fin.append p.1 p.2 :=
  contMDiff_pow_iff.2 fun i => Fin.addCases
    (fun j => by
      simpa [Function.comp_def] using (contMDiff_pow_apply (n := n) (M := M) j).comp
        (contMDiff_fst (I := powModel n k) (J := powModel n l)))
    (fun j => by
      simpa [Function.comp_def] using (contMDiff_pow_apply (n := n) (M := M) j).comp
        (contMDiff_snd (I := powModel n k) (J := powModel n l))) i

/-- The degree of two words appended is the sum of their degrees. -/
theorem wordDegree_append (α : Fin k → Fin E.size) (β : Fin l → Fin E.size) :
    E.wordDegree (Fin.append α β) = E.wordDegree α + E.wordDegree β := by
  simp [FieldBundle.wordDegree, Fin.sum_univ_add]

/-- The projector connects only words of the same degree. -/
theorem wordDegree_eq_of_prod_proj_ne_zero {x : Fin k → M} {α α' : Fin k → Fin E.size}
    (h : ∏ i, E.proj (x i) (α i) (α' i) ≠ 0) : E.wordDegree α = E.wordDegree α' :=
  Finset.sum_congr rfl fun i _ => by
    by_contra hne
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (E.proj_eq_zero _ _ _ hne))

/-- The slice of an array at the first `k` points and letters, with the sign of passing the rest
past them. -/
def tensorSlice (x : Fin k → M) (α : Fin k → Fin E.size) (s : Kernel E (k + l)) : Kernel E l :=
  fun y β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) * s (Fin.append x y) (Fin.append α β)

/-- The tensor product through slices. -/
theorem tensor_apply (F : Functional E k) (G : Functional E l) (s : Kernel E (k + l)) :
    tensor F G s = F fun x α => G (tensorSlice x α s) := rfl

/-- A slice of a smooth array is smooth. -/
theorem IsSmoothKernel.tensorSlice {s : Kernel E (k + l)} (hs : IsSmoothKernel s)
    (x : Fin k → M) (α : Fin k → Fin E.size) : IsSmoothKernel (tensorSlice x α s) :=
  contMDiff_pi_space.2 fun β => contMDiff_const.mul ((contMDiff_pi_space.1 hs (Fin.append α β)).comp
    (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id)))

variable [IsManifold (𝓡 n) ∞ M]

/-- A functional applied to the slices of a smooth family of arrays depends smoothly on the
parameter and the point. -/
theorem contMDiff_apply_tensorSlice {G : Functional E l} (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {m : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → Kernel E (k + l))
    (hσ : ContMDiff ((𝓡 m).prod (powModel n (k + l))) 𝓘(ℝ, (Fin (k + l) → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin (k + l) → M) => σ p.1 p.2) :
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) =>
        fun α => G (tensorSlice p.2 α (σ p.1)) := by
  refine contMDiff_pi_space.2 fun α =>
    hG.contMDiff_apply_family hGc (fun t x => tensorSlice x α (σ t)) ?_
  refine contMDiff_pi_space.2 fun β => contMDiff_const.mul ?_
  exact (contMDiff_pi_space.1 hσ (Fin.append α β)).comp
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_append.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))

/-- A functional applied to the slices of a smooth array gives a smooth array. -/
theorem isSmoothKernel_apply_tensorSlice {G : Functional E l} (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    IsSmoothKernel (fun x α => G (tensorSlice x α s) : Kernel E k) := by
  have h := contMDiff_apply_tensorSlice hG hGc (m := 0) (fun _ => s) (hs.comp contMDiff_snd)
  exact h.comp ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

variable [T2Space M]

/-- **The tensor product of functionals with compact support** is one, with support in the product
of the supports. -/
theorem IsDistribution.tensor_spec {F : Functional E k} {G : Functional E l}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {H : Functional E (k + l)}
    (hH : ∀ s, IsSmoothKernel s → H s = tensor F G s) (hH0 : ∀ s, ¬IsSmoothKernel s → H s = 0) :
    IsDistribution H ∧ distSupport H ⊆
      (fun p : (Fin k → M) × (Fin l → M) => Fin.append p.1 p.2) ''
        (distSupport F ×ˢ distSupport G) := by
  have hcont : Continuous fun p : (Fin k → M) × (Fin l → M) => Fin.append p.1 p.2 :=
    (contMDiff_append (n := n)).continuous
  have hsl : ∀ s : Kernel E (k + l), IsSmoothKernel s →
      IsSmoothKernel (fun x α => G (tensorSlice x α s) : Kernel E k) :=
    fun s hs => isSmoothKernel_apply_tensorSlice hG hGc hs
  refine isDistribution_of_localised ((hFc.prod hGc).image hcont) (fun s t hs ht => ?_)
    (fun c s hs => ?_) hH0 (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [hH s hs, hH t ht, hH _ (hs.add ht), tensor_apply, tensor_apply, tensor_apply,
      ← hF.map_add _ _ ((isAdmissible_iff hFc).2 (hsl s hs)) ((isAdmissible_iff hFc).2 (hsl t ht))]
    congr 1
    funext x α
    show G _ = G _ + G _
    rw [← hG.map_add _ _ ((isAdmissible_iff hGc).2 (hs.tensorSlice x α))
      ((isAdmissible_iff hGc).2 (ht.tensorSlice x α))]
    congr 1
    funext y β
    simp [tensorSlice, mul_add]
  · rw [hH s hs, hH _ (hs.const_smul c), tensor_apply, tensor_apply,
      ← hF.map_smul c _ ((isAdmissible_iff hFc).2 (hsl s hs))]
    congr 1
    funext x α
    show G _ = c * G _
    rw [← hG.map_smul c _ ((isAdmissible_iff hGc).2 (hs.tensorSlice x α))]
    congr 1
    funext y β
    simp [tensorSlice, mul_left_comm]
  · rw [hH s hs, hH _ (hs.mul_fun hφ), tensor_apply, tensor_apply]
    refine hF.apply_congr hFc (hsl _ (hs.mul_fun hφ)) (hsl s hs) fun x₀ hx₀ => ?_
    obtain ⟨O, hOsub, hO, hKO⟩ : ∃ O ⊆ {z | φ z = 1}, IsOpen O ∧
        (fun p : (Fin k → M) × (Fin l → M) => Fin.append p.1 p.2) ''
          (distSupport F ×ˢ distSupport G) ⊆ O :=
      ⟨interior {z | φ z = 1}, interior_subset, isOpen_interior,
        fun z hz => mem_interior_iff_mem_nhds.2 (h1 z hz)⟩
    obtain ⟨u, v, hu, -, hxu, hGv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := x₀)) hGc (hO.preimage hcont) (by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        rw [mem_singleton_iff] at hx
        exact hKO ⟨(x, y), ⟨hx ▸ hx₀, hy⟩, rfl⟩)
    refine Filter.eventually_of_mem (hu.mem_nhds (hxu rfl)) fun x hx => funext fun α => ?_
    refine hG.apply_congr hGc ((hs.mul_fun hφ).tensorSlice x α) (hs.tensorSlice x α) fun y hy => ?_
    have hnear : ∀ᶠ y' in 𝓝 y, φ (Fin.append x y') = 1 :=
      Filter.Eventually.mono ((hO.preimage (hcont.comp (continuous_const.prodMk continuous_id))
        ).mem_nhds (huv (mk_mem_prod hx (hGv hy)))) fun y' hy' => hOsub hy'
    filter_upwards [hnear] with y' hy'
    funext β
    simp [tensorSlice, hy']
  · rw [hH s hs, hH _ hs.projectKernel, tensor_apply, tensor_apply,
      ← hF.apply_projectKernel (fun x α => G (tensorSlice x α s))
        ((isAdmissible_iff hFc).2 (hsl s hs))]
    congr 1
    funext x α
    let T : (Fin k → Fin E.size) → Kernel E l := fun α' =>
      (∏ i, E.proj (x i) (α i) (α' i)) • tensorSlice x α' s
    have hT : ∀ α', IsSmoothKernel (T α') := fun α' => (hs.tensorSlice x α').const_smul _
    have e : tensorSlice x α (E.projectKernel s) = E.projectKernel (∑ α', T α') := by
      funext y β
      simp only [tensorSlice, FieldBundle.projectKernel, Finset.sum_apply, T, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [← (Fin.appendEquiv k l).sum_comp (fun γ : Fin (k + l) → Fin E.size =>
        (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
          ((∏ i, E.proj (Fin.append x y i) (Fin.append α β i) (γ i)) * s (Fin.append x y) γ)),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun α' _ => ?_
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
        Fin.append_right]
      by_cases h : ∏ i, E.proj (x i) (α i) (α' i) = 0
      · simp [h]
      by_cases h' : ∏ i, E.proj (y i) (β i) (β' i) = 0
      · simp [h']
      rw [wordDegree_eq_of_prod_proj_ne_zero h, wordDegree_eq_of_prod_proj_ne_zero h']
      ring
    show G (tensorSlice x α (E.projectKernel s)) = E.projectKernel _ x α
    rw [e, hG.apply_projectKernel _ ((isAdmissible_iff hGc).2 (isSmoothKernel_sum _ fun α' _ => hT α')),
      hG.map_sum hGc _ fun α' _ => hT α']
    exact Finset.sum_congr rfl fun α' _ =>
      hG.map_smul _ _ ((isAdmissible_iff hGc).2 (hs.tensorSlice x α'))
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    have heq : (fun t => H (σ t)) = fun t => F fun x α => G (tensorSlice x α (σ t)) :=
      funext fun t => hH _ (hσ' t)
    rw [heq]
    exact hF.contDiff_family m _ (contMDiff_apply_tensorSlice hG hGc σ hσ)
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun _ _ => inter_subset_right⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Permuting the factors commutes with the projection to the sections of the bundle. -/
theorem projectKernel_reindex (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    E.projectKernel (reindex π s) = reindex π (E.projectKernel s) := by
  funext x α
  simp only [FieldBundle.projectKernel, reindex, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun β => ?_
  have hprod : ∏ i, E.proj ((x ∘ π) i) ((α ∘ π) i) ((β ∘ π) i) =
      ∏ i, E.proj (x i) (α i) (β i) := Equiv.prod_comp π fun i => E.proj (x i) (α i) (β i)
  show _ = koszulSign π α *
    ((∏ i, E.proj ((x ∘ π) i) ((α ∘ π) i) ((β ∘ π) i)) * s (x ∘ π) (β ∘ π))
  rw [hprod]
  by_cases h : ∏ i, E.proj (x i) (α i) (β i) = 0
  · simp [h]
  have hdeg : ∀ i, E.degree (α i) = E.degree (β i) := fun i => by
    by_contra hne
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (E.proj_eq_zero _ _ _ hne))
  have hsign : koszulSign π α = koszulSign π β := by simp only [koszulSign, hdeg]
  rw [hsign]
  ring

/-- **A functional with compact support with its factors permuted** is one. -/
theorem IsDistribution.reindex_spec {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (π : Equiv.Perm (Fin k)) {H : Functional E k}
    (hH : ∀ s, IsSmoothKernel s → H s = F (reindex π s))
    (hH0 : ∀ s, ¬IsSmoothKernel s → H s = 0) :
    IsDistribution H ∧ distSupport H ⊆ (fun x : Fin k → M => x ∘ π) '' distSupport F := by
  refine isDistribution_of_localised
    (hFc.image (continuous_pi fun i => continuous_apply (π i))) (fun s t hs ht => ?_)
    (fun c s hs => ?_) hH0 (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [hH s hs, hH t ht, hH _ (hs.add ht), ← hF.map_add _ _
      ((isAdmissible_iff hFc).2 (hs.reindex π)) ((isAdmissible_iff hFc).2 (ht.reindex π))]
    congr 1
    funext x α
    simp [reindex, mul_add]
  · rw [hH s hs, hH _ (hs.const_smul c),
      ← hF.map_smul c _ ((isAdmissible_iff hFc).2 (hs.reindex π))]
    congr 1
    funext x α
    simp [reindex, mul_left_comm]
  · rw [hH s hs, hH _ (hs.mul_fun hφ)]
    refine hF.apply_congr hFc ((hs.mul_fun hφ).reindex π) (hs.reindex π) fun x hx => ?_
    have hnear : ∀ᶠ x' in 𝓝 x, φ (x' ∘ π) = 1 :=
      (continuous_pi fun i => continuous_apply (π i)).continuousAt.eventually
        (h1 (x ∘ π) ⟨x, hx, rfl⟩)
    filter_upwards [hnear] with x' hx'
    funext α
    simp [reindex, hx']
  · rw [hH s hs, hH _ hs.projectKernel, ← projectKernel_reindex,
      hF.apply_projectKernel _ ((isAdmissible_iff hFc).2 (hs.reindex π))]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    simp only [hH _ (hσ' _)]
    exact hF.contDiff_family m (fun t => reindex π (σ t)) (contMDiff_pi_space.2 fun α =>
      contMDiff_const.mul ((contMDiff_pi_space.1 hσ (α ∘ π)).comp
        (contMDiff_fst.prodMk ((contMDiff_pow_comp π).comp contMDiff_snd))))
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun _ _ => inter_subset_right⟩

/-- A finite sum of functionals with compact support is one. -/
theorem exists_isDistribution_sum {ι : Type*} (t : Finset ι) {G : ι → Functional E k}
    (hG : ∀ i ∈ t, IsDistribution (G i)) (hGc : ∀ i ∈ t, IsCompact (distSupport (G i))) :
    IsDistribution (∑ i ∈ t, G i) ∧ distSupport (∑ i ∈ t, G i) ⊆ ⋃ i ∈ t, distSupport (G i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2⟩ := isDistribution_of_localised (H := (0 : Functional E k)) isCompact_empty
      (fun _ _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ => rfl) fun _ _ _ => contDiff_const
    exact ⟨by simpa using h1, by simpa using h2⟩
  | @insert a t ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hG i (Finset.mem_insert_of_mem hi))
      fun i hi => hGc i (Finset.mem_insert_of_mem hi)
    have hc : IsCompact (distSupport (∑ i ∈ t, G i)) :=
      (t.isCompact_biUnion fun i hi => hGc i (Finset.mem_insert_of_mem hi)).of_isClosed_subset
        (isClosed_distSupport _) h2
    obtain ⟨h3, h4⟩ := (hG a (Finset.mem_insert_self a t)).add_spec h1
      (hGc a (Finset.mem_insert_self a t)) hc
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact ⟨h3, h4.trans (union_subset_union_right _ h2)⟩

open scoped Classical in
/-- **The shuffle product of functionals with compact support** is one, with support in the
permuted products of the supports. -/
theorem IsDistribution.shuffleProduct_spec {F : Functional E k} {G : Functional E l}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {H : Functional E (k + l)}
    (hH : ∀ s, IsSmoothKernel s → H s = shuffleProduct F G s)
    (hH0 : ∀ s, ¬IsSmoothKernel s → H s = 0) :
    IsDistribution H ∧ distSupport H ⊆ ⋃ π ∈ shuffles k l,
      (fun x : Fin (k + l) → M => x ∘ π) '' ((fun p : (Fin k → M) × (Fin l → M) =>
        Fin.append p.1 p.2) '' (distSupport F ×ˢ distSupport G)) := by
  obtain ⟨hT, hTs⟩ := hF.tensor_spec hFc hG hGc
    (H := fun s => if IsSmoothKernel s then tensor F G s else 0)
    (fun s hs => if_pos hs) (fun s hs => if_neg hs)
  have hTc : IsCompact (distSupport fun s => if IsSmoothKernel s then tensor F G s else 0) :=
    ((hFc.prod hGc).image (contMDiff_append (n := n)).continuous).of_isClosed_subset
      (isClosed_distSupport _) hTs
  let P : Equiv.Perm (Fin (k + l)) → Functional E (k + l) := fun π s =>
    if IsSmoothKernel s then tensor F G (reindex π s) else 0
  have hP : ∀ π, IsDistribution (P π) ∧ distSupport (P π) ⊆
      (fun x : Fin (k + l) → M => x ∘ π) '' ((fun p : (Fin k → M) × (Fin l → M) =>
        Fin.append p.1 p.2) '' (distSupport F ×ˢ distSupport G)) := fun π => by
    obtain ⟨h1, h2⟩ := hT.reindex_spec hTc π (H := P π)
      (fun s hs => (if_pos hs).trans (if_pos (hs.reindex π)).symm) (fun s hs => if_neg hs)
    exact ⟨h1, h2.trans (image_mono hTs)⟩
  have e : H = ∑ π ∈ shuffles k l, P π := funext fun s => by
    rw [Finset.sum_apply]
    by_cases hs : IsSmoothKernel s
    · rw [hH s hs]
      exact Finset.sum_congr rfl fun π _ => (if_pos hs).symm
    · rw [hH0 s hs]
      exact (Finset.sum_eq_zero fun π _ => if_neg hs).symm
  obtain ⟨h1, h2⟩ := exists_isDistribution_sum (shuffles k l) (fun π _ => (hP π).1)
    fun π _ => (((hFc.prod hGc).image (contMDiff_append (n := n)).continuous).image
      (continuous_pi fun i => continuous_apply (π i))).of_isClosed_subset
      (isClosed_distSupport _) (hP π).2
  rw [e]
  exact ⟨h1, h2.trans (iUnion₂_mono fun π _ => (hP π).2)⟩

end BVTheory
