/-
The functionals that take the value of a field array at given points.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.VisibleArrays

/-!
# Values at points

The value at given points of the projection of an array to the sections of the bundle is a
functional.  Tensor products of such values are again values at points, up to a sign, and on
symmetric arrays so are products, up to a factor.

## Main definitions and results

* `BVTheory.pointValue`: the value at points.
* `BVTheory.pointValue_mem`: it is a functional.
* `BVTheory.tensor_pointValue`: tensor products.
* `BVTheory.mulTerm_pointValue`: products.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {k l : ℕ} {p q : ℤ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The value at the points `y`, in the letters `α`, of the projection of an array to the sections
of the bundle. -/
def pointValue (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) : Functional E k :=
  onSmooth fun s => E.projectKernel s y α

/-- Values at points are functionals. -/
theorem pointValue_mem {y : Fin k → EuclideanSpace ℝ (Fin n)} {α : Fin k → Fin E.size}
    (hy : ∀ i, y i ∈ U) (hq : E.wordDegree α + q = 0) :
    pointValue y α ∈ slotTerms E (fun _ : Fin k => U) q := by
  obtain ⟨h1, h2⟩ := isDistribution_of_localised (H := pointValue (E := E) y α)
    (isCompact_singleton (x := y)) (fun s t hs ht => by
      simp [pointValue, onSmooth_apply _ hs, onSmooth_apply _ ht, onSmooth_apply _ (hs.add ht),
        FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib])
    (fun c s hs => by
      simp [pointValue, onSmooth_apply _ hs, onSmooth_apply _ (hs.const_smul c),
        FieldBundle.projectKernel, Finset.mul_sum, mul_left_comm])
    (fun s hs => onSmooth_of_not _ hs) (fun φ hφ h1 s hs => by
      have : φ y = 1 := (h1 y rfl).eq_of_nhds
      simp [pointValue, onSmooth_apply _ hs, onSmooth_apply _ (hs.mul_fun hφ),
        projectKernel_mul_fun, this])
    (fun s hs => by
      rw [pointValue, onSmooth_apply _ hs, onSmooth_apply _ hs.projectKernel,
        projectKernel_projectKernel]) fun m σ hσ => by
      have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
        hσ.comp (contMDiff_const.prodMk contMDiff_id)
      simp only [pointValue, onSmooth_apply _ (hσ' _), FieldBundle.projectKernel]
      exact ContDiff.sum fun β _ => contDiff_const.mul ((contDiff_apply ℝ ℝ β).comp
        ((contMDiff_family_iff_contDiff.1 hσ).comp (contDiff_id.prodMk contDiff_const)))
  refine ⟨h1, isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) h2,
    fun x hx i _ => ?_, fun t ht h0 => ?_⟩
  · rw [h2 hx]
    exact hy i
  · rw [pointValue, onSmooth_apply _ ht.1]
    refine Finset.sum_eq_zero fun β _ => ?_
    by_cases h : ∏ i, E.proj (y i) (α i) (β i) = 0
    · rw [h, zero_mul]
    · rw [h0 _ _ (by rwa [← wordDegree_eq_of_prod_proj_ne_zero h]), mul_zero]

/-- **The tensor product of values at points** is the value at all the points, up to a sign. -/
theorem tensor_pointValue (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size)
    (z : Fin l → EuclideanSpace ℝ (Fin n)) (β : Fin l → Fin E.size) {s : Kernel E (k + l)}
    (hs : IsSmoothKernel s) :
    tensor (pointValue y α) (pointValue z β) s =
      (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
        E.projectKernel s (Fin.append y z) (Fin.append α β) := by
  have hz := pointValue_mem (E := E) (U := univ) (y := z) (α := β) (fun _ => trivial)
    (add_neg_cancel _)
  rw [tensor_apply, pointValue, onSmooth_apply _ (isSmoothKernel_apply_tensorSlice hz.1 hz.2.1 hs)]
  simp only [pointValue, onSmooth_apply _ (hs.tensorSlice _ _)]
  simp only [FieldBundle.projectKernel, tensorSlice, Finset.mul_sum]
  rw [← (Fin.appendEquiv k l).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  by_cases h : ∏ i, E.proj (y i) (α i) (γ i) = 0
  · simp [h]
  by_cases h' : ∏ i, E.proj (z i) (β i) (δ i) = 0
  · simp [h']
  rw [wordDegree_eq_of_prod_proj_ne_zero h, wordDegree_eq_of_prod_proj_ne_zero h']
  ring

/-- On a symmetric array the average of a functional over the permutations is the functional. -/
theorem symmetrise_apply_of_reindex_eq (F : Functional E k) {s : Kernel E k}
    (hs : IsSmoothKernel s) (h : ∀ π, reindex π s = s) : symmetrise F s = F s := by
  simp [symmetrise, permuteFunctional, hs, h, Fintype.card_perm, Nat.factorial_ne_zero]

/-- On a symmetric array averages may be left out of tensor products. -/
theorem tensor_symmetrise {W : Fin l → Set (EuclideanSpace ℝ (Fin n))} (F : Functional E k)
    {G : Functional E l} (hG : G ∈ slotTerms E W p)
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) (h : ∀ π, reindex π s = s) :
    tensor (symmetrise F) (symmetrise G) s = tensor F G s := by
  have hslice : ∀ x α, symmetrise G (tensorSlice x α s) = G (tensorSlice x α s) := fun x α =>
    symmetrise_apply_of_reindex_eq G (hs.tensorSlice x α) fun τ => by
      have e := tensorSlice_reindex_blockPerm 1 τ s x α
      rw [h, koszulSign_one, one_smul] at e
      exact e.symm
  rw [tensor_apply, tensor_apply]
  simp only [hslice]
  refine symmetrise_apply_of_reindex_eq F (isSmoothKernel_apply_tensorSlice hG.1 hG.2.1 hs)
    fun σ => funext fun x => funext fun α => ?_
  have e := tensorSlice_reindex_blockPerm σ 1 s x α
  rw [h, reindex_one] at e
  rw [e, hG.1.map_smul _ _ ((isAdmissible_iff hG.2.1).2 (hs.tensorSlice _ _))]
  rfl

/-- **Products of values at points** take on symmetric arrays a multiple of the value at all the
points. -/
theorem mulTerm_pointValue (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size)
    (z : Fin l → EuclideanSpace ℝ (Fin n)) (β : Fin l → Fin E.size) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ s ∈ visibleArrays E (k + l) p,
      mulTerm (k + l) (symmetrise (pointValue y α)) (symmetrise (pointValue z β)) s.1 =
        c * s.1 (Fin.append y z) (Fin.append α β) := by
  refine ⟨(shuffles k l).card * (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β), mul_ne_zero
    (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (a := 1) ?_)) (by positivity), fun s hs => ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.strictMono_castAdd l, Fin.strictMono_natAdd k⟩
  · have hs' := isSmoothKernel_smoothArrays s
    have hz := pointValue_mem (E := E) (U := univ) (y := z) (α := β) (fun _ => trivial)
      (add_neg_cancel _)
    have hr : ∀ π, reindex π s.1 = s.1 := hs.1
    rw [mulTerm_add, onSmooth_apply _ hs', shuffleProduct, Finset.sum_congr rfl fun π _ => by
      rw [hr π, tensor_symmetrise _ hz hs' hr, tensor_pointValue y α z β hs',
        show E.projectKernel s.1 = s.1 from hs.2.1], Finset.sum_const, nsmul_eq_mul, mul_assoc]

end BVTheory
