/-
The weights of a module over a vertex operator algebra and of the modes of intertwining operators.
-/
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Weights

/-!
# The weights of a module over a vertex operator algebra

A module has finite length, so its weights lie in finitely many translates of the natural numbers.

## Main results

* `ComplementaryLemmas.VertexAssociativity.mode_mem_eigenspace`: the weight of a product of two vectors.
* `ComplementaryLemmas.VertexAssociativity.exists_finset_weight`: the weights of a module.
* `ComplementaryLemmas.VertexAssociativity.eq_zero_of_forall_weight`: functionals that see one weight
  separate the vectors.
-/

open Set VertexOperator VertexOperatorAlgebra

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V}

/-- The weight of a product of two vectors. -/
theorem mode_mem_eigenspace {M₁ M₂ W : A.ModuleCat} (I : IntertwiningOperator M₁ M₂ W)
    {x : M₁.carrier} {y : M₂.carrier} {α β : ℂ} (h : ℂ)
    (hx : x ∈ ((M₁.Y A.conformalVector).stressCoeff 0).eigenspace α)
    (hy : y ∈ ((M₂.Y A.conformalVector).stressCoeff 0).eigenspace β) :
    I.mode h x y ∈ ((W.Y A.conformalVector).stressCoeff 0).eigenspace (α + β - h - 1) := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  have h1 := I.jacobi A.conformalVector x y 1 0 h
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose ((0 : ℤ) : ℂ) j) • _) 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul],
    finsum_eq_finsetSum_of_support_subset (s := Finset.range 2) _ fun j hj => ?_,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  · have h2 := LinearMap.congr_fun (I.mode_translation (h + 1) x) y
    simp only [stressCoeff, neg_add_cancel, zero_add] at hx hy h2 ⊢
    simp only [pow_zero, Ring.choose_zero_right, Ring.choose_one_right, mul_one, one_smul,
      zpow_zero, Nat.cast_zero, Nat.cast_one, add_zero, zero_add, sub_zero, Int.cast_zero,
      Int.cast_one, hx, hy, add_comm 1 h, add_sub_cancel_right, h2, map_smul,
      LinearMap.smul_apply] at h1
    rw [eq_sub_iff_add_eq] at h1
    rw [← h1]
    module
  · rw [Finset.coe_range, mem_Iio]
    by_contra h1
    refine hj ?_
    dsimp only
    rw [← Nat.cast_one, Int.cast_natCast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_smul]

variable (M : A.ModuleCat)

/-- Functionals that see one weight separate the vectors of a module. -/
theorem eq_zero_of_forall_weight {v : M.carrier} (h : ∀ (η : ℂ) (w : M.carrier →ₗ[ℂ] ℂ),
    (∀ μ ≠ η, ∀ x ∈ ((M.Y A.conformalVector).stressCoeff 0).eigenspace μ, w x = 0) → w v = 0) :
    v = 0 := by
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (M.iSup_eigenspace ▸ Submodule.mem_top : v ∈ _)
  suffices g = 0 by rw [this, Finsupp.sum_zero_index]
  ext1 η
  by_contra h0
  have h1 : g η ∉ ⨆ μ ≠ η, ((M.Y A.conformalVector).stressCoeff 0).eigenspace μ := fun h2 =>
    h0 ((Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep _ η)) _ (hg η) h2)
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_le_ker_of_notMem h1
  have h2 : ∀ μ ≠ η, ∀ x ∈ ((M.Y A.conformalVector).stressCoeff 0).eigenspace μ, w x = 0 :=
    fun μ hμ x hx => hw' (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hx))
  refine hw ?_
  have h3 := h η w h2
  rwa [map_finsuppSum, Finsupp.sum_eq_single η (fun μ _ hμ => h2 μ hμ _ (hg μ))
    (fun _ => map_zero w)] at h3

/-- The class of a weight modulo the integers. -/
def weightClass (h : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) :=
  h

/-- Weights of the same class differ by an integer. -/
theorem weightClass_eq_iff {h h' : ℂ} : weightClass h = weightClass h' ↔ ∃ n : ℤ, h' = h + n := by
  rw [weightClass, weightClass, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_one, eq_comm, neg_add_eq_iff_eq_add]

/-- The sum of the weight spaces of some classes is stable. -/
theorem isStable_iSup (D : Set (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) :
    IsStable M.Y (⨆ h : weightClass ⁻¹' D,
      ((M.Y A.conformalVector).stressCoeff 0).eigenspace h) := by
  intro a n x hx
  have ha : a ∈ ⨆ n : ℤ, ((A.Y A.conformalVector).stressCoeff 0).eigenspace (n : ℂ) :=
    A.iSup_eigenspace ▸ Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | zero => simp
  | add a a' _ _ h h' => simpa using Submodule.add_mem _ h h'
  | mem α a ha =>
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add a a' _ _ h h' => simpa using Submodule.add_mem _ h h'
  | mem ξ x hx =>
    refine Submodule.mem_iSup_of_mem ⟨α + ξ - n - 1, ?_⟩ (ncoeff_mem_eigenspace M n ha hx)
    rw [mem_preimage, ← weightClass_eq_iff.2 ⟨α - n - 1, ?_⟩]
    · exact ξ.2
    · push_cast
      ring

/-- The weights of a module have finitely many classes. -/
theorem finite_weightClass : {d | ∃ h, weightClass h = d ∧
    ((M.Y A.conformalVector).stressCoeff 0).eigenspace h ≠ ⊥}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  obtain ⟨ℓ, hℓ⟩ := M.hasFiniteLength
  refine hℓ (fun i => ⨆ h : weightClass ⁻¹' {d | ∃ j < i.1, d = e j},
    ((M.Y A.conformalVector).stressCoeff 0).eigenspace h) (fun i => isStable_iSup M _) ?_
  intro i j hij
  refine lt_of_le_not_ge (iSup_le fun h => ?_) fun hle => ?_
  · obtain ⟨k, hk, hh⟩ := h.2
    exact le_iSup (fun h : weightClass ⁻¹' {d | ∃ j' < j.1, d = e j'} =>
      ((M.Y A.conformalVector).stressCoeff 0).eigenspace h) ⟨h, k, hk.trans hij, hh⟩
  · obtain ⟨h, hh, h0⟩ := (e i).2
    refine h0 (((Module.End.eigenspaces_iSupIndep _ h).mono_right ?_).eq_bot_of_le
      ((le_iSup (fun h : weightClass ⁻¹' {d | ∃ j' < j.1, d = e j'} =>
        ((M.Y A.conformalVector).stressCoeff 0).eigenspace h) ⟨h, i, hij, hh⟩).trans hle))
    refine iSup_le fun h' => le_iSup₂_of_le h'.1 (fun heq => ?_) le_rfl
    obtain ⟨k, hk, hh'⟩ := h'.2
    rw [heq, hh] at hh'
    exact hk.ne' (e.injective (Subtype.ext hh'))

/-- **The weights of a module** lie in finitely many translates of the natural numbers. -/
theorem exists_finset_weight : ∃ T : Finset ℂ, ∀ h,
    ((M.Y A.conformalVector).stressCoeff 0).eigenspace h ≠ ⊥ → ∃ a ∈ T, ∃ n : ℕ, h = a + n := by
  classical
  obtain ⟨N, hN⟩ := M.exists_le_re
  refine ⟨(finite_weightClass M).toFinset.image fun d => d.out - (⌈d.out.re - N⌉₊ : ℂ),
    fun h hh => ⟨_, Finset.mem_image_of_mem _ ((finite_weightClass M).mem_toFinset.2
      ⟨h, rfl, hh⟩), ?_⟩⟩
  obtain ⟨n, hn⟩ := weightClass_eq_iff.1 (Quotient.out_eq (weightClass h))
  have h1 : N ≤ (weightClass h).out.re + n := by
    simpa using (hN h hh).trans_eq (congrArg Complex.re hn)
  have h2 : 0 ≤ n + ⌈(weightClass h).out.re - N⌉₊ := by
    have := Nat.le_ceil ((weightClass h).out.re - N)
    have h3 : (0 : ℝ) ≤ n + ⌈(weightClass h).out.re - N⌉₊ := by linarith
    exact_mod_cast h3
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2
  refine ⟨m, ?_⟩
  have h4 : (n : ℂ) + ⌈(weightClass h).out.re - N⌉₊ = m := by exact_mod_cast hm
  rw [← h4]
  linear_combination hn

end ComplementaryLemmas.VertexAssociativity
