/-
Dual complexes of relatively graded filtered complexes over the field with two elements.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Mathlib.Algebra.Order.Group.Defs

/-!
# Dual complexes

For finitely many generators the dual complex is spanned by the same generators, with the
transposed differential, the relative degrees exchanged and the levels negated.  A filtered
homotopy equivalence transposes to one of the dual complexes.  Interchanging the two families of
a Heegaard diagram dualises the hat complex in this way.

## Main results

* `FloerAnalysis.Duality.transpose`: the transposed linear map, with `transpose_single_apply`,
  `transpose_comp`, `mem_support_transpose`.
* `FloerAnalysis.Duality.areFilteredHomotopyEquivalent_dual`: the dual equivalence.
-/

noncomputable section

namespace FloerAnalysis.Duality

variable {G H K : Type*} [Finite G] [Finite H] [Finite K]

/-- The transpose of a linear map between the free modules on two finite sets of generators. -/
def transpose (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) :
    (H →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun y =>
    Finsupp.equivFunOnFinite.symm fun x => f (Finsupp.single x 1) y

omit [Finite H] in
/-- The entries of the transpose are those of the map, exchanged. -/
theorem transpose_single_apply (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) (x : G) (y : H) :
    transpose f (Finsupp.single y 1) x = f (Finsupp.single x 1) y := by
  rw [transpose, Finsupp.linearCombination_single, one_smul,
    Finsupp.equivFunOnFinite_symm_apply_apply]

/-- The transpose of the transpose is the map. -/
theorem transpose_transpose (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) :
    transpose (transpose f) = f :=
  Counts.ext_entries fun x y => by rw [transpose_single_apply, transpose_single_apply]

omit [Finite H] in
/-- The non-zero entries of the transpose. -/
theorem mem_support_transpose {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)} {x : G} {y : H} :
    x ∈ (transpose f (Finsupp.single y 1)).support ↔ y ∈ (f (Finsupp.single x 1)).support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, transpose_single_apply]

omit [Finite K] in
/-- The transpose of a composite. -/
theorem transpose_comp (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2))
    (g : (H →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2)) :
    transpose (g ∘ₗ f) = transpose f ∘ₗ transpose g := by
  have := Fintype.ofFinite H
  refine Counts.ext_entries fun z x => ?_
  rw [transpose_single_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support g, Counts.apply_eq_sum_support (transpose f),
    Finset.sum_subset (Finset.subset_univ _)
      (fun y _ hy => by rw [Finsupp.notMem_support_iff.1 hy, zero_mul]),
    Finset.sum_subset (s₁ := (transpose g (Finsupp.single z 1)).support) (Finset.subset_univ _)
      (fun y _ hy => by rw [Finsupp.notMem_support_iff.1 hy, zero_mul])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [transpose_single_apply, transpose_single_apply, mul_comm]

omit [Finite H] in
/-- The transpose of a sum. -/
theorem transpose_add (f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) :
    transpose (f + g) = transpose f + transpose g :=
  Counts.ext_entries fun y x => by
    simp only [LinearMap.add_apply, Finsupp.add_apply, transpose_single_apply]

omit [Finite H] in
/-- The transpose of a difference. -/
theorem transpose_sub (f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) :
    transpose (f - g) = transpose f - transpose g :=
  Counts.ext_entries fun y x => by
    simp only [LinearMap.sub_apply, Finsupp.sub_apply, transpose_single_apply]

/-- The transpose of the identity. -/
theorem transpose_id : transpose (LinearMap.id : (G →₀ ZMod 2) →ₗ[ZMod 2] _) = LinearMap.id := by
  classical
  refine Counts.ext_entries fun x y => ?_
  simp only [transpose_single_apply, LinearMap.id_apply, Finsupp.single_apply, eq_comm]

variable {G' Γ : Type*} [Finite G'] [AddCommGroup Γ] [PartialOrder Γ] [IsOrderedAddMonoid Γ]
  {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  {deg : G → G → ℤ → Prop} {deg' : G' → G' → ℤ → Prop} {A : G → Γ} {A' : G' → Γ}

/-- The dual of a relatively graded filtered complex. -/
theorem isRelativelyGradedComplex_dual (h : IsRelativelyGradedComplex d deg A) :
    IsRelativelyGradedComplex (transpose d) (fun x y m => deg y x m) fun x => -A x where
  d_comp_d := by
    rw [← transpose_comp, h.d_comp_d]
    exact Counts.ext_entries fun x y => by simp [transpose_single_apply]
  exists_grading := exists_grading_of_laws h.deg_self (fun x y m hm => h.deg_symm _ _ _ hm)
    fun x y z m n hm hn => by
      rw [add_comm]
      exact h.deg_add _ _ _ _ _ hn hm
  deg_of_mem_support x y hy := h.deg_of_mem_support y x (mem_support_transpose.1 hy)
  level_le_of_mem_support x y hy :=
    neg_le_neg (h.level_le_of_mem_support y x (mem_support_transpose.1 hy))
  exists_level_le := by
    have := Fintype.ofFinite G
    obtain ⟨s, hs⟩ := h.exists_level_le
    refine ⟨∑ y, (s - A y) - s, fun x => neg_le_sub_iff_le_add.2 (sub_le_iff_le_add.1 ?_)⟩
    exact Finset.single_le_sum (f := fun y => s - A y) (fun y _ => sub_nonneg.2 (hs y))
      (Finset.mem_univ x)

/-- A filtered homotopy equivalence transposes to one of the dual complexes. -/
theorem areFilteredHomotopyEquivalent_dual
    (e : AreFilteredHomotopyEquivalent d deg A d' deg' A') :
    AreFilteredHomotopyEquivalent (transpose d) (fun x y m => deg y x m) (fun x => -A x)
      (transpose d') (fun x y m => deg' y x m) fun x => -A' x := by
  obtain ⟨hC, hC', f, g, h, h', R, hf, hg, hR, hh, hh', hfd, hgd, hgf, hfg⟩ := e
  refine ⟨isRelativelyGradedComplex_dual hC, isRelativelyGradedComplex_dual hC', transpose g,
    transpose f, transpose h, transpose h', R,
    fun x x' hx => ?_, fun x' x hx => ?_, fun x x' y y' m hx hy => hR y y' x x' m hy hx,
    fun x y hy => ?_, fun x y hy => ?_, ?_, ?_, ?_, ?_⟩
  · have := hg x' x (mem_support_transpose.1 hx)
    exact ⟨this.1, neg_le_neg this.2⟩
  · have := hf x x' (mem_support_transpose.1 hx)
    exact ⟨this.1, neg_le_neg this.2⟩
  · have := hh y x (mem_support_transpose.1 hy)
    exact ⟨this.1, neg_le_neg this.2⟩
  · have := hh' y x (mem_support_transpose.1 hy)
    exact ⟨this.1, neg_le_neg this.2⟩
  · rw [← transpose_comp, ← transpose_comp, hgd]
  · rw [← transpose_comp, ← transpose_comp, hfd]
  · rw [← transpose_comp, ← transpose_comp, ← transpose_add, add_comm, hgf, transpose_sub,
      transpose_comp, transpose_id]
  · rw [← transpose_comp, ← transpose_comp, ← transpose_add, add_comm, hfg, transpose_sub,
      transpose_comp, transpose_id]

end FloerAnalysis.Duality
