/-
Affine derivations on interactions.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Affine
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.FlowOperator

/-!
# Affine derivations on interactions

The coefficients of an interaction have proper supports.  On test kernels with at least one argument
an affine derivation of an interaction is well defined, and it is the value on every cut-off of the
interaction near a large compact set.

## Main results

* `BVTheory.IsProperFieldMap.exists_compact_applyAt`: proper maps in one place of test kernels.
* `BVTheory.IsOddAffineField.exists_box_affineDerivation`: the values on the cut-offs.
* `BVTheory.isValueOnInteraction_affineDerivation`: combinations of two affine derivations.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k l : ℕ} {a : ℤ}
  {g : M → Fin E.size → ℝ} {A A₀ A₁ : FieldOp E}

omit [IsManifold (𝓡 n) ∞ M] in
/-- **A proper map in one place of the test kernels over a compact set** gives test kernels over a
compact set. -/
theorem IsProperFieldMap.exists_compact_applyAt (hA : IsProperFieldMap A) (d : ℤ) {C : Set M}
    (hC : IsCompact C) : ∃ C' : Set M, IsCompact C' ∧ ∀ {k : ℕ} (i : Fin k) (s : Kernel E k),
      IsSmoothKernel s → tsupport s ⊆ univ.pi (fun _ => C) →
        tsupport (applyAt d A i s) ⊆ univ.pi fun _ => C' := by
  obtain ⟨C', hC', h⟩ := hA.exists_output C hC
  refine ⟨C ∪ C', hC.union hC', fun {k} i s hs hsC => closure_minimal (fun x hx j _ => ?_)
    (isCompact_univ_pi fun _ => hC.union hC').isClosed⟩
  have hsC' : ∀ x, (∃ α, s x α ≠ 0) → ∀ j, x j ∈ C := fun x ⟨α, hα⟩ j =>
    hsC (subset_tsupport _ fun h0 => hα (congrFun h0 α)) j trivial
  obtain ⟨α, hα⟩ : ∃ α, applyAt d A i s x α ≠ 0 := not_forall.1 fun h0 => hx (funext h0)
  rw [applyAt_eq] at hα
  have hα' := right_ne_zero_of_mul hα
  by_contra hj
  rw [mem_union, not_or] at hj
  rcases eq_or_ne j i with rfl | hji
  · refine hα' (congrFun (h _ (hs.contMDiff_slotField j x α) (closure_minimal (fun y hy => ?_)
      hC.isClosed) (x j) hj.2) (α j))
    obtain ⟨c, hc⟩ : ∃ c, slotField j x α s y c ≠ 0 := not_forall.1 fun h0 => hy (funext h0)
    simpa using hsC' _ ⟨_, hc⟩ j
  · refine hα' ?_
    rw [show slotField i x α s = 0 from funext fun y => funext fun c => by_contra fun hc =>
      hj.1 (by simpa [hji] using hsC' _ ⟨_, hc⟩ j), hA.map_zero]
    rfl

/-- **The values of an affine derivation on the cut-offs** of an interaction near a large compact
set, on the test kernels over a compact set. -/
theorem IsOddAffineField.exists_box_affineDerivation (h : IsOddAffineField a g A) {X : Jet E}
    (hX : ∀ l, IsDistribution (X l)) (hXp : ∀ l, HasProperSupport (X l)) (hl : 0 < l) {C : Set M}
    (hC : IsCompact C) : ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ →
      ∀ v : Kernel E l, IsTestKernel v → tsupport v ⊆ univ.pi (fun _ => C) →
        affineDerivation g A (fun k => mulFunctional (χ k) (X k)) l v =
          X (1 + l) (insertField g (parity v)) + opDerivation A (X l) v := by
  obtain ⟨C', hC', h'⟩ := h.isProperFieldMap.exists_compact_applyAt 1 hC
  have hK := hXp (1 + l) (Fin.natAdd 1 ⟨0, hl⟩) C hC
  refine ⟨_, (isCompact_iUnion_image hK).union hC', fun χ hχ v hv hvC => ?_⟩
  have hpC : tsupport (parity v) ⊆ univ.pi fun _ => C :=
    (closure_mono (show support (parity v) ⊆ support v from fun x hx h0 =>
      hx (funext fun α => by simp [parity, congrFun h0 α]))).trans hvC
  have hg := isSmoothKernel_insertField h.contMDiff hv.1.parity
  have hsub : tsupport (insertField g (parity v)) ∩ distSupport (X (1 + l)) ⊆
      distSupport (X (1 + l)) ∩ {x | x (Fin.natAdd 1 ⟨0, hl⟩) ∈ C} := fun y hy =>
    ⟨hy.2, hpC (tsupport_insertField_subset g _ hy.1).2 ⟨0, hl⟩ trivial⟩
  have hu := fun b => h.isProperFieldMap.isSmoothKernel_applyAt 1 b hv.1.parity
  have huC := fun b => h' b (parity v) hv.1.parity hpC
  rw [affineDerivation_apply _ _ _ hv.1, mulFunctional_apply hg]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
  · refine (hX _).apply_mul_fun_of_isAdmissible ⟨hg, hK.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_distSupport _)) hsub⟩ (hχ.contMDiff _) fun x hx => ?_
    exact hχ.eventually_eq_one _ x (pi_mono (fun _ _ => subset_union_left)
      (subset_pi_iUnion_image _ (hsub hx)))
  · rw [mulFunctional_apply (hu b)]
    refine (hX l).apply_mul_fun_of_isAdmissible (IsTestKernel.isAdmissible ⟨hu b,
      (isCompact_univ_pi fun _ => hC').of_isClosed_subset (isClosed_tsupport _) (huC b)⟩ _)
      (hχ.contMDiff l) fun x hx => ?_
    exact hχ.eventually_eq_one l x (pi_mono (fun _ _ => subset_union_right) (huC b hx.1))

/-- **Combinations of two affine derivations with one constant field on an interaction**, from
their values on test kernels. -/
theorem isValueOnInteraction_affineDerivation (h₀ : IsOddAffineField a g A₀)
    (h₁ : IsOddAffineField a g A₁) {B q : Series E} (hB : IsInteraction B) {r s : ℝ}
    (hrs : r + s = 1)
    (h : ∀ j l, 0 < l → ∀ v : Kernel E l, IsTestKernel v →
      B j (1 + l) (insertField g (parity v)) + r * opDerivation A₀ (B j l) v +
        s * opDerivation A₁ (B j l) v = q j l v) :
    IsValueOnInteraction (r • affineDerivation g A₀ + s • affineDerivation g A₁) B q := by
  intro j l hl C hC
  obtain ⟨C₀, hC₀, e₀⟩ := h₀.exists_box_affineDerivation (hB.isDistribution j)
    (hB.hasProperSupport j) hl hC
  obtain ⟨C₁, hC₁, e₁⟩ := h₁.exists_box_affineDerivation (hB.isDistribution j)
    (hB.hasProperSupport j) hl hC
  refine ⟨_, hC₀.union hC₁, fun χ hχ v hv hvC => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    e₀ χ (hχ.mono subset_union_left) v hv hvC, e₁ χ (hχ.mono subset_union_right) v hv hvC,
    ← h j l hl v hv]
  linear_combination B j (1 + l) (insertField g (parity v)) * hrs

end BVTheory
