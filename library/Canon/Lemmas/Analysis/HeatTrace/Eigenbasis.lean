/-
An eigenbasis of smooth vectors for a symmetric operator with compact resolvent and regularity.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Eigenbases from compactness of the resolvent and weak regularity

Let `V` be a dense subspace of a complex Hilbert space and `H` a symmetric nonnegative operator
on `V`.  If the vectors `v` with `‖v + H v‖ ≤ r` form a totally bounded set for every `r`, and a
vector that is weakly an eigenvector lies in `V`, then `V` contains an orthonormal system of
eigenvectors of `H` that satisfies Parseval's identity.  For an elliptic operator `D* D` on a
closed manifold these two hypotheses are Rellich's lemma with the elliptic estimate, and elliptic
regularity.
-/

open Filter Module Metric
open scoped Topology InnerProductSpace

noncomputable section

namespace HeatTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : Submodule ℂ E}
  {H : V →ₗ[ℂ] V}

/-- The map `v ↦ v + H v` into the ambient space. -/
def shifted (H : V →ₗ[ℂ] V) : V →ₗ[ℂ] E := V.subtype.comp (LinearMap.id + H)

/-- The value of `shifted`. -/
theorem shifted_apply (H : V →ₗ[ℂ] V) (v : V) : shifted H v = (v : E) + (H v : E) := rfl

/-- A nonnegative operator shifted by one expands norms. -/
theorem norm_le_norm_shifted (hpos : ∀ v : V, 0 ≤ (⟪(v : E), (H v : E)⟫_ℂ).re) (v : V) :
    ‖(v : E)‖ ≤ ‖shifted H v‖ := by
  have h1 : ‖(v : E)‖ ^ 2 ≤ ‖(v : E)‖ * ‖shifted H v‖ := by
    calc ‖(v : E)‖ ^ 2 ≤ (⟪(v : E), shifted H v⟫_ℂ).re := by
          rw [shifted_apply, inner_add_right, Complex.add_re, inner_self_eq_norm_sq_to_K]
          simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
          linarith [hpos v]
      _ ≤ ‖(v : E)‖ * ‖shifted H v‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  rcases eq_or_ne ‖(v : E)‖ 0 with h | h
  · rw [h]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rwa [sq] at h1) (by positivity)

/-- Weak regularity makes the range of the shifted operator dense. -/
theorem denseRange_shifted [CompleteSpace E] (hdense : Dense (V : Set E))
    (hsymm : ∀ v w : V, ⟪(H v : E), (w : E)⟫_ℂ = ⟪(v : E), (H w : E)⟫_ℂ)
    (hpos : ∀ v : V, 0 ≤ (⟪(v : E), (H v : E)⟫_ℂ).re)
    (hreg : ∀ (x : E) (a : ℝ), (∀ v : V, ⟪x, (H v : E) - (a : ℂ) • (v : E)⟫_ℂ = 0) → x ∈ V) :
    DenseRange (shifted H) := by
  have hbot : (LinearMap.range (shifted H))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hw : ∀ v : V, ⟪x, (H v : E) - ((-1 : ℝ) : ℂ) • (v : E)⟫_ℂ = 0 := fun v => by
      rw [show (H v : E) - ((-1 : ℝ) : ℂ) • (v : E) = shifted H v by
        rw [shifted_apply]; simp [add_comm]]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ v) hx
    have hxV : x ∈ V := hreg x (-1) hw
    have h0 : shifted H ⟨x, hxV⟩ = 0 := by
      refine hdense.eq_zero_of_inner_left ℂ fun u hu => ?_
      obtain ⟨v, rfl⟩ : ∃ v : V, (v : E) = u := ⟨⟨u, hu⟩, rfl⟩
      have := hw v
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at this
      rw [shifted_apply, inner_add_left, hsymm ⟨x, hxV⟩ v]
      rw [inner_add_right] at this
      simpa [add_comm] using this
    have := norm_le_norm_shifted hpos ⟨x, hxV⟩
    rw [h0, norm_zero] at this
    simpa using le_antisymm this (norm_nonneg _)
  have := Submodule.topologicalClosure_eq_top_iff.2 hbot
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact this

/-- **Eigenbasis.**  A symmetric nonnegative operator on a dense subspace with totally bounded
graph balls and weak regularity has in that subspace an orthonormal system of eigenvectors
satisfying Parseval's identity, with nonnegative eigenvalues and finite multiplicities. -/
theorem exists_eigenbasis [CompleteSpace E] (hdense : Dense (V : Set E))
    (hsymm : ∀ v w : V, ⟪(H v : E), (w : E)⟫_ℂ = ⟪(v : E), (H w : E)⟫_ℂ)
    (hpos : ∀ v : V, 0 ≤ (⟪(v : E), (H v : E)⟫_ℂ).re)
    (htb : ∀ r : ℝ, TotallyBounded ((fun v : V => (v : E)) '' {v | ‖(v : E) + (H v : E)‖ ≤ r}))
    (hreg : ∀ (x : E) (a : ℝ), (∀ v : V, ⟪x, (H v : E) - (a : ℂ) • (v : E)⟫_ℂ = 0) → x ∈ V) :
    ∃ (ι : Type) (φ : ι → V) (eig : ι → ℝ), Orthonormal ℂ φ ∧
      (∀ i, H (φ i) = (eig i : ℂ) • φ i) ∧ (∀ i, 0 ≤ eig i) ∧
      ∀ v : E, HasSum (fun i => ‖⟪(φ i : E), v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  have hd := denseRange_shifted hdense hsymm hpos hreg
  have hb : ∀ v, ‖V.subtype v‖ ≤ 1 * ‖shifted H v‖ := fun v => by
    simpa using norm_le_norm_shifted hpos v
  set G : E →L[ℂ] E := V.subtype.extendOfNorm (shifted H) with hG
  have hGs : ∀ v : V, G (shifted H v) = v := fun v =>
    LinearMap.extendOfNorm_eq hd ⟨1, hb⟩ v
  have hGsymm : G.toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe]
    refine hd.induction_on₂ (p := fun x y => ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun v w => ?_) x y
    rw [hGs, hGs, shifted_apply, shifted_apply, inner_add_right, inner_add_left, hsymm]
  have hGc : IsCompactOperator G := by
    rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
    refine ⟨ball 0 1, ball_mem_nhds 0 one_pos, ?_⟩
    refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
    refine (htb 1).closure.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxc : x ∈ closure (ball (0 : E) 1 ∩ Set.range (shifted H)) :=
      hd.open_subset_closure_inter isOpen_ball hx
    refine map_mem_closure G.continuous hxc ?_
    rintro _ ⟨hy, v, rfl⟩
    exact ⟨v, by simpa [shifted_apply] using (mem_ball_zero_iff.1 hy).le, (hGs v).symm⟩
  have hGinj : ∀ x, G x = 0 → x = 0 := by
    intro x hx
    refine hdense.eq_zero_of_inner_left ℂ fun u hu => ?_
    obtain ⟨v, rfl⟩ : ∃ v : V, (v : E) = u := ⟨⟨u, hu⟩, rfl⟩
    have h1 := hGsymm x (shifted H v)
    simp only [ContinuousLinearMap.coe_coe, hx, inner_zero_left, hGs] at h1
    exact h1.symm
  -- eigenvectors of the inverse lie in `V`
  have hmem : ∀ μ : ℂ, ∀ x ∈ End.eigenspace (G : End ℂ E) μ, x ≠ 0 →
      μ.im = 0 ∧ ∃ hx : x ∈ V, H ⟨x, hx⟩ = ((μ.re⁻¹ - 1 : ℝ) : ℂ) • (⟨x, hx⟩ : V) ∧
        0 ≤ μ.re⁻¹ - 1 := by
    intro μ x hx hne
    have hGx : G x = μ • x := End.mem_eigenspace_iff.1 hx
    have hμ : starRingEnd ℂ μ = μ :=
      hGsymm.conj_eigenvalue_eq_self (End.hasEigenvalue_of_hasEigenvector ⟨hx, hne⟩)
    have him : μ.im = 0 := Complex.conj_eq_iff_im.1 hμ
    have hμr : (μ.re : ℂ) = μ := Complex.conj_eq_iff_re.1 hμ
    have hμ0 : μ ≠ 0 := fun h => hne (hGinj x (by rw [hGx, h, zero_smul]))
    have hw : ∀ v : V, ⟪x, (H v : E) - ((μ.re⁻¹ - 1 : ℝ) : ℂ) • (v : E)⟫_ℂ = 0 := by
      intro v
      have h1 := hGsymm x (shifted H v)
      simp only [ContinuousLinearMap.coe_coe, hGx, hGs, inner_smul_left, hμ] at h1
      rw [shifted_apply, inner_add_right] at h1
      rw [inner_sub_right, inner_smul_right, Complex.ofReal_sub, Complex.ofReal_inv, hμr,
        Complex.ofReal_one]
      field_simp
      linear_combination h1
    have hxV : x ∈ V := hreg x _ hw
    have heq : H ⟨x, hxV⟩ = ((μ.re⁻¹ - 1 : ℝ) : ℂ) • (⟨x, hxV⟩ : V) := by
      refine Subtype.ext (sub_eq_zero.1 (hdense.eq_zero_of_inner_left ℂ fun u hu => ?_))
      obtain ⟨v, rfl⟩ : ∃ v : V, (v : E) = u := ⟨⟨u, hu⟩, rfl⟩
      have := hw v
      rw [inner_sub_right, inner_smul_right] at this
      rw [Submodule.coe_smul, inner_sub_left, inner_smul_left, hsymm ⟨x, hxV⟩ v,
        Complex.conj_ofReal]
      exact this
    refine ⟨him, hxV, heq, ?_⟩
    have hp := hpos ⟨x, hxV⟩
    rw [heq, Submodule.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at hp
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hp
    exact nonneg_of_mul_nonneg_left hp (by positivity)
  have hfin : ∀ μ : ℂ, FiniteDimensional ℂ (End.eigenspace (G : End ℂ E) μ) := by
    intro μ
    rcases eq_or_ne μ 0 with rfl | h
    · have : End.eigenspace (G : End ℂ E) 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
        hGinj x (by simpa [End.mem_eigenspace_iff] using hx)
      rw [this]
      infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hGc μ h
  set W := fun μ : ℂ => End.eigenspace (G : End ℂ E) μ
  set ι := Σ μ : ℂ, Fin (finrank ℂ (W μ))
  set ψ : ι → E := fun i =>
    ((stdOrthonormalBasis ℂ (W i.1)) i.2 : W i.1) with hψ
  have hon : Orthonormal ℂ ψ :=
    hGsymm.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      fun μ => (stdOrthonormalBasis ℂ (W μ)).orthonormal
  have hsp : (Submodule.span ℂ (Set.range ψ))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hGc hGsymm]
    refine Submodule.orthogonal_le (iSup_le fun μ => ?_)
    intro x hx
    have := (stdOrthonormalBasis ℂ (W μ)).sum_repr ⟨x, hx⟩
    rw [show x = ((⟨x, hx⟩ : W μ) : E) from rfl, ← this, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Submodule.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, k⟩, rfl⟩)
  have hV : ∀ i : ι, ∃ hx : ψ i ∈ V,
      H ⟨ψ i, hx⟩ = ((i.1.re⁻¹ - 1 : ℝ) : ℂ) • (⟨ψ i, hx⟩ : V) ∧ 0 ≤ i.1.re⁻¹ - 1 := fun i =>
    (hmem i.1 (ψ i) ((stdOrthonormalBasis ℂ (W i.1)) i.2).2 (hon.ne_zero i)).2
  refine ⟨ι, fun i => ⟨ψ i, (hV i).1⟩, fun i => i.1.re⁻¹ - 1, ?_, fun i => (hV i).2.1,
    fun i => (hV i).2.2, fun v => ?_⟩
  · rw [orthonormal_iff_ite] at hon ⊢
    exact hon
  · have h := (HilbertBasis.mkOfOrthogonalEqBot hon hsp).hasSum_inner_mul_inner v v
    simp only [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
    have h' := h.mapL Complex.reCLM
    simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, Complex.ofReal_re] at h'
    refine h'.congr_fun fun i => ?_
    rw [← inner_conj_symm v (ψ i), mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

end HeatTrace
