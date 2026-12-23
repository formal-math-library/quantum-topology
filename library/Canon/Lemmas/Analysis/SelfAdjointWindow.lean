/-
Stability of the number of eigenvalues of a bounded self-adjoint operator in a window.
-/
import Canon.Lemmas.Analysis.SelfAdjointGap
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Eigenvalues of a self-adjoint operator in a window

Let `T` be a bounded self-adjoint operator on a Hilbert space over `𝕜 = ℝ` or `ℂ` and let
`x < y` be real numbers outside the spectrum of `T` such that the spectrum of `T` meets `[x, y]`
in a finite set and the eigenspaces of `T` for the numbers of `[x, y]` are finite-dimensional.
Write `W` for the span of these eigenspaces.  With `c = (x + y) / 2` and `r = (y - x) / 2`, the
operator `T - c` is bounded above on `W` by a constant less than `r` and bounded below on the
orthogonal complement of `W` by a constant greater than `r`.  Hence a self-adjoint operator `T'`
of the same kind which is close to `T` in norm has a span of eigenspaces of the same dimension:
the number of eigenvalues in `[x, y]`, counted with multiplicity, is stable.

## Main results

* `ContinuousLinearMap.exists_lt_forall_norm_apply_sub_smul_le`: the bound on `W`.
* `ContinuousLinearMap.exists_lt_forall_le_norm_apply_sub_smul`: the bound on the orthogonal
  complement of `W`.
* `ContinuousLinearMap.exists_pos_forall_finrank_iSup_eigenspace_eq`: stability of the
  dimension of `W`.
* `ContinuousLinearMap.notMem_spectrum_of_finite_of_eigenspace_eq_bot`: a number of `(x, y)`
  which is not an eigenvalue of `T` is not in the spectrum of `T`.
-/

open Set Module

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

/-- A finite set of real numbers keeps a positive distance from a point outside it. -/
theorem exists_pos_forall_le_abs_sub_of_finite {S : Set ℝ} (hS : S.Finite) {p : ℝ} (hp : p ∉ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ S, δ ≤ |μ - p| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl p hp
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  by_contra hlt
  exact hball (by rwa [Metric.mem_ball, Real.dist_eq, ← not_le]) hμ

omit [CompleteSpace 𝓗] in
/-- A real eigenvalue of a bounded operator lies in its spectrum. -/
theorem mem_spectrum_of_eigenspace_ne_bot {T : 𝓗 →L[𝕜] 𝓗} {μ : ℝ}
    (h : End.eigenspace (T : End 𝕜 𝓗) (μ : 𝕜) ≠ ⊥) : (μ : 𝕜) ∈ spectrum 𝕜 T := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_le_norm_of_isUnit hunit
  have h1 := hbound v
  have h2 : (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (μ : 𝕜) - T) v = 0 := by
    have : T v = (μ : 𝕜) • v := End.mem_eigenspace_iff.mp hv
    rw [Algebra.algebraMap_eq_smul_one]
    show (μ : 𝕜) • v - T v = 0
    rw [this, sub_self]
  rw [h2, norm_zero] at h1
  have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  nlinarith

omit [CompleteSpace 𝓗] in
/-- The spectrum of `T - μ` is the spectrum of `T` moved by `μ`. -/
theorem mem_spectrum_sub_algebraMap_iff {T : 𝓗 →L[𝕜] 𝓗} {μ ν : ℝ} :
    (ν : 𝕜) ∈ spectrum 𝕜 (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (μ : 𝕜)) ↔
      ((ν + μ : ℝ) : 𝕜) ∈ spectrum 𝕜 T := by
  have : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (ν : 𝕜) - (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (μ : 𝕜)) =
      algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((ν + μ : ℝ) : 𝕜) - T := by
    rw [RCLike.ofReal_add, map_add]
    abel
  rw [spectrum.mem_iff, spectrum.mem_iff, this]

section Window

variable {T : 𝓗 →L[𝕜] 𝓗} {x y : ℝ}

omit [CompleteSpace 𝓗] in
/-- The span of the eigenspaces of `T` for the numbers of a set of reals is mapped into itself
by `T`. -/
theorem apply_mem_iSup_eigenspace {s : Set ℝ} {w : 𝓗}
    (hw : w ∈ ⨆ μ ∈ s, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) :
    T w ∈ ⨆ μ ∈ s, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜) := by
  have hle : (⨆ μ ∈ s, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) ≤
      (⨆ μ ∈ s, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)).comap (T : 𝓗 →ₗ[𝕜] 𝓗) := by
    refine iSup₂_le fun μ hμ v hv => ?_
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    have h1 : T v = (μ : 𝕜) • v := End.mem_eigenspace_iff.mp hv
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hv))
  exact hle hw

/-- The orthogonal complement of the span of eigenspaces of a self-adjoint operator `T` for the
numbers of a set of reals is mapped into itself by `T`. -/
theorem apply_mem_orthogonal_iSup_eigenspace (hT : IsSelfAdjoint T) {s : Set ℝ} {u : 𝓗}
    (hu : u ∈ (⨆ μ ∈ s, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))ᗮ) :
    T u ∈ (⨆ μ ∈ s, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))ᗮ := by
  rw [Submodule.mem_orthogonal] at hu ⊢
  intro w hw
  rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
  exact hu _ (apply_mem_iSup_eigenspace hw)

omit [CompleteSpace 𝓗] in
/-- If the spectrum of `T` meets `[x, y]` in a finite set, the span of the eigenspaces of `T`
for the numbers of `[x, y]` is the span of those for the numbers of that finite set. -/
theorem iSup_eigenspace_le_of_finite
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite) :
    (⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) ≤
      ⨆ μ ∈ hfin.toFinset, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜) := by
  refine iSup₂_le fun μ hμ => ?_
  by_cases hb : End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜) = ⊥
  · rw [hb]
    exact bot_le
  · exact le_iSup₂_of_le μ (hfin.mem_toFinset.mpr ⟨hμ, mem_spectrum_of_eigenspace_ne_bot hb⟩)
      le_rfl

omit [CompleteSpace 𝓗] in
/-- If the spectrum of `T` meets `[x, y]` in a finite set and the eigenspaces of `T` for the
numbers of `[x, y]` are finite-dimensional, so is their span. -/
theorem finiteDimensional_iSup_eigenspace
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite)
    (hdim : ∀ μ ∈ Icc x y, FiniteDimensional 𝕜 (End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))) :
    FiniteDimensional 𝕜 ↥(⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) := by
  have h1 : FiniteDimensional 𝕜
      ↥(⨆ μ ∈ hfin.toFinset, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) := by
    rw [iSup_subtype']
    have : ∀ μ : {μ // μ ∈ hfin.toFinset},
        FiniteDimensional 𝕜 (End.eigenspace (T : End 𝕜 𝓗) (((μ : ℝ) : ℝ) : 𝕜)) :=
      fun μ => hdim μ (hfin.mem_toFinset.mp μ.2).1
    exact Submodule.finiteDimensional_iSup _
  exact Submodule.finiteDimensional_of_le (iSup_eigenspace_le_of_finite hfin)

/-- **The bound on the span of the eigenspaces.**  Let `x < y` be outside the spectrum of the
self-adjoint operator `T`, which meets `[x, y]` in a finite set.  Then `T - (x + y) / 2` is
bounded on the span of the eigenspaces of `T` for the numbers of `[x, y]` by a constant less than
`(y - x) / 2`. -/
theorem exists_lt_forall_norm_apply_sub_smul_le (hT : IsSelfAdjoint T)
    (hx : (x : 𝕜) ∉ spectrum 𝕜 T) (hy : (y : 𝕜) ∉ spectrum 𝕜 T)
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite) :
    ∃ ρ : ℝ, ρ < (y - x) / 2 ∧
      ∀ w ∈ ⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜),
        ‖T w - (((x + y) / 2 : ℝ) : 𝕜) • w‖ ≤ ρ * ‖w‖ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_pos_forall_le_abs_sub_of_finite hfin (p := x) (fun h => hx h.2)
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_pos_forall_le_abs_sub_of_finite hfin (p := y) (fun h => hy h.2)
  set ρ := (y - x) / 2 - min δ₁ δ₂ with hρ
  have hμρ : ∀ μ ∈ hfin.toFinset, |μ - (x + y) / 2| ≤ ρ := by
    intro μ hμ
    rw [hfin.mem_toFinset] at hμ
    have e1 := h1 μ hμ
    have e2 := h2 μ hμ
    rw [abs_of_nonneg (by linarith [hμ.1.1])] at e1
    rw [abs_of_nonpos (by linarith [hμ.1.2])] at e2
    rw [abs_le]
    constructor <;> linarith [min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
  refine ⟨ρ, by linarith [lt_min hδ₁ hδ₂], fun w hw => ?_⟩
  obtain ⟨l, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp
    (iSup_eigenspace_le_of_finite hfin hw)
  have hsym : (T : 𝓗 →ₗ[𝕜] 𝓗).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hfam := (LinearMap.IsSymmetric.orthogonalFamily_eigenspaces hsym).comp
    (RCLike.ofReal_injective (K := 𝕜))
  -- the image of the sum
  have himage : T (∑ μ ∈ hfin.toFinset, (l μ : 𝓗)) -
      (((x + y) / 2 : ℝ) : 𝕜) • ∑ μ ∈ hfin.toFinset, (l μ : 𝓗) =
      ∑ μ ∈ hfin.toFinset,
        (((((μ - (x + y) / 2 : ℝ) : 𝕜) • l μ : End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))) : 𝓗) := by
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : T (l μ : 𝓗) = (μ : 𝕜) • (l μ : 𝓗) := End.mem_eigenspace_iff.mp (l μ).2
    rw [this, Submodule.coe_smul, RCLike.ofReal_sub, sub_smul]
  have hn1 := hfam.norm_sum l hfin.toFinset
  have hn2 := hfam.norm_sum (fun μ => ((μ - (x + y) / 2 : ℝ) : 𝕜) • l μ) hfin.toFinset
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] at hn1 hn2
  rw [himage]
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | ⟨μ₀, hμ₀⟩
  · rw [hemp]
    simp
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hμρ μ₀ hμ₀)
  refine le_of_sq_le_sq ?_ (mul_nonneg hρ0 (norm_nonneg _))
  rw [hn2, mul_pow, hn1, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [Submodule.coe_norm, Submodule.coe_smul, norm_smul, RCLike.norm_ofReal, mul_pow,
    ← Submodule.coe_norm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hμρ μ hμ) 2) (sq_nonneg _)

omit [CompleteSpace 𝓗] in
/-- If the spectrum of `T` meets `[x, y]` in a finite set, a number of `(x, y)` is isolated from
the other points of the spectrum. -/
theorem exists_pos_forall_notMem_spectrum_of_finite
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite) {lam : ℝ}
    (hlam : lam ∈ Ioo x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : ℝ, ν ≠ lam → |ν - lam| < δ → (ν : 𝕜) ∉ spectrum 𝕜 T := by
  have hfin' : (({μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T} ∪ {x, y}) \ {lam}).Finite :=
    (hfin.union (by simp)).sdiff
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_forall_le_abs_sub_of_finite hfin' (p := lam)
    (fun h => h.2 rfl)
  refine ⟨δ, hδ, fun ν hν hνδ hmem => ?_⟩
  have hx := hdist x ⟨Or.inr (by simp), hlam.1.ne⟩
  have hy := hdist y ⟨Or.inr (by simp), hlam.2.ne'⟩
  rw [abs_of_neg (by linarith [hlam.1])] at hx
  rw [abs_of_pos (by linarith [hlam.2])] at hy
  rw [abs_lt] at hνδ
  have hνmem : ν ∈ Icc x y := ⟨by linarith, by linarith⟩
  have := hdist ν ⟨Or.inl ⟨hνmem, hmem⟩, hν⟩
  rw [← not_lt] at this
  exact this (abs_lt.mpr hνδ)

/-- If the spectrum of the self-adjoint operator `T` meets `[x, y]` in a finite set, a number of
`(x, y)` which is not an eigenvalue of `T` is not in the spectrum of `T`. -/
theorem notMem_spectrum_of_finite_of_eigenspace_eq_bot (hT : IsSelfAdjoint T)
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite) {lam : ℝ}
    (hlam : lam ∈ Ioo x y) (hbot : End.eigenspace (T : End 𝕜 𝓗) (lam : 𝕜) = ⊥) :
    (lam : 𝕜) ∉ spectrum 𝕜 T := by
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_forall_notMem_spectrum_of_finite hfin hlam
  exact notMem_spectrum_of_eigenspace_eq_bot hT hδ hgap hbot

/-- Let `x` and `y` be outside the spectrum of the self-adjoint operator `T`, which meets
`[x, y]` in a finite set.  For every `lam` in `[x, y]` the operator `T - lam` is bounded below on
the orthogonal complement of the span of the eigenspaces of `T` for the numbers of `[x, y]`. -/
theorem exists_pos_forall_le_norm_apply_sub_smul (hT : IsSelfAdjoint T)
    (hx : (x : 𝕜) ∉ spectrum 𝕜 T) (hy : (y : 𝕜) ∉ spectrum 𝕜 T)
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite) {lam : ℝ}
    (hlam : lam ∈ Icc x y) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ u ∈ (⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))ᗮ,
        κ * ‖u‖ ≤ ‖T u - (lam : 𝕜) • u‖ := by
  have happ : ∀ u : 𝓗, (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) u = T u - (lam : 𝕜) • u := by
    intro u
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  by_cases hmem : (lam : 𝕜) ∈ spectrum 𝕜 T
  · have hlam' : lam ∈ Ioo x y :=
      ⟨lt_of_le_of_ne hlam.1 (fun h => hx (h ▸ hmem)),
        lt_of_le_of_ne hlam.2 (fun h => hy (h ▸ hmem))⟩
    obtain ⟨δ, hδ, hgap⟩ := exists_pos_forall_notMem_spectrum_of_finite hfin hlam'
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have hA : IsSelfAdjoint (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) :=
      hT.sub (IsSelfAdjoint.algebraMap _ (RCLike.conj_ofReal lam))
    have hgap' : ∀ ν : ℝ, ν ≠ 0 → |ν| < δ →
        (ν : 𝕜) ∉ spectrum 𝕜 (T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) := by
      intro ν hν0 hνδ
      rw [mem_spectrum_sub_algebraMap_iff]
      exact hgap (ν + lam) (fun h0 => hν0 (by linarith)) (by rwa [add_sub_cancel_right])
    have hker : LinearMap.ker
        ((T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜) : 𝓗 →L[𝕜] 𝓗) : 𝓗 →ₗ[𝕜] 𝓗) =
        End.eigenspace (T : End 𝕜 𝓗) (lam : 𝕜) := by
      rw [End.eigenspace_def]
      congr 1
    have hu' : u ∈ (LinearMap.ker
        ((T - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜) : 𝓗 →L[𝕜] 𝓗) : 𝓗 →ₗ[𝕜] 𝓗))ᗮ := by
      rw [hker]
      exact Submodule.orthogonal_le (le_iSup₂_of_le lam hlam le_rfl) hu
    have := le_norm_apply_of_mem_orthogonal_ker hA hδ hgap' hu'
    rwa [happ] at this
  · rw [spectrum.mem_iff, not_not] at hmem
    obtain ⟨c, hc, hbound⟩ := exists_pos_forall_le_norm_of_isUnit hmem.neg
    refine ⟨c, hc, fun u _ => ?_⟩
    have := hbound u
    rwa [neg_sub, happ] at this

/-- **The bound on the orthogonal complement.**  Let `x < y` be outside the spectrum of the
self-adjoint operator `T`, which meets `[x, y]` in a finite set of eigenvalues of finite
multiplicity.  Then `T - (x + y) / 2` is bounded below, on the orthogonal complement of the span
of the eigenspaces of `T` for the numbers of `[x, y]`, by a constant greater than
`(y - x) / 2`. -/
theorem exists_lt_forall_le_norm_apply_sub_smul (hT : IsSelfAdjoint T) (hxy : x < y)
    (hx : (x : 𝕜) ∉ spectrum 𝕜 T) (hy : (y : 𝕜) ∉ spectrum 𝕜 T)
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite)
    (hdim : ∀ μ ∈ Icc x y, FiniteDimensional 𝕜 (End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))) :
    ∃ ρ : ℝ, (y - x) / 2 < ρ ∧
      ∀ u ∈ (⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))ᗮ,
        ρ * ‖u‖ ≤ ‖T u - (((x + y) / 2 : ℝ) : 𝕜) • u‖ := by
  set W : Submodule 𝕜 𝓗 := ⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜) with hW
  have : FiniteDimensional 𝕜 W := finiteDimensional_iSup_eigenspace hfin hdim
  have : CompleteSpace W := FiniteDimensional.complete 𝕜 W
  set P : 𝓗 →L[𝕜] 𝓗 := W.starProjection with hP
  have hPsa : IsSelfAdjoint P := isSelfAdjoint_starProjection W
  -- `P` commutes with `T`
  have hPT : ∀ v : 𝓗, P (T v) = T (P v) := by
    intro v
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (apply_mem_iSup_eigenspace (W.starProjection_apply_mem v)) ?_
    rw [← map_sub]
    exact apply_mem_orthogonal_iSup_eigenspace hT (W.sub_starProjection_mem_orthogonal v)
  have hcomm : Commute T P := by
    ext v
    exact (hPT v).symm
  -- the operator which is `T` on the orthogonal complement of `W` and `y + 1` on `W`
  set T' : 𝓗 →L[𝕜] 𝓗 := T - T * P + algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) ((y + 1 : ℝ) : 𝕜) * P with hT'
  have hT'sa : IsSelfAdjoint T' :=
    (hT.sub ((hT.commute_iff hPsa).mp hcomm)).add
      (((IsSelfAdjoint.algebraMap _ (RCLike.conj_ofReal (y + 1))).commute_iff hPsa).mp
        (Algebra.commutes _ _))
  have hT'app : ∀ v : 𝓗, T' v = T (v - P v) + ((y + 1 : ℝ) : 𝕜) • P v := by
    intro v
    rw [hT', Algebra.algebraMap_eq_smul_one, map_sub]
    rfl
  -- no number of `[x, y]` is in the spectrum of `T'`
  have hspec : ∀ lam ∈ Icc x y, (lam : 𝕜) ∉ spectrum 𝕜 T' := by
    intro lam hlam
    obtain ⟨κ, hκ, hbound⟩ := exists_pos_forall_le_norm_apply_sub_smul hT hx hy hfin hlam
    have hsa : IsSelfAdjoint (T' - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) :=
      hT'sa.sub (IsSelfAdjoint.algebraMap _ (RCLike.conj_ofReal lam))
    have hunit : IsUnit (T' - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) := by
      refine isUnit_of_isSelfAdjoint_of_forall_le_norm hsa (lt_min hκ one_pos) fun v => ?_
      have hu : v - P v ∈ Wᗮ := W.sub_starProjection_mem_orthogonal v
      have hw : P v ∈ W := W.starProjection_apply_mem v
      have e1 : (T' - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) v =
          (T (v - P v) - (lam : 𝕜) • (v - P v)) + ((y + 1 - lam : ℝ) : 𝕜) • P v := by
        have : (T' - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) v = T' v - (lam : 𝕜) • v := by
          rw [Algebra.algebraMap_eq_smul_one]
          rfl
        rw [this, hT'app, RCLike.ofReal_sub, sub_smul, smul_sub]
        abel
      have hu' : T (v - P v) - (lam : 𝕜) • (v - P v) ∈ Wᗮ :=
        Submodule.sub_mem _ (apply_mem_orthogonal_iSup_eigenspace hT hu)
          (Submodule.smul_mem _ _ hu)
      have horth1 : inner 𝕜 (T (v - P v) - (lam : 𝕜) • (v - P v))
          (((y + 1 - lam : ℝ) : 𝕜) • P v) = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hu' _ (Submodule.smul_mem _ _ hw)
      have horth2 : inner 𝕜 (v - P v) (P v) = 0 := (Submodule.mem_orthogonal' _ _).mp hu _ hw
      have n1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth1
      have n2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
      rw [sub_add_cancel] at n2
      have n3 : ‖((y + 1 - lam : ℝ) : 𝕜) • P v‖ = (y + 1 - lam) * ‖P v‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith [hlam.2])]
      have n4 := hbound _ hu
      rw [e1]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [sq, sq, n1, n3]
      have hmin1 : min κ 1 ≤ κ := min_le_left _ _
      have hmin2 : min κ 1 ≤ 1 := min_le_right _ _
      have hmin0 : 0 < min κ 1 := lt_min hκ one_pos
      have k1 : (min κ 1 * ‖v - P v‖) * (min κ 1 * ‖v - P v‖) ≤
          ‖T (v - P v) - (lam : 𝕜) • (v - P v)‖ * ‖T (v - P v) - (lam : 𝕜) • (v - P v)‖ := by
        have : min κ 1 * ‖v - P v‖ ≤ ‖T (v - P v) - (lam : 𝕜) • (v - P v)‖ :=
          (mul_le_mul_of_nonneg_right hmin1 (norm_nonneg _)).trans n4
        exact mul_self_le_mul_self (by positivity) this
      have k2 : (min κ 1 * ‖P v‖) * (min κ 1 * ‖P v‖) ≤
          ((y + 1 - lam) * ‖P v‖) * ((y + 1 - lam) * ‖P v‖) := by
        have : min κ 1 * ‖P v‖ ≤ (y + 1 - lam) * ‖P v‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hlam.2]) (norm_nonneg _)
        exact mul_self_le_mul_self (by positivity) this
      have k3 : (min κ 1 * ‖v‖) * (min κ 1 * ‖v‖) =
          (min κ 1 * ‖v - P v‖) * (min κ 1 * ‖v - P v‖) +
            (min κ 1 * ‖P v‖) * (min κ 1 * ‖P v‖) := by
        rw [mul_mul_mul_comm, n2]
        ring
      rw [k3]
      exact add_le_add k1 k2
    rw [spectrum.mem_iff, not_not]
    have : algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜) - T' =
        -(T' - algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) (lam : 𝕜)) := by abel
    rw [this]
    exact hunit.neg
  -- the resolvent set is open: a larger interval misses the spectrum of `T'`
  have hopen : IsOpen {μ : ℝ | (μ : 𝕜) ∉ spectrum 𝕜 T'} :=
    (spectrum.isClosed (𝕜 := 𝕜) T').isOpen_compl.preimage RCLike.continuous_ofReal
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hopen x (hspec x ⟨le_rfl, hxy.le⟩)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hopen y (hspec y ⟨hxy.le, le_rfl⟩)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hgap : ∀ μ : ℝ, |μ - (x + y) / 2| < (y - x) / 2 + min δ₁ δ₂ →
      (μ : 𝕜) ∉ spectrum 𝕜 T' := by
    intro μ hμ
    rw [abs_lt] at hμ
    rcases lt_or_ge μ x with h1 | h1
    · exact hball₁ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left δ₁ δ₂])
    rcases lt_or_ge y μ with h2 | h2
    · exact hball₂ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right δ₁ δ₂])
    exact hspec μ ⟨h1, h2⟩
  refine ⟨(y - x) / 2 + min δ₁ δ₂, by linarith, fun u hu => ?_⟩
  have := le_norm_apply_sub_smul_of_forall_notMem_spectrum hT'sa (by linarith) hgap u
  have hPu : P u = 0 := (Submodule.starProjection_apply_eq_zero_iff W).mpr hu
  rwa [hT'app, hPu, sub_zero, smul_zero, add_zero] at this

end Window

omit [CompleteSpace 𝓗] in
/-- A finite-dimensional subspace `K` which meets the orthogonal complement of the
finite-dimensional subspace `L` only in zero has at most the dimension of `L`. -/
theorem finrank_le_of_forall_mem_orthogonal_eq_zero {K L : Submodule 𝕜 𝓗}
    [FiniteDimensional 𝕜 K] [FiniteDimensional 𝕜 L]
    (h : ∀ v ∈ K, v ∈ Lᗮ → v = 0) : finrank 𝕜 K ≤ finrank 𝕜 L := by
  have : CompleteSpace L := FiniteDimensional.complete 𝕜 L
  set f : K →ₗ[𝕜] 𝓗 := (L.starProjection : 𝓗 →ₗ[𝕜] 𝓗).comp K.subtype with hf
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : L.starProjection (v : 𝓗) = 0 := hv
    exact Subtype.ext (h v v.2 ((Submodule.starProjection_apply_eq_zero_iff L).mp h1))
  have hrange : LinearMap.range f ≤ L := by
    rintro _ ⟨v, rfl⟩
    exact L.starProjection_apply_mem _
  calc finrank 𝕜 K = finrank 𝕜 (LinearMap.range f) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ finrank 𝕜 L := Submodule.finrank_mono hrange

/-- **Stability of the number of eigenvalues in a window.**  Let `x < y` be outside the spectrum
of the self-adjoint operator `T`, which meets `[x, y]` in a finite set of eigenvalues of finite
multiplicity.  Every self-adjoint operator `T'` of the same kind which is close enough to `T`
in norm has as many eigenvalues in `[x, y]` as `T`, counted with multiplicity: the spans of the
eigenspaces for the numbers of `[x, y]` have the same dimension. -/
theorem exists_pos_forall_finrank_iSup_eigenspace_eq {T : 𝓗 →L[𝕜] 𝓗} {x y : ℝ}
    (hT : IsSelfAdjoint T) (hxy : x < y)
    (hx : (x : 𝕜) ∉ spectrum 𝕜 T) (hy : (y : 𝕜) ∉ spectrum 𝕜 T)
    (hfin : {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite)
    (hdim : ∀ μ ∈ Icc x y, FiniteDimensional 𝕜 (End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))) :
    ∃ η : ℝ, 0 < η ∧ ∀ T' : 𝓗 →L[𝕜] 𝓗, IsSelfAdjoint T' → ‖T' - T‖ < η →
      (x : 𝕜) ∉ spectrum 𝕜 T' → (y : 𝕜) ∉ spectrum 𝕜 T' →
      {μ : ℝ | μ ∈ Icc x y ∧ (μ : 𝕜) ∈ spectrum 𝕜 T'}.Finite →
      (∀ μ ∈ Icc x y, FiniteDimensional 𝕜 (End.eigenspace (T' : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))) →
      finrank 𝕜 ↥(⨆ μ ∈ Icc x y, End.eigenspace (T' : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) =
        finrank 𝕜 ↥(⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) := by
  obtain ⟨ρ₁, hρ₁, hin⟩ := exists_lt_forall_norm_apply_sub_smul_le hT hx hy hfin
  obtain ⟨ρ₂, hρ₂, hout⟩ := exists_lt_forall_le_norm_apply_sub_smul hT hxy hx hy hfin hdim
  refine ⟨min ((y - x) / 2 - ρ₁) (ρ₂ - (y - x) / 2), lt_min (by linarith) (by linarith),
    fun T' hT' hclose hx' hy' hfin' hdim' => ?_⟩
  obtain ⟨ρ₁', hρ₁', hin'⟩ := exists_lt_forall_norm_apply_sub_smul_le hT' hx' hy' hfin'
  obtain ⟨ρ₂', hρ₂', hout'⟩ := exists_lt_forall_le_norm_apply_sub_smul hT' hxy hx' hy' hfin' hdim'
  have hc1 : ‖T' - T‖ < (y - x) / 2 - ρ₁ := hclose.trans_le (min_le_left _ _)
  have hc2 : ‖T' - T‖ < ρ₂ - (y - x) / 2 := hclose.trans_le (min_le_right _ _)
  -- the two operators differ by little on every vector
  have hdiff : ∀ v : 𝓗, |‖T' v - (((x + y) / 2 : ℝ) : 𝕜) • v‖ -
      ‖T v - (((x + y) / 2 : ℝ) : 𝕜) • v‖| ≤ ‖T' - T‖ * ‖v‖ := by
    intro v
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have : T' v - (((x + y) / 2 : ℝ) : 𝕜) • v - (T v - (((x + y) / 2 : ℝ) : 𝕜) • v) =
        (T' - T) v := by
      rw [sub_sub_sub_cancel_right]
      rfl
    rw [this]
    exact (T' - T).le_opNorm v
  have : FiniteDimensional 𝕜
      ↥(⨆ μ ∈ Icc x y, End.eigenspace (T : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) :=
    finiteDimensional_iSup_eigenspace hfin hdim
  have : FiniteDimensional 𝕜
      ↥(⨆ μ ∈ Icc x y, End.eigenspace (T' : End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) :=
    finiteDimensional_iSup_eigenspace hfin' hdim'
  refine le_antisymm ?_ ?_
  · refine finrank_le_of_forall_mem_orthogonal_eq_zero fun v hv hvo => ?_
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 := hin' v hv
    have h2 := hout v hvo
    have h3 := (abs_le.mp (hdiff v)).1
    nlinarith
  · refine finrank_le_of_forall_mem_orthogonal_eq_zero fun v hv hvo => ?_
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 := hin v hv
    have h2 := hout' v hvo
    have h3 := (abs_le.mp (hdiff v)).2
    nlinarith

/-- A number outside the spectrum of the operator `B s₀` of a family that is continuous at
`s₀` is outside the spectrum of the operators `B s` for `s` near `s₀`. -/
theorem eventually_notMem_spectrum {X : Type*} [TopologicalSpace X] {B : X → 𝓗 →L[𝕜] 𝓗}
    {S : Set X} {s₀ : X} (hB : ContinuousWithinAt B S s₀) {μ : 𝕜}
    (h : μ ∉ spectrum 𝕜 (B s₀)) : ∀ᶠ s in nhdsWithin s₀ S, μ ∉ spectrum 𝕜 (B s) := by
  have hopen : IsOpen {A : 𝓗 →L[𝕜] 𝓗 | IsUnit (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) μ - A)} :=
    Units.isOpen.preimage (continuous_const.sub continuous_id)
  have hmem : B s₀ ∈ {A : 𝓗 →L[𝕜] 𝓗 | IsUnit (algebraMap 𝕜 (𝓗 →L[𝕜] 𝓗) μ - A)} := by
    rwa [spectrum.mem_iff, not_not] at h
  filter_upwards [hB (hopen.mem_nhds hmem)] with s hs
  rw [spectrum.mem_iff, not_not]
  exact hs

end ContinuousLinearMap
