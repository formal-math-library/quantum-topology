/-
A subfactor is irreducible when the bimodule of the big factor is.
-/
import Canon.Subfactor.Extremal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Irreducible subfactors and irreducible bimodules

The library calls an inclusion `N ≤ M` of von Neumann algebras irreducible when only the scalars of
`M` commute with `N`.  Here this is compared with the bimodule: `M`, with `N` acting from the left
and `M` from the right, has no sub-bimodule except zero and the dense ones.

## Main results

* `isIrreducible_iff_forall_isClosed`: on any Hilbert space of `M`, only the two trivial closed
  subspaces are invariant under `N` and the commutant of `M`.
* `isIrreducible_iff_forall_subbimodule`: every sub-bimodule of `M` is zero or dense in the norm of
  the trace.
-/

open Subfactor

namespace Checks.IrreducibleSubfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A self-adjoint operator that is no multiple of the identity has a closed subspace, neither zero
nor everything, that every operator commuting with it leaves invariant. -/
theorem exists_invariant {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (h : ∀ c : ℂ, a ≠ c • 1) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ x : H →L[ℂ] H, Commute a x → ∀ v ∈ K, x v ∈ K := by
  obtain ⟨s, hs, t, ht, hst⟩ : ∃ s ∈ spectrum ℝ a, ∃ t ∈ spectrum ℝ a, s < t := by
    by_contra! hsub
    obtain ⟨s, hs⟩ : ∃ s, ∀ r ∈ spectrum ℝ a, r = s := by
      rcases (spectrum ℝ a).eq_empty_or_nonempty with h0 | ⟨s, h0⟩
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨s, fun r hr => le_antisymm (hsub s h0 r hr) (hsub r hr s h0)⟩
    refine h s ?_
    conv_lhs => rw [← cfc_id' ℝ a]
    rw [cfc_congr (g := fun _ => s) fun r hr => hs r hr, cfc_const s a,
      Algebra.algebraMap_eq_smul_one]
    simp
  let f : ℝ → ℝ := fun r => max (r - (s + t) / 2) 0
  let g : ℝ → ℝ := fun r => max ((s + t) / 2 - r) 0
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hgf : cfc g a * cfc f a = 0 := by
    rw [← cfc_mul g f a, cfc_congr (g := fun _ => 0), cfc_const_zero]
    intro r _
    rcases le_total r ((s + t) / 2) with hr | hr <;> simp [f, g, max_eq_right (sub_nonpos.2 hr)]
  have h0 {k : ℝ → ℝ} (hk : Continuous k) {r : ℝ} (hr : r ∈ spectrum ℝ a) (hkr : k r ≠ 0) :
      cfc k a ≠ 0 := fun h0 => by
    rw [← cfc_const_zero ℝ a] at h0
    exact hkr ((eqOn_of_cfc_eq_cfc h0 :) hr)
  have hf0 : cfc f a ≠ 0 := h0 hf ht (by simp only [f]; rw [max_eq_left] <;> linarith)
  have hg0 : cfc g a ≠ 0 := h0 hg hs (by simp only [g]; rw [max_eq_left] <;> linarith)
  refine ⟨(cfc f a).range.topologicalClosure, Submodule.isClosed_topologicalClosure _,
    fun hbot => hf0 (ContinuousLinearMap.ext fun v => ?_),
    fun htop => hg0 (ContinuousLinearMap.ext fun v => ?_), fun x hx v hv => ?_⟩
  · simpa [hbot] using (cfc f a).range.le_topologicalClosure ⟨v, rfl⟩
  · have hle : (cfc f a).range.topologicalClosure ≤ (cfc g a).ker :=
      Submodule.topologicalClosure_minimal _
        (by rintro _ ⟨v, rfl⟩; exact congrArg (fun x : H →L[ℂ] H => x v) hgf) (cfc g a).isClosed_ker
    exact hle (htop ▸ Submodule.mem_top)
  · have hx' : Commute (cfc f a) x := hx.cfc_real f
    refine map_mem_closure x.continuous hv ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨x v, congrArg (fun y : H →L[ℂ] H => y v) hx'⟩

/-- A von Neumann algebra contains the real and imaginary parts of its elements. -/
theorem realPart_mem {A : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ A) :
    (realPart x : H →L[ℂ] H) ∈ A ∧ (imaginaryPart x : H →L[ℂ] H) ∈ A := by
  have h {y : H →L[ℂ] H} (hy : y ∈ A) : (realPart y : H →L[ℂ] H) ∈ A := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.toStarSubalgebra.smul_mem (add_mem hy (star_mem hy)) _
  exact ⟨h hx, by simpa using h (A.toStarSubalgebra.smul_mem hx (-Complex.I))⟩

/-- A von Neumann algebra contains the projections on the closed subspaces that its commutant leaves
invariant. -/
theorem starProjection_mem {A : VonNeumannAlgebra H} {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (h : ∀ y ∈ A.commutant, ∀ v ∈ K, y v ∈ K) : K.starProjection ∈ A :=
  (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection A).2
    fun y hy v hv => by simpa using h y hy v (by simpa using hv)

/-- An inclusion `N ≤ M` is irreducible exactly when no closed subspace, except the two trivial
ones, is invariant under `N` and the commutant of `M`. -/
theorem isIrreducible_iff_forall_isClosed (hNM : N ≤ M) :
    IsIrreducible N M ↔ ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ x ∈ N, ∀ v ∈ K, x v ∈ K) → (∀ x ∈ M.commutant, ∀ v ∈ K, x v ∈ K) → K = ⊥ ∨ K = ⊤ := by
  constructor
  · rintro ⟨-, h⟩ K hK hN hM
    have : CompleteSpace K := hK.completeSpace_coe
    obtain ⟨c, hc⟩ := h K.starProjection (starProjection_mem hM)
      (starProjection_mem (by simpa using hN))
    rcases eq_or_ne c 0 with rfl | hc0
    · refine .inl (K.eq_bot_iff.2 fun v hv => ?_)
      rw [← K.starProjection_eq_self_iff.2 hv, hc]
      simp
    · refine .inr (K.eq_top_iff'.2 fun v => ?_)
      simpa [hc, hc0] using K.smul_mem c⁻¹ (K.starProjection_apply_mem v)
  · intro h
    have hsa (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) (haM : a ∈ M) (haN : a ∈ N.commutant) :
        ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
      by_contra! hne
      obtain ⟨K, hK, hbot, htop, hinv⟩ := exists_invariant ha hne
      rcases h K hK (fun x hx => hinv x (VonNeumannAlgebra.mem_commutant_iff.1 haN x hx).symm)
        (fun x hx => hinv x (VonNeumannAlgebra.mem_commutant_iff.1 hx a haM)) with h | h
      exacts [hbot h, htop h]
    refine ⟨hNM, fun x hx hx' => ?_⟩
    obtain ⟨c, hc⟩ := hsa _ (realPart x).2 (realPart_mem hx).1 (realPart_mem hx').1
    obtain ⟨d, hd⟩ := hsa _ (imaginaryPart x).2 (realPart_mem hx).2 (realPart_mem hx').2
    refine ⟨c + Complex.I * d, ?_⟩
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x, hc, hd]
    module

/-- **Irreducible subfactors.**  Let `ξ` be a cyclic vector of `M`, as the trace vector of a factor
of type II₁ on its standard space, where `‖x ξ‖` is the norm of the trace.  Then `N ≤ M` is
irreducible exactly when `M` is irreducible as an `N`-`M`-bimodule: every subspace of `M` that `N`
from the left and `M` from the right leave invariant is zero or dense in this norm. -/
theorem isIrreducible_iff_forall_subbimodule (hNM : N ≤ M) {ξ : H}
    (hξ : Dense {v | ∃ x ∈ M, x ξ = v}) :
    IsIrreducible N M ↔ ∀ V : Submodule ℂ (H →L[ℂ] H), (∀ v ∈ V, v ∈ M) →
      (∀ x ∈ N, ∀ v ∈ V, x * v ∈ V) → (∀ v ∈ V, ∀ y ∈ M, v * y ∈ V) →
        V = ⊥ ∨ Dense ((fun v => v ξ) '' (V : Set (H →L[ℂ] H))) := by
  rw [isIrreducible_iff_forall_isClosed hNM]
  constructor
  · intro h V hVM hN hM
    let K : Submodule ℂ H :=
      (V.map (ContinuousLinearMap.apply ℂ H ξ).toLinearMap).topologicalClosure
    have hKN : ∀ x ∈ N, ∀ w ∈ K, x w ∈ K := fun x hx w hw => by
      refine map_mem_closure x.continuous hw ?_
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨x * v, hN x hx v hv, rfl⟩
    have hKM : ∀ y ∈ M.commutant, ∀ w ∈ K, y w ∈ K := fun y hy w hw => by
      refine (Submodule.isClosed_topologicalClosure _).closure_subset
        (map_mem_closure (t := (K : Set H)) y.continuous hw ?_)
      rintro _ ⟨v, hv, rfl⟩
      have hyv : v (y ξ) = y (v ξ) := congrArg (fun z : H →L[ℂ] H => z ξ)
        (VonNeumannAlgebra.mem_commutant_iff.1 hy v (hVM v hv))
      have : v (y ξ) ∈ K := by
        refine map_mem_closure v.continuous (hξ (y ξ)) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨v * x, hM v hv x hx, rfl⟩
      exact hyv ▸ this
    rcases h K (Submodule.isClosed_topologicalClosure _) hKN hKM with hK | hK
    · refine .inl (V.eq_bot_iff.2 fun v hv => ?_)
      have : Set.EqOn v 0 {v | ∃ x ∈ M, x ξ = v} := by
        rintro _ ⟨x, hx, rfl⟩
        have : v (x ξ) ∈ K := Submodule.le_topologicalClosure _ ⟨v * x, hM v hv x hx, rfl⟩
        simpa [hK] using this
      exact ContinuousLinearMap.ext fun w =>
        congrFun (Continuous.ext_on hξ v.continuous continuous_zero this) w
    · exact .inr fun w => (hK ▸ Submodule.mem_top : w ∈ K)
  · intro h K hK hN hM
    have : CompleteSpace K := hK.completeSpace_coe
    let p := K.starProjection
    have hpN : p ∈ N.commutant := starProjection_mem (by simpa using hN)
    let V : Submodule ℂ (H →L[ℂ] H) :=
      { carrier := {v | v ∈ M ∧ p * v = v}
        add_mem' := fun hv hw => ⟨add_mem hv.1 hw.1, by rw [mul_add, hv.2, hw.2]⟩
        zero_mem' := ⟨zero_mem _, mul_zero _⟩
        smul_mem' := fun c v hv => ⟨M.toStarSubalgebra.smul_mem hv.1 c, by
          rw [mul_smul_comm, hv.2]⟩ }
    rcases h V (fun v hv => hv.1) (fun x hx v hv => ⟨mul_mem (hNM hx) hv.1, by
        rw [← mul_assoc, ← VonNeumannAlgebra.mem_commutant_iff.1 hpN x hx, mul_assoc, hv.2]⟩)
      (fun v hv y hy => ⟨mul_mem hv.1 hy, by rw [← mul_assoc, hv.2]⟩) with hV | hV
    · have hp0 : p = 0 := by
        have : p ∈ V := ⟨starProjection_mem hM, isStarProjection_starProjection.isIdempotentElem⟩
        simpa [hV] using this
      refine .inl (K.eq_bot_iff.2 fun w hw => ?_)
      rw [← K.starProjection_eq_self_iff.2 hw]
      exact congrArg (fun z : H →L[ℂ] H => z w) hp0
    · refine .inr (K.eq_top_iff'.2 fun w => hK.closure_subset (closure_mono ?_ (hV w)))
      rintro _ ⟨v, hv, rfl⟩
      exact K.starProjection_eq_self_iff.1 (congrArg (fun z : H →L[ℂ] H => z ξ) hv.2)

end Checks.IrreducibleSubfactor
