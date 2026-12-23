/-
Tests for essentially self-adjoint operators.
-/
import Canon.Analysis.InnerProductSpace.EssentiallySelfAdjoint
import Canon.Lemmas.Analysis.InnerProductSpace.EssentiallySelfAdjoint

/-!
# Tests for essentially self-adjoint operators

* A bounded self-adjoint operator on a dense subspace is essentially self-adjoint, with itself as
  closure, and is self-adjoint only on all of the space; so on the sequences of finite support.
* Multiplication of the `n`-th term by `n`, on the sequences of finite support, is unbounded and
  essentially self-adjoint; on a smaller dense subspace it is symmetric and no longer essentially
  self-adjoint.
* Multiplication by `i` is closed and densely defined and is not essentially self-adjoint; nor is
  the symmetric operator whose domain is zero.
* An essentially self-adjoint operator has only one self-adjoint extension.
-/

noncomputable section

namespace LinearPMap.EssentiallySelfAdjointSanity

open scoped LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The adjoint of a bounded self-adjoint operator on a dense subspace is the operator. -/
theorem adjoint_toPMap {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) {p : Submodule 𝕜 E}
    (hp : Dense (p : Set E)) :
    ((T : E →ₗ[𝕜] E).toPMap p)† = (T : E →ₗ[𝕜] E).toPMap ⊤ := by
  rw [T.toPMap_adjoint_eq_adjoint_toPMap_of_dense hp, ContinuousLinearMap.isSelfAdjoint_iff'.1 hT]

/-- Example: a bounded self-adjoint operator on a dense subspace is essentially self-adjoint, its
closure is the operator on all of the space, and it is self-adjoint only if the subspace is
everything. -/
theorem isEssentiallySelfAdjoint_toPMap {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {p : Submodule 𝕜 E} (hp : Dense (p : Set E)) :
    IsEssentiallySelfAdjoint ((T : E →ₗ[𝕜] E).toPMap p) ∧
      ((T : E →ₗ[𝕜] E).toPMap p).closure = (T : E →ₗ[𝕜] E).toPMap ⊤ ∧
      (IsSelfAdjoint ((T : E →ₗ[𝕜] E).toPMap p) → p = ⊤) := by
  obtain ⟨hc, he⟩ := T.closure_toPMap_of_dense hp
  refine ⟨⟨hc, ?_⟩, he, fun h => ?_⟩
  · rw [he, isSelfAdjoint_def]
    exact adjoint_toPMap hT (by simp)
  · rw [isSelfAdjoint_def, adjoint_toPMap hT hp] at h
    exact (congrArg LinearPMap.domain h).symm

/-- Example: the identity of the sequences of finite support is essentially self-adjoint and is
not self-adjoint. -/
theorem finitelySupported_example :
    IsEssentiallySelfAdjoint ((1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2).toLinearMap.toPMap
        lp.finitelySupported) ∧
      ¬ IsSelfAdjoint ((1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2).toLinearMap.toPMap
        lp.finitelySupported) :=
  have h := isEssentiallySelfAdjoint_toPMap (IsSelfAdjoint.one _) lp.dense_finitelySupported
  ⟨h.1, fun hs => lp.finitelySupported_ne_top (h.2.2 hs)⟩

/-- Non-example: multiplication by `i` is closed and everywhere defined, and not essentially
self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_I :
    ¬ IsEssentiallySelfAdjoint
      ((Complex.I • (1 : ℂ →L[ℂ] ℂ) : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤) := by
  rintro ⟨-, h⟩
  set T : ℂ →L[ℂ] ℂ := Complex.I • 1 with hT
  rw [(T.closure_toPMap_of_dense (by simp)).2, isSelfAdjoint_def,
    T.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp)] at h
  have e := (LinearPMap.ext_iff.1 h).2 (x := 1) (hf := trivial) (hg := trivial)
  simp [hT, Complex.ext_iff, ← ContinuousLinearMap.star_eq_adjoint] at e
  norm_num at e

/-- Non-example: the zero operator with domain zero is symmetric and closed, and is not
essentially self-adjoint: the closure has no dense domain. -/
theorem not_isEssentiallySelfAdjoint_bot :
    ¬ IsEssentiallySelfAdjoint ((0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊥) := by
  rintro ⟨hc, h⟩
  have hd := h.dense_domain
  have hclosed : ((0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊥).IsClosed := by
    have e : ((0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊥).graph = ⊥ := by
      ext x
      simp [mem_graph_iff, Prod.ext_iff, eq_comm]
    rw [LinearPMap.IsClosed, e]
    exact isClosed_singleton
  have he : ((0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊥).closure = (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊥ :=
    eq_of_eq_graph (by
      rw [← hc.graph_closure_eq_closure_graph, IsClosed.submodule_topologicalClosure_eq hclosed])
  rw [he] at hd
  have h1 : (1 : ℂ) ∈ _root_.closure ({0} : Set ℂ) := by
    simpa [Dense] using hd 1
  simp at h1

/-- Property: the closure is the only self-adjoint extension. -/
theorem eq_closure_of_le {A B : E →ₗ.[𝕜] E} (hA : IsEssentiallySelfAdjoint A)
    (hB : IsSelfAdjoint B) (h : A ≤ B) : B = A.closure := by
  have hle : A.closure ≤ B := by
    refine le_of_le_graph ?_
    rw [← hA.1.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (le_graph_of_le h) hB.isClosed
  have h' := adjoint_le_adjoint hA.2.dense_domain hle
  rw [isSelfAdjoint_def.1 hB, isSelfAdjoint_def.1 hA.2] at h'
  exact le_antisymm h' hle

/-- Multiplication by a real sequence, on the sequences of finite support, is essentially
self-adjoint. -/
theorem isEssentiallySelfAdjoint_diagonal (a : ℕ → ℝ) :
    (lp.diagonal a).IsEssentiallySelfAdjoint := by
  obtain ⟨hc, he⟩ := lp.closure_diagonal a
  have hle := (lp.isFormalAdjoint_diagonal a).le_adjoint lp.dense_finitelySupported
  refine ⟨hc, ?_⟩
  rw [he, isSelfAdjoint_def]
  refine le_antisymm (adjoint_le_adjoint lp.dense_finitelySupported hle)
    (IsFormalAdjoint.le_adjoint (lp.dense_finitelySupported.mono hle.1) fun f g => ?_)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [lp.adjoint_diagonal_apply, lp.adjoint_diagonal_apply]
  simp
  ring

/-- Example: multiplication of the `n`-th term by `n`, on the sequences of finite support, is
unbounded and essentially self-adjoint. -/
theorem unbounded_example :
    ∃ A : lp (fun _ : ℕ => ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ => ℂ) 2,
      A.domain = lp.finitelySupported ∧ (∀ (f : A.domain) (n : ℕ), A f n = n * f.1 n) ∧
        ¬ Continuous A ∧ A.IsEssentiallySelfAdjoint :=
  ⟨lp.diagonal fun n => n, rfl, lp.diagonal_apply fun n => n, lp.not_continuous_diagonal,
    isEssentiallySelfAdjoint_diagonal _⟩

/-- Non-example: on the span of the differences of successive basis vectors, which is dense, the
same operator is symmetric and is not essentially self-adjoint. -/
theorem symmetric_non_example :
    ∃ A : lp (fun _ : ℕ => ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ => ℂ) 2,
      Dense (A.domain : Set (lp (fun _ : ℕ => ℂ) 2)) ∧ A.IsFormalAdjoint A ∧
        ¬ A.IsEssentiallySelfAdjoint := by
  refine ⟨(lp.diagonal fun n => n).domRestrict lp.differences, ?_, fun f g => ?_, fun h => ?_⟩
  · exact lp.dense_differences.mono (le_inf le_rfl lp.differences_le_finitelySupported)
  · exact lp.isFormalAdjoint_diagonal _ ⟨f.1, f.2.2⟩ ⟨g.1, g.2.2⟩
  · exact lp.closure_domRestrict_differences_ne h.1 (eq_closure_of_le h
      (isEssentiallySelfAdjoint_diagonal _).2 (domRestrict_le.trans (le_closure _))).symm

end LinearPMap.EssentiallySelfAdjointSanity

end
