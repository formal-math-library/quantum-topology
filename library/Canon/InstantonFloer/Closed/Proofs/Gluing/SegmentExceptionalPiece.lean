/-
An exceptional solution along a segment of gradients as a uniquely solvable piece.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPiece

/-!
# Exceptional solutions as pieces with a parameter

At a solution of two moving gradients that is transversely cut out with the parameter and has no
kernel with it, the linearised equation in an order, with the column of the parameter, has exactly
one solution in the parameter and the path for each bounded right hand side, and the solutions
are given by a bounded operator.

## Main results

* `FarTopology.InstantonClosed.exists_columnInverse`: unique solvability with a column gives a
  bounded operator.
* `FarTopology.InstantonClosed.exists_twoSegmentExceptionalPiece`: the piece.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- An equation with a column which has exactly one solution in the multiple of the column and the
path for each right hand side has a bounded operator of solutions. -/
theorem exists_columnInverse {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X}
    (hA : ∀ φ, Continuous fun t => A t φ) (B : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X)
    (h : ∀ f : ℝ →ᵇ X, ∃! z : ℝ × (ℝ →ᵇ X), IsWeakPath i A B ⇑(f - z.1 • col) z.2) :
    ∃ R : (ℝ →ᵇ X) →L[ℝ] ℝ × (ℝ →ᵇ X), ∀ f (z : ℝ × (ℝ →ᵇ X)),
      IsWeakPath i A B ⇑(f - z.1 • col) z.2 ↔ z = R f := by
  choose g hg huniq using h
  set L : (ℝ →ᵇ X) →ₗ[ℝ] ℝ × (ℝ →ᵇ X) :=
    { toFun := g
      map_add' := fun w w' => (huniq _ _ (by
        convert (hg w).add (hg w') using 1
        · funext t
          simp
          module
        · funext t
          simp)).symm
      map_smul' := fun c w => (huniq _ _ (by
        convert (hg w).smul c using 1
        · funext t
          simp
          module
        · funext t
          simp)).symm }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u x y hu hy => ?_,
    fun w v => ⟨huniq w v, fun hv => hv ▸ hg w⟩⟩
  exact huniq x y (mem_weakGraph.1 ((isClosed_weakGraph hA B).mem_of_tendsto
    ((hu.sub (((continuous_fst.tendsto y).comp hy).smul
      (tendsto_const_nhds (x := col)))).prodMk_nhds ((continuous_snd.tendsto y).comp hy))
    (Eventually.of_forall fun n => hg (u n))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}

-- the term on the completions unfolds slowly
set_option maxHeartbeats 800000 in
/-- **An exceptional solution on a segment as a piece**: transversely cut out with the parameter
and without kernel, in the order its linearised equation with the column of the parameter is
uniquely solvable, by a bounded operator. -/
theorem exists_twoSegmentExceptionalPiece {F : ℝ → OrientedFrame o}
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
    {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
    {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'a : ∀ r t, a ≤ |t| → σ' (r, t) = 0)
    {G : ℝ → ℝ → Form M → Form M}
    (hG : ∀ r t X, IsConnection X → G r t X = P.gradient (σ (r, t)) X +
      matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') X)))
    (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e) {δ : ℝ} (hδ : IsShift P π δ) {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {r₀ : ℝ} {B : ℝ → Form M}
    (hB : IsPathSolution e F (G r₀) α β B)
    (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ B τ u t).2 = (w t).2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ B τ u = 0 → τ = 0 ∧ u = 0)
    {c : smoothPaths M} (hc : (c : PairPath M) = parameterColumn e (fun _ => F) G r₀ B)
    {n : ℕ} {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB' : ∀ t (v : PairFields e),
      B' t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (movingPathTerm P P' F hF (fun t => σ (r₀, t)) (fun t => σ' (r₀, t)) t (hB.1 t) v))
    {col : ℝ →ᵇ Completion (PairFields e)}
    (hcol : ∀ t, col t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (pathPairFields e F c t)) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ × (ℝ →ᵇ Completion (PairFields e)),
      ∀ f (z : ℝ × (ℝ →ᵇ Completion (PairFields e))),
        IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(f - z.1 • col) z.2 ↔ z = R f := by
  obtain ⟨B₀, col₀, C, κ, μp, μm, hκ, hB₀, hKp, hKm, hgp, hgm, hD, hcs, hcol₀, htop⟩ :=
    exists_twoSegmentTerm hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hB hreg hc
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  have hclamp := frame_eq_clamp_of_rest ha hl hr
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set i := hT.inclusion ^ n with hi
  have hincl := inclusion_pow_apply_of_embed hB₀.apply_coe hB'
  have hic : ∀ t, i (col t) = col₀ t := fun t => by
    rw [hcol, hcol₀, hi, inclusion_pow_embed_self]
  have hsurj : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃ z : ℝ × (ℝ →ᵇ Completion (PairFields e)),
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(f - z.1 • col) z.2 := fun f => by
    obtain ⟨g, hg, k, hk, hgk⟩ := Submodule.mem_sup.1
      (htop.symm ▸ Submodule.mem_top : mulOp (BoundedContinuousFunction.const ℝ i) f ∈ _)
    obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hk
    obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 hg
    rw [eq_sub_of_add_eq hgk, ← (map_sub_smul_column hic τ f).1] at hx
    obtain ⟨v, -, hv⟩ := exists_lift_order hF ha hclamp hincl (f := f - τ • col) (v := x) hx
    exact ⟨(τ, v), hv⟩
  have hzero : ∀ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(-(τ • col)) v → τ = 0 ∧ v = 0 :=
    fun τ v hv => by
    have h := (isWeakPath_orderOperator_iff _ hincl).1 hv
    rw [← movingHessian_eq_comp_neg, ← hi, (map_sub_smul_column hic τ 0).2] at h
    obtain ⟨u, ⟨hu, hDu⟩, hux⟩ := exists_section_of_isWeakPath_column hF ha hl hr hκ hgp hgm
      hB₀ hKp hKm hD hcol₀ hcs (x := mulOp (BoundedContinuousFunction.const ℝ i) v) h
    obtain ⟨hτ, hu0⟩ := hker τ u hu (by
      rw [parametrisedLinearization_eq_add, ← hc]
      exact funext hDu)
    refine ⟨hτ, BoundedContinuousFunction.ext fun t => hT.injective_inclusion_pow n ?_⟩
    have hu' : u = 0 := Subtype.ext hu0
    have ht := hux t
    rw [hu'] at ht
    simpa [hi, Completion.coe_zero] using ht.symm
  refine exists_columnInverse (fun φ => continuous_movingOrderHessian e F hF n φ) B' col
    fun f => ?_
  obtain ⟨z, hz⟩ := hsurj f
  refine ⟨z, hz, fun z' hz' => ?_⟩
  obtain ⟨h1, h2⟩ := hzero (z'.1 - z.1) (z'.2 - z.2) (by
    convert hz'.sub hz using 1
    · funext t
      simp
      module
    · exact BoundedContinuousFunction.coe_sub _ _)
  exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

end FarTopology.InstantonClosed

end
