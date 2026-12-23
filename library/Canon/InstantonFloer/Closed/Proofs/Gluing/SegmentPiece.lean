/-
A solution on a segment of coefficients as a piece with one line of solutions with the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentFieldMaps
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterColumn
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign

/-!
# A solution on a segment of coefficients as a piece

Along fixed frames let the gradient at the parameter be, on connections, that of a smooth segment
of coefficients and a moved one of a second frame, which are `π` and `0` outside a window.
The column of the parameter at a solution between irreducible critical points is then a section of
compact support in time.  Where the solution is
transversely cut out with the parameter and has one line of kernel with it, the equation of the
order bordered by the column is onto bounded paths and its solutions are the multiples of the
fields of one kernel pair.

## Main results

* `FarTopology.InstantonClosed.parameterColumn_twoSegment_mem_sections`: the column.
* `FarTopology.InstantonClosed.exists_twoSegmentOrderZero`: the bordered equation in order zero.
* `FarTopology.InstantonClosed.exists_twoSegmentPiece`: the piece.
* `FarTopology.InstantonClosed.parameterColumn_mem_sections`,
  `FarTopology.InstantonClosed.exists_segmentOrderZero`,
  `FarTopology.InstantonClosed.exists_segmentPiece`: those of one gradient.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- An operator sends a path less a multiple of a column to that of the images. -/
theorem map_sub_smul_column {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i : X →L[ℝ] Y} {col : ℝ →ᵇ X} {col₀ : ℝ →ᵇ Y}
    (hic : ∀ t, i (col t) = col₀ t) (τ : ℝ) (f : ℝ →ᵇ X) :
    (fun t => i ((f - τ • col) t)) = ⇑(mulOp (BoundedContinuousFunction.const ℝ i) f - τ • col₀) ∧
      (fun t => i ((-(τ • col)) t)) = ⇑(-(τ • col₀)) := by
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · show i (f t - τ • col t) = i (f t) - τ • col₀ t
    rw [map_sub, map_smul, hic]
  · show i (-(τ • col t)) = -(τ • col₀ t)
    rw [map_neg, map_smul, hic]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The parametrised linearisation is that of the path plus the multiple of the column. -/
theorem parametrisedLinearization_eq_add (F : ℝ → ℝ → OrientedFrame o)
    (G : ℝ → ℝ → Form M → Form M) (r : ℝ) (A : ℝ → Form M) (τ : ℝ) (u : PairPath M) :
    parametrisedLinearization e F G r A τ u =
      pathLinearization e (F r) (G r) A u + τ • parameterColumn e F G r A := by
  funext t
  simp [parametrisedLinearization, parameterColumn, sub_eq_add_neg]

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] {P : PerturbationFamily e}
  {π : P.Element} {e' : OrientedFrame o} {P' : PerturbationFamily e'}

omit [ConnectedSpace M] in
/-- The term of an end is symmetric. -/
theorem inner_endTerm {γ : Form M} (hγ : IsConnection γ) (p q : Completion (PairFields e)) :
    ⟪endTerm P π hγ p, q⟫ = ⟪p, endTerm P π hγ q⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_endTerm]

section TwoGradients

variable {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
  {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'a : ∀ r t, a ≤ |t| → σ' (r, t) = 0)
  {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ r t X, IsConnection X → G r t X = P.gradient (σ (r, t)) X +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') X)))

variable (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e)

include hF hσ hσa hσ' hσ'a hG ha hFe in
/-- **The column of the parameter** along a bounded smooth path of connections is a section. -/
theorem parameterColumn_twoSegment_mem_sections (r₀ : ℝ) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t))
    (hp : IsBddPairPath e fun t => (0, A t)) :
    parameterColumn e (fun _ => F) G r₀ A ∈ sections e := by
  have hd : ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : ℝ × ℝ → Q},
      ContDiff ℝ ∞ f → ∀ t, HasDerivAt (fun r => f (r, t)) (fderiv ℝ f (r₀, t) (1, 0)) r₀ :=
    fun hf t => (hf.differentiable (by simp) (r₀, t)).hasFDerivAt.comp_hasDerivAt r₀
      ((hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ t))
  have hs : ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : ℝ × ℝ → Q},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => deriv (fun r => f (r, t)) r₀ := fun hf => by
    simp only [fun t => (hd hf t).deriv]
    exact ((hf.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hcol : parameterColumn e (fun _ => F) G r₀ A = -fun t => ((0,
    matForm (cofactorField e (F t))
      (P.gradient (deriv (fun r => σ (r, t)) r₀) (matForm ((F t).transition e) (A t)) +
        matForm (cofactorField e' e) (P'.gradient (deriv (fun r => σ' (r, t)) r₀)
          (matForm (e.transition e') (matForm ((F t).transition e) (A t)))))) : Pair M) :=
    funext fun t => congrArg Neg.neg
      (Prod.ext rfl (deriv_pathField_twoSegment hσ hσ' hG t r₀ (hA t)))
  rw [hcol, ← coe_sectionsSubmodule]
  exact Submodule.neg_mem _ ((Set.ext_iff.1 coe_sectionsSubmodule _).2
    (twoGradient_column_mem_sections hF ha hFe (hs hσ) (hs hσ')
      (fun t ht => by simp [hσa _ t ht]) (fun t ht => by simp [hσ'a _ t ht]) hA hp))

variable {δ : ℝ}
  (hδ : IsShift P π δ) {α β : Form M} (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
  (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {r₀ : ℝ} {B : ℝ → Form M}
  (hB : IsPathSolution e F (G r₀) α β B)
  (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
    (parametrisedLinearization e (fun _ => F) G r₀ B τ u t).2 =
      (w t).2)
  (hline : ∃ (τ₀ : ℝ) (v : PairPath M), v ∈ sections e ∧ (τ₀ ≠ 0 ∨ v ≠ 0) ∧
    parametrisedLinearization e (fun _ => F) G r₀ B τ₀ v = 0 ∧
    ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ B τ u = 0 →
        ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v)
  {c : smoothPaths M}
  (hc : (c : PairPath M) = parameterColumn e (fun _ => F) G r₀ B)

include hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hB hreg hline hc

omit hline

/-- **The term along the solution**: its rates and gaps, and the right hand sides span with the
column. -/
theorem exists_twoSegmentTerm :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (col₀ : ℝ →ᵇ Completion (PairFields e)) (C κ μp μm : ℝ),
      0 < κ ∧ IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' F hF
        (fun t => σ (r₀, t)) (fun t => σ' (r₀, t)) t (hB.1 t)) B₀ ∧
      (∀ t, 0 ≤ t → ‖B₀ t - endTerm P π hβ.1.1‖ ≤ C * Real.exp (-κ * t)) ∧
      (∀ t, t ≤ 0 → ‖B₀ t - endTerm P π hα.1.1‖ ≤ C * Real.exp (κ * t)) ∧
      IsEndGap toCompletion (Cylinder.movingHessian e F a) (endTerm P π hβ.1.1) μp ∧
      IsEndGap toCompletion (Cylinder.movingHessian e F (-a)) (endTerm P π hα.1.1) μm ∧
      IsMovingOperator e F (fun t => movingPathTerm P P' F hF (fun t => σ (r₀, t))
        (fun t => σ' (r₀, t)) t (hB.1 t)) (pathLinearization e F (G r₀) B) ∧
      (c : PairPath M) ∈ sections e ∧
      (∀ t, col₀ t = (pathPairFields e F c t : Completion (PairFields e))) ∧
      pathRightHandSides toCompletion (Cylinder.movingHessian e F) B₀ ⊔ ℝ ∙ col₀ = ⊤ := by
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  have hη : ∀ j, IsBddSmooth j fun t => σ (r₀, t) := fun j => by
    simpa using isBddSmooth_add_of_support π (ρ := fun t => σ (r₀, t) - π)
      ((hσ.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const) (a := a)
      (fun t ht => by rw [hσa r₀ t ht, sub_self]) j
  have hη' : ∀ j, IsBddSmooth j fun t => σ' (r₀, t) := fun j => by
    simpa using isBddSmooth_add_of_support (0 : P'.Element) (ρ := fun t => σ' (r₀, t))
      (hσ'.comp (contDiff_const.prodMk contDiff_id)) (a := a) (fun t ht => hσ'a r₀ t ht) j
  obtain ⟨B₀, C, κ, hκ, hB₀, hKm, hKp, -, -⟩ := exists_movingPath P P' F hF
    (fun t => σ (r₀, t)) (fun t => σ' (r₀, t)) ha hFe hη hη'
    (π := π) (fun t ht => hσa r₀ t ht.le) (fun t ht => hσ'a r₀ t ht.le) hα.1.1 hβ.1.1 hB
  have hD : IsMovingOperator e F (fun t => movingPathTerm P P' F hF (fun t => σ (r₀, t))
      (fun t => σ' (r₀, t)) t (hB.1 t))
      (pathLinearization e F (G r₀) B) :=
    isMovingOperator_pathLinearization P P' F hF (fun t => σ (r₀, t)) (fun t => σ' (r₀, t))
      (fun t X hX => hG r₀ t X hX) hB.1
  obtain ⟨K', B₀', hK', hadj⟩ := exists_movingPath_adjoint P P' F hF (fun t => σ (r₀, t))
    (fun t => σ' (r₀, t)) hFe hB.1 hB₀
  have hgap : ∀ {γ : Form M} (hγ : IsConnection γ), γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      ∀ t, a ≤ |t| →
        ∃ μ, IsEndGap toCompletion (Cylinder.movingHessian e F t) (endTerm P π hγ) μ :=
    fun hγ h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hγ
      (by simpa using injective_hessianEnd_sub P π hγ hδ h (c := 0) (left_mem_Icc.2 hδ.1.le))
      (endTerm_coe (P := P) (π := π) hγ)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-a) (by rw [abs_neg, abs_of_nonneg ha])
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ a (le_abs_self a)
  have hbd : IsBddPairPath e fun t => (0, B t) := by
    simpa using isBddPairPath_sub_of_ends hB.1 hB.2.1 hB.2.2.2.1 hB.2.2.2.2 hα.1.1 hβ.1.1
      isConnection_trivial
  have hcs : (c : PairPath M) ∈ sections e :=
    hc ▸ parameterColumn_twoSegment_mem_sections hF hσ hσa hσ' hσ'a hG ha hFe r₀ hB.1 hbd
  obtain ⟨col₀, hcol₀⟩ := exists_boundedPath_fields hF hl hr hcs
  refine ⟨B₀, col₀, C, κ, μp, μm, hκ, hB₀, hKp, hKm, hgp, hgm, hD, hcs, hcol₀, ?_⟩
  refine pathRightHandSides_sup_column_eq_top hF ha hl hr hκ hgp hgm hB₀ hKp hKm hcol₀ hM
    (hasChainRule_twoGradient (η := fun t => σ (r₀, t))
      (η' := fun t => σ' (r₀, t)) (fun t X hX => hG r₀ t X hX) F)
    (fun g hg t X hX => twoGradient_gaugeTransform (η := fun t => σ (r₀, t))
      (η' := fun t => σ' (r₀, t))
      (fun t X hX => hG r₀ t X hX) hg t hX) hB hD hK' hadj (inner_endTerm hβ.1.1)
    (inner_endTerm hα.1.1) fun w hw => ?_
  obtain ⟨τ, u, hu, huw⟩ := hreg w hw
  refine ⟨τ, u, hu, fun t => ?_⟩
  rw [← huw t, parametrisedLinearization_eq_add, hc]
  rfl

include hline

/-- **The bordered equation in order zero**: with the column it is onto, and its solutions with a
multiple of the column are the multiples of the fields of one kernel pair. -/
theorem exists_twoSegmentOrderZero :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (col₀ : ℝ →ᵇ Completion (PairFields e)) (τ₀ : ℝ) (u : smoothPaths M)
      (k₀ : ℝ →ᵇ Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' F hF
        (fun t => σ (r₀, t)) (fun t => σ' (r₀, t)) t (hB.1 t)) B₀ ∧
      (∀ t, col₀ t = (pathPairFields e F c t : Completion (PairFields e))) ∧
      (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B₀ ⇑(f - τ • col₀) v) ∧
      (u : PairPath M) ∈ sections e ∧ (τ₀ ≠ 0 ∨ u ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) G r₀ B τ₀ u = 0 ∧
      (∀ t, k₀ t = (pathPairFields e F u t : Completion (PairFields e))) ∧
      IsWeakPath toCompletion (Cylinder.movingHessian e F) B₀ ⇑(-(τ₀ • col₀)) k₀ ∧
      ∀ (τ : ℝ) (x : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B₀ ⇑(-(τ • col₀)) x →
          ∃ r : ℝ, τ = r * τ₀ ∧ x = r • k₀ := by
  obtain ⟨B₀, col₀, C, κ, μp, μm, hκ, hB₀, hKp, hKm, hgp, hgm, hD, hcs, hcol₀, htop⟩ :=
    exists_twoSegmentTerm hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hB hreg hc
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  have hlin : ∀ (τ : ℝ) (u : PairPath M),
      parametrisedLinearization e (fun _ => F) G r₀ B τ u = 0 ↔
        ∀ t, pathLinearization e F (G r₀) B u t +
          τ • (c : PairPath M) t = 0 := fun τ u => by
    rw [parametrisedLinearization_eq_add, hc, funext_iff]
    exact Iff.rfl
  obtain ⟨τ₀, v, hv, hne, hker, huniq⟩ := hline
  obtain ⟨k₀, hk₀w, hk₀⟩ := exists_isWeakPath_of_section hF ha hl hr hB₀ hD hcol₀
    (u := ⟨v, ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩⟩) hv ((hlin τ₀ v).1 hker)
  refine ⟨B₀, col₀, τ₀, _, k₀, hB₀, hcol₀, fun f => ?_, hv,
    hne.imp_right fun h h' => h (congrArg Subtype.val h'), hker, fun t => (hk₀ t).symm, hk₀w,
    fun τ x hx => ?_⟩
  · obtain ⟨g, hg, k, hk, hgk⟩ := Submodule.mem_sup.1 (htop.symm ▸ Submodule.mem_top : f ∈ _)
    obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hk
    obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 hg
    refine ⟨τ, x, ?_⟩
    rwa [← hgk, add_sub_cancel_right]
  · obtain ⟨u', ⟨hu', hDu'⟩, hu'x⟩ := exists_section_of_isWeakPath_column hF ha hl hr hκ hgp hgm
      hB₀ hKp hKm hD hcol₀ hcs hx
    obtain ⟨r, hτ, hu'r⟩ := huniq τ u' hu' ((hlin τ u').2 hDu')
    refine ⟨r, hτ, BoundedContinuousFunction.ext fun t => ?_⟩
    rw [← hu'x, show u' = r • (⟨v, ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩⟩ : smoothPaths M) from
      Subtype.ext hu'r, map_smul, Pi.smul_apply, Completion.coe_smul]
    exact congrArg (r • ·) (hk₀ t)

/-- **A solution on a segment as a piece**: in the order the linearised equation bordered by the
column of the parameter is onto bounded paths and its solutions are the multiples of the fields of
a kernel pair. -/
theorem exists_twoSegmentPiece {n : ℕ}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB' : ∀ t (v : PairFields e),
      B' t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (movingPathTerm P P' F hF (fun t => σ (r₀, t)) (fun t => σ' (r₀, t)) t (hB.1 t) v))
    {col : ℝ →ᵇ Completion (PairFields e)}
    (hcol : ∀ t, col t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (pathPairFields e F c t)) :
    (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(f - τ • col) v) ∧
    ∃ (τ₀ : ℝ) (u : smoothPaths M) (k : ℝ →ᵇ Completion (PairFields e)),
      (u : PairPath M) ∈ sections e ∧ (τ₀ ≠ 0 ∨ u ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) G r₀ B τ₀ u = 0 ∧
      (∀ t, k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (pathPairFields e F u t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(-(τ₀ • col)) k ∧
      ∀ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(-(τ • col)) v →
          ∃ r : ℝ, τ = r * τ₀ ∧ v = r • k := by
  obtain ⟨B₀, col₀, τ₀, u, k₀, hB₀, hcol₀, hsurj, hu, hne, hker, hk₀, hk₀w, huniq⟩ :=
    exists_twoSegmentOrderZero hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hB hreg hline hc
  set i := (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n
    with hi
  have hincl := inclusion_pow_apply_of_embed hB₀.apply_coe hB'
  have hic : ∀ t, i (col t) = col₀ t := fun t => by
    rw [hcol, hcol₀, hi, inclusion_pow_embed_self]
  have hl : ∀ t, F t = F (max (-a) (min a t)) := frame_eq_clamp_of_rest ha
    (fun t ht => by rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])])
    fun t ht => by rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  refine ⟨fun f => ?_, ?_⟩
  · obtain ⟨τ, v, hv⟩ := hsurj (mulOp (BoundedContinuousFunction.const ℝ i) f)
    rw [← (map_sub_smul_column hic τ f).1] at hv
    obtain ⟨v', -, hv'⟩ := exists_lift_order hF ha hl hincl (f := f - τ • col) (v := v) hv
    exact ⟨τ, v', hv'⟩
  rw [← (map_sub_smul_column hic τ₀ 0).2] at hk₀w
  obtain ⟨k, hk, hkw⟩ := exists_lift_order hF ha hl hincl (f := -(τ₀ • col)) (v := k₀) hk₀w
  refine ⟨τ₀, u, k, hu, hne, hker, fun t => (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).injective_inclusion_pow n ?_, hkw, fun τ v hv => ?_⟩
  · rw [hk, hk₀, inclusion_pow_embed_self]
  have h := (isWeakPath_orderOperator_iff _ hincl).1 hv
  rw [← movingHessian_eq_comp_neg, ← hi, (map_sub_smul_column hic τ 0).2] at h
  obtain ⟨r, hτ, hvr⟩ := huniq τ (mulOp (BoundedContinuousFunction.const ℝ i) v) h
  refine ⟨r, hτ, BoundedContinuousFunction.ext fun t => (solvableOperator_extendedHessianEnd
    (e := e) isConnection_trivial).injective_inclusion_pow n ?_⟩
  have ht := DFunLike.congr_fun hvr t
  rw [BoundedContinuousFunction.coe_smul, map_smul, hk]
  exact ht

end TwoGradients

section OneGradient

variable {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
  (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e)

include hF hσ hσa ha hFe in
/-- **The column of the parameter** of one gradient along a bounded smooth path of connections is a
section. -/
theorem parameterColumn_mem_sections (r₀ : ℝ) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hp : IsBddPairPath e fun t => (0, A t)) :
    parameterColumn e (fun _ => F) (fun r t => P.gradient (σ (r, t))) r₀ A ∈ sections e :=
  parameterColumn_twoSegment_mem_sections hF hσ hσa (σ' := fun _ => (0 : P.Element)) contDiff_const
    (fun _ _ _ => rfl) (fun r t X _ => gradient_eq_twoGradient (σ (r, t)) X) ha hFe r₀ hA hp

variable {δ : ℝ}
  (hδ : IsShift P π δ) {α β : Form M} (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
  (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {r₀ : ℝ} {B : ℝ → Form M}
  (hB : IsPathSolution e F (fun t => P.gradient (σ (r₀, t))) α β B)
  (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
    (parametrisedLinearization e (fun _ => F) (fun r t => P.gradient (σ (r, t))) r₀ B τ u t).2 =
      (w t).2)
  (hline : ∃ (τ₀ : ℝ) (v : PairPath M), v ∈ sections e ∧ (τ₀ ≠ 0 ∨ v ≠ 0) ∧
    parametrisedLinearization e (fun _ => F) (fun r t => P.gradient (σ (r, t))) r₀ B τ₀ v = 0 ∧
    ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) (fun r t => P.gradient (σ (r, t))) r₀ B τ u = 0 →
        ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v)
  {c : smoothPaths M}
  (hc : (c : PairPath M) =
    parameterColumn e (fun _ => F) (fun r t => P.gradient (σ (r, t))) r₀ B)

include hF hσ hσa ha hFe hδ hα hβ hM hB hreg hline hc

omit hline

/-- **The term along the solution** of one gradient. -/
theorem exists_segmentTerm :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (col₀ : ℝ →ᵇ Completion (PairFields e)) (C κ μp μm : ℝ),
      0 < κ ∧ IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P F hF
        (fun t => σ (r₀, t)) (fun _ => 0) t (hB.1 t)) B₀ ∧
      (∀ t, 0 ≤ t → ‖B₀ t - endTerm P π hβ.1.1‖ ≤ C * Real.exp (-κ * t)) ∧
      (∀ t, t ≤ 0 → ‖B₀ t - endTerm P π hα.1.1‖ ≤ C * Real.exp (κ * t)) ∧
      IsEndGap toCompletion (Cylinder.movingHessian e F a) (endTerm P π hβ.1.1) μp ∧
      IsEndGap toCompletion (Cylinder.movingHessian e F (-a)) (endTerm P π hα.1.1) μm ∧
      IsMovingOperator e F (fun t => movingPathTerm P P F hF (fun t => σ (r₀, t)) (fun _ => 0) t
        (hB.1 t)) (pathLinearization e F (fun t => P.gradient (σ (r₀, t))) B) ∧
      (c : PairPath M) ∈ sections e ∧
      (∀ t, col₀ t = (pathPairFields e F c t : Completion (PairFields e))) ∧
      pathRightHandSides toCompletion (Cylinder.movingHessian e F) B₀ ⊔ ℝ ∙ col₀ = ⊤ :=
  exists_twoSegmentTerm hF hσ hσa (σ' := fun _ => (0 : P.Element)) contDiff_const
    (fun _ _ _ => rfl) (fun r t X _ => gradient_eq_twoGradient (σ (r, t)) X) ha hFe hδ hα hβ hM hB
    hreg hc

include hline

/-- **The bordered equation in order zero** of one gradient. -/
theorem exists_segmentOrderZero :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (col₀ : ℝ →ᵇ Completion (PairFields e)) (τ₀ : ℝ) (u : smoothPaths M)
      (k₀ : ℝ →ᵇ Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P F hF
        (fun t => σ (r₀, t)) (fun _ => 0) t (hB.1 t)) B₀ ∧
      (∀ t, col₀ t = (pathPairFields e F c t : Completion (PairFields e))) ∧
      (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B₀ ⇑(f - τ • col₀) v) ∧
      (u : PairPath M) ∈ sections e ∧ (τ₀ ≠ 0 ∨ u ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) (fun r t => P.gradient (σ (r, t))) r₀ B τ₀ u = 0 ∧
      (∀ t, k₀ t = (pathPairFields e F u t : Completion (PairFields e))) ∧
      IsWeakPath toCompletion (Cylinder.movingHessian e F) B₀ ⇑(-(τ₀ • col₀)) k₀ ∧
      ∀ (τ : ℝ) (x : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B₀ ⇑(-(τ • col₀)) x →
          ∃ r : ℝ, τ = r * τ₀ ∧ x = r • k₀ :=
  exists_twoSegmentOrderZero hF hσ hσa (σ' := fun _ => (0 : P.Element)) contDiff_const
    (fun _ _ _ => rfl) (fun r t X _ => gradient_eq_twoGradient (σ (r, t)) X) ha hFe hδ hα hβ hM hB
    hreg hline hc

/-- **A solution on a segment of one gradient as a piece.** -/
theorem exists_segmentPiece {n : ℕ}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB' : ∀ t (v : PairFields e),
      B' t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (movingPathTerm P P F hF (fun t => σ (r₀, t)) (fun _ => 0) t (hB.1 t) v))
    {col : ℝ →ᵇ Completion (PairFields e)}
    (hcol : ∀ t, col t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (pathPairFields e F c t)) :
    (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(f - τ • col) v) ∧
    ∃ (τ₀ : ℝ) (u : smoothPaths M) (k : ℝ →ᵇ Completion (PairFields e)),
      (u : PairPath M) ∈ sections e ∧ (τ₀ ≠ 0 ∨ u ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) (fun r t => P.gradient (σ (r, t))) r₀ B τ₀ u = 0 ∧
      (∀ t, k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (pathPairFields e F u t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(-(τ₀ • col)) k ∧
      ∀ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(-(τ • col)) v →
          ∃ r : ℝ, τ = r * τ₀ ∧ v = r • k :=
  exists_twoSegmentPiece hF hσ hσa (σ' := fun _ => (0 : P.Element)) contDiff_const
    (fun _ _ _ => rfl) (fun r t X _ => gradient_eq_twoGradient (σ (r, t)) X) ha hFe hδ hα hβ hM hB
    hreg hline hc hB' hcol

end OneGradient

end FarTopology.InstantonClosed

end
