/-
The adjoint equations with the column of the parameter along glued points of a contraction.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ColumnWindowAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentColumnBound
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentGluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPointJets

/-!
# The adjoint equations along glued points of a contraction

Along a regular contraction at fixed frames let points of a moduli space come near the spliced
paths of a trajectory of index one and an exceptional solution, at parameters tending to that of
the solution.  For a nonnegative cut-off on whose window the velocity of the trajectory has
positive square, the equations along the points with their columns, bordered by their velocities on
the moved window, are bounded below with one constant, so their adjoint equations are solved up to
these velocities with one bound.

## Main results

* `FarTopology.InstantonClosed.exists_norm_column_sub_le`: nearby columns.
* `FarTopology.InstantonClosed.exists_columnAdjoint_of_window`: the adjoint equations from bounds.
* `FarTopology.InstantonClosed.exists_segmentColumnAdjoint_before`,
  `FarTopology.InstantonClosed.exists_segmentColumnAdjoint_after`: those along the points.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Generic

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- An equation with a column that has exactly one solution for each right hand side, with a linear
bound, has a solution operator. -/
theorem exists_columnSolutionOperator {B : ℝ →ᵇ (H →L[ℝ] H)} {col : ℝ →ᵇ H} {c : ℝ}
    (hA : ∀ φ, Continuous fun t => A t φ)
    (hlow : ∀ (f : ℝ →ᵇ H) (p : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B ⇑(f - p • col) v →
      |p| + ‖v‖ ≤ c * ‖f‖)
    (hex : ∀ f : ℝ →ᵇ H, ∃ (p : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B ⇑(f - p • col) v) :
    ∃ R : (ℝ →ᵇ H) × (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ H) × ℝ,
      IsSolutionOperator i A B ((ContinuousLinearMap.id ℝ ℝ).smulRight col) 0 0 R := by
  refine exists_isSolutionOperator hA fun w => ?_
  obtain ⟨p, v, hv⟩ := hex w.1
  refine ⟨(v, p), ⟨by simpa using hv, Subsingleton.elim _ _⟩, ?_⟩
  rintro ⟨v', p'⟩ ⟨hv₁', -⟩
  have hv' : IsWeakPath i A B ⇑(w.1 - p' • col) ⇑v' := by simpa using hv₁'
  have h0 : IsWeakPath i A B ⇑((0 : ℝ →ᵇ H) - (p' - p) • col) ⇑(v' - v) := by
    convert hv'.sub hv using 1
    all_goals funext t
    all_goals simp [sub_smul]
  have h1 := hlow 0 _ _ h0
  rw [norm_zero, mul_zero] at h1
  exact Prod.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [abs_nonneg (p' - p)])))
    (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith [norm_nonneg (v' - v)])
      (abs_nonneg _))))

end Generic

/-- Segments at rest far out are bounded and Lipschitz in the parameter, uniformly in time. -/
theorem exists_norm_slice_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : ℝ × ℝ → X} {p : X} {R : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hout : ∀ r t, R < |t| → Φ (r, t) = p) :
    ∃ N, 0 ≤ N ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ‖Φ (r, t)‖ ≤ N ∧
      ∀ r' ∈ Icc (0 : ℝ) 1, ‖Φ (r', t) - Φ (r, t)‖ ≤ N * |r' - r| := by
  obtain ⟨N, hN0, hN⟩ := exists_norm_slice_sub_le hΦ hout
  refine ⟨2 * N, by positivity, fun r hr t => ⟨(hN r hr t).1.trans (by linarith),
    fun r' hr' => ?_⟩⟩
  have hs : r + (r' - r) = r' := add_sub_cancel _ _
  have h1 := (hN r hr t).2.2.2 (r' - r) (hs.symm ▸ hr')
  rw [hs] at h1
  have h2 := norm_le_norm_add_norm_sub' (Φ (r', t) - Φ (r, t))
    ((r' - r) • fderiv ℝ Φ (r, t) (1, 0))
  rw [norm_smul, Real.norm_eq_abs] at h2
  have h3 : |r' - r| ≤ 1 := abs_le.2 ⟨by linarith [hr.2, hr'.1], by linarith [hr.1, hr'.2]⟩
  nlinarith [(hN r hr t).2.1, abs_nonneg (r' - r),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hN0 (abs_nonneg (r' - r)))]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

section Velocity

omit [ConnectedSpace M] [T2Space M] in
/-- Fields of near forms are near, in square mean. -/
theorem exists_norm_formField_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {b b' : Form M} (hb : IsConnection b)
    (hb' : IsConnection b') (ρ : ℝ), 0 ≤ ρ → (∀ i y, ‖b i y - b' i y‖ ≤ ρ) →
      ‖formField e b hb - formField e b' hb'‖ ≤ K * ρ := by
  obtain ⟨K, hK, h⟩ := exists_norm_formField_le_sup (e := e)
  refine ⟨K, hK, fun {b b'} hb hb' ρ hρ hd => ?_⟩
  have hd' : IsConnection (b - b') := by simpa [sub_eq_add_neg] using hb.add (hb'.smul (-1))
  rw [show formField e b hb - formField e b' hb' = formField e (b - b') hd' from
    toPair_injective (by simp [toPair_formField])]
  exact h hd' ρ hρ hd

omit [ConnectedSpace M] [T2Space M] in
/-- The velocities along a smooth path of connections are continuous fields. -/
theorem continuous_formField_vectorField {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) : Continuous fun t => formField e (vectorField P π (A t))
      (isConnection_vectorField P π (hA' t)) := by
  refine continuous_fields ?_ fun i => ?_
  · exact (continuous_const (y := (0 : ℍ[ℝ]))).congr fun p => by simp [toPair_formField]
  · simpa only [toPair_formField] using continuous_vectorField_path (P := P) (π := π) hA hA' i

omit [ConnectedSpace M] [T2Space M] in
/-- **Velocities on a window.**  Connections near a path on a window, with their derivatives, have
velocities near those of the path there. -/
theorem eventually_norm_velocity_sub_le {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {Y : ℝ → ℝ → Form M} (hY : ∀ τ s, IsConnection (Y τ s))
    (R : ℝ) (hnear : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s, |s| ≤ R → ∀ i y, ‖Y τ s i y - A s i y‖ ≤ ε ∧
      ∀ k, ‖e.deriv k (Y τ s i) y - e.deriv k (A s i) y‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in atTop, ∀ s, |s| ≤ R → ‖formField e (vectorField P π (Y τ s))
      (isConnection_vectorField P π (hY τ s)) - formField e (vectorField P π (A s))
      (isConnection_vectorField P π (hA' s))‖ ≤ ε := by
  choose S hS using fun i => ((isCompact_Icc (a := -|R|) (b := |R|)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hA i).continuous.continuousOn
  set B := ∑ i, |S i| + 1
  have hAb : ∀ s, |s| ≤ R → ∀ i y, ‖A s i y‖ ≤ B - 1 := fun s hs i y => by
    have h := hS i (s, y) ⟨abs_le.1 (hs.trans (le_abs_self R)), trivial⟩
    simpa [B] using h.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |S i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨K, hK, hKv⟩ := exists_norm_vectorField_sub_le_of_bound P π B
  obtain ⟨K', hK', hKf⟩ := exists_norm_formField_sub_le (e := e)
  set ρ := min 1 (ε / (K' * K + 1))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρε : K' * (K * ρ) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK) hK').trans ?_
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hnear ρ hρ] with τ h s hs
  refine (hKf _ _ (K * ρ) (by positivity) (hKv _ _ ρ (hY τ s) (hA' s) hρ
    (fun i y => (h s hs i y).1) (fun k i y => (h s hs i y).2 k) (fun i y => ?_)
    fun i y => (hAb s hs i y).trans (by linarith))).trans hρε
  linarith [norm_le_norm_add_norm_sub' (Y τ s i y) (A s i y), hAb s hs i y, (h s hs i y).1,
    min_le_left (1 : ℝ) (ε / (K' * K + 1))]

end Velocity

omit [ConnectedSpace M] [T2Space M] in
/-- The operators at irreducible critical points have no kernel below the shift. -/
theorem injective_hessianEnd_segment {δ : ℝ} (hδ : IsShift P π δ) {γ : Form M}
    (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ) :
    Function.Injective (hessianEnd P π hγ.1.1) := by
  simpa using injective_hessianEnd_sub P π hγ.1.1 hδ hγ (c := 0) (left_mem_Icc.2 hδ.1.le)

variable {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (hT : 1 ≤ T)
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hc : ∀ r t i, c r t i = (σ (r, t)).1 i)
  (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)

include hF hT hσ hc hσout hFe

omit [ConnectedSpace M] in
/-- **Nearby columns.**  Along solutions at nearby parameters which are near on the window the
columns of the parameter are near in square mean. -/
theorem exists_norm_column_sub_le : ∃ C, 0 ≤ C ∧ ∀ {r r₁ h D : ℝ},
    0 < h → |r - r₁| ≤ h → r ∈ Icc (0 : ℝ) 1 → r₁ ∈ Icc (0 : ℝ) 1 → r + h ≤ 1 →
    0 ≤ D → D ≤ 1 → ∀ {α β α₁ β₁ : Form M} {Z L : ℝ → Form M},
      IsPathSolution e F (contractionGradient H K T c r) α β Z →
      IsPathSolution e F (contractionGradient H K T c r₁) α₁ β₁ L →
      (∀ t, |t| ≤ T + 2 → ∀ i y, ‖Z t i y - L t i y‖ ≤ D) → ∀ v v₁ : ℝ → formFields e,
      (∀ t, (toPair (v t : PairFields e)).2 =
        -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r Z t).2) →
      (∀ t, (toPair (v₁ t : PairFields e)).2 =
        -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r₁ L t).2) →
      ∀ t, ‖v t - v₁ t‖ ≤ C * (h + D) := by
  obtain ⟨K₃, hK₃, hcol⟩ := exists_column_contraction (H := H) (K := K) hF hT hσ hc hσout hFe
  obtain ⟨K₁, -, hD⟩ := exists_isSliceData_contraction (H := H) (K := K) hF hT hσ hc hσout hFe
  obtain ⟨Kf, hKf, hform⟩ := exists_norm_formField_sub_le (e := e)
  refine ⟨9 * K₃ * (1 + Kf), by positivity, fun {r r₁ h D} hh hrr hr hr₁ hrh hD0 hD1
    {α β α₁ β₁ Z L} hZ hL hnear v v₁ hv hv₁ t => ?_⟩
  obtain ⟨u, -, hu0, huv, hub⟩ := hcol hr hZ
  obtain ⟨u₁, -, hu₁0, hu₁v, hub₁⟩ := hcol hr₁ hL
  rw [show v t = u t from formFields_ext ((hv t).trans (huv t).symm),
    show v₁ t = u₁ t from formFields_ext ((hv₁ t).trans (hu₁v t).symm)]
  by_cases ht : t ∈ Icc (-(T + 2)) (T + 2)
  swap
  · rw [hu0 t ht, hu₁0 t ht, sub_zero, norm_zero]
    positivity
  have hB := hZ.1 t
  have hclose : ∀ i y, ‖Z t i y - L t i y‖ ≤ D := hnear t (abs_le.2 ht)
  have hself : ‖diffField e hB hB‖ = 0 := by
    rw [norm_eq_zero]
    exact formFields_ext (by simp [toPair_diffField])
  have hdist : ‖diffField e (hL.1 t) hB‖ ≤ Kf * D := by
    rw [Submodule.coe_norm, show (diffField e (hL.1 t) hB : PairFields e) =
      formField e (Z t) hB - formField e (L t) (hL.1 t) from toPair_injective (by
        simp [toPair_diffField, toPair_formField])]
    exact hform hB (hL.1 t) D hD0 hclose
  set m := fun (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) => moverField (hD q hq) t hB
  have hrh0 : r + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hrh⟩
  have e1 : ‖m (r + h) hrh0 - m r hr - h • u t‖ ≤ K₃ * h * (h + Kf * D) := by
    refine (hub (hD r hr) h (hD _ hrh0) hrh0 t _ hB fun i y => by simp).trans ?_
    rw [hself, abs_of_pos hh]
    gcongr
    linarith [mul_nonneg hKf hD0]
  have hstep : ∀ s (hs : r₁ + s ∈ Icc (0 : ℝ) 1), |s| ≤ 2 * h →
      ‖m (r₁ + s) hs - m r₁ hr₁ - s • u₁ t‖ ≤ K₃ * (2 * h) * (2 * h + Kf * D) := fun s hs hle =>
    (hub₁ (hD r₁ hr₁) s (hD _ hs) hs t _ hB fun i y => (hclose i y).trans hD1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hle hK₃) (add_le_add hle hdist)
        (by positivity) (by positivity))
  have hs2 : r₁ + (r - r₁) ∈ Icc (0 : ℝ) 1 := by rwa [add_sub_cancel]
  have hs3 : r₁ + (r + h - r₁) ∈ Icc (0 : ℝ) 1 := by rwa [add_sub_cancel]
  have e2 := hstep (r - r₁) hs2 (hrr.trans (by linarith))
  have e3 := hstep (r + h - r₁) hs3 (by
    rw [show r + h - r₁ = r - r₁ + h by ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hh]; linarith))
  have hm : ∀ {q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1), q = q' →
      m q hq = m q' hq' := fun hq hq' he => by subst he; rfl
  rw [hm hs2 hr (add_sub_cancel r₁ r)] at e2
  rw [hm hs3 hrh0 (add_sub_cancel r₁ (r + h))] at e3
  have key : h • (u t - u₁ t) = (m (r + h) hrh0 - m r₁ hr₁ - (r + h - r₁) • u₁ t) -
      (m r hr - m r₁ hr₁ - (r - r₁) • u₁ t) - (m (r + h) hrh0 - m r hr - h • u t) := by
    module
  have := norm_smul h (u t - u₁ t)
  rw [key, Real.norm_eq_abs, abs_of_pos hh] at this
  refine le_of_mul_le_mul_left ((this.symm.trans_le ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add e3 e2)) e1))).trans ?_) hh
  nlinarith [mul_nonneg (mul_nonneg hK₃ hh.le) hD0, mul_nonneg (mul_nonneg hK₃ hh.le) hh.le,
    mul_nonneg (mul_nonneg (mul_nonneg hK₃ hh.le) hh.le) hKf,
    mul_nonneg (mul_nonneg (mul_nonneg hK₃ hh.le) hKf) hD0]

variable {Φ : ℝ × ℝ → P.Element} (hΦ : ContDiff ℝ ∞ Φ) {Φ' : ℝ × ℝ → P'.Element}
  (hΦ' : ContDiff ℝ ∞ Φ')
  (hG : ∀ r t B, IsConnection B → contractionGradient H K T c r t B = P.gradient (Φ (r, t)) B +
    matForm (cofactorField e' e) (P'.gradient (Φ' (r, t)) (matForm (e.transition e') B)))
  (hΦo : ∀ r t, T + 2 ≤ |t| → Φ (r, t) = π) (hΦ'o : ∀ r t, T + 2 ≤ |t| → Φ' (r, t) = 0)

omit [ConnectedSpace M] [T2Space M] hT hσ hc hσout hFe hF in
/-- The field of a column with its forms. -/
theorem pathPairFields_parameterColumn {r : ℝ} {Z : ℝ → Form M} {u : smoothPaths M}
    (hu : (u : PairPath M) = parameterColumn e (fun _ => F) (contractionGradient H K T c) r Z)
    {v : ℝ → formFields e} (hv : ∀ t, (toPair (v t : PairFields e)).2 =
      -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r Z t).2) (t : ℝ) :
    pathPairFields e F u t = -scaleFields e (rootMap e (F t)) (v t).1 := by
  refine FrameFields.ext' <| funext fun y => ?_
  rw [pathPairFields_apply, show smoothField e u t = -(v t).1 from toPair_injective ?_]
  · show rootDensity e (F t) y • -(v t).1 y = -(rootDensity e (F t) y • (v t).1 y)
    rw [smul_neg]
  · rw [toPair_smoothField, map_neg, hu]
    refine Prod.ext ?_ ?_
    · simp [parameterColumn, mem_formFields.1 (v t).2, Pi.zero_def]
    · rw [Prod.snd_neg, hv, neg_neg]

variable {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)

include hΦ hΦ' hG hΦo hΦ'o hδ hM

/-- **The piece of an exceptional solution**: its term, its column and the solution operator of
the equation with the column. -/
theorem exists_exceptionalColumnPiece {r₁ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    {L : ℝ → Form M} (hL : IsPathSolution e F (contractionGradient H K T c r₁) α β L)
    (hpair : IsRegularPair H K T c (fun _ => F) (r₁, L))
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r₁ L τ u = 0 →
        τ = 0 ∧ u = 0) :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (col₀ : ℝ →ᵇ Completion (PairFields e)) (v₀ : ℝ → formFields e)
      (R₁ : (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ) →L[ℝ]
        (ℝ →ᵇ Completion (PairFields e)) × ℝ),
      (∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
        (movingPathTerm P P' F hF (fun t => Φ (r₁, t)) (fun t => Φ' (r₁, t)) t (hL.1 t) v :
          Completion (PairFields e))) ∧
      (∀ t, (toPair (v₀ t : PairFields e)).2 =
        -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r₁ L t).2) ∧
      (∀ t, col₀ t = ((-scaleFields e (rootMap e (F t)) (v₀ t).1 : PairFields e) :
        Completion (PairFields e))) ∧
      IsSolutionOperator toCompletion (Cylinder.movingHessian e F) B₀
        ((ContinuousLinearMap.id ℝ ℝ).smulRight col₀) 0 0 R₁ := by
  have ha : (0 : ℝ) ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hbd : IsBddPairPath e fun t => (0, L t) := by
    simpa using isBddPairPath_sub_of_ends hL.1 hL.2.1 hL.2.2.2.1 hL.2.2.2.2 hα.1.1 hβ.1.1
      isConnection_trivial
  have hcs := parameterColumn_twoSegment_mem_sections hF hΦ hΦo hΦ' hΦ'o hG ha hFe' r₁ hL.1 hbd
  obtain ⟨B₀, col₀, C, κ, μp, μm, hκ, hB₀, hKp, hKm, hgp, hgm, hop, hcs', hcol₀, htop⟩ :=
    exists_twoSegmentTerm hF hΦ hΦo hΦ' hΦ'o hG ha hFe' hδ hα hβ hM hL hpair
      (c := ⟨_, ⟨⟨hcs.1, hcs.2.1⟩, hcs.2.2.1⟩⟩) rfl
  obtain ⟨K₃, -, hcolf⟩ := exists_column_contraction (H := H) (K := K) hF hT hσ hc hσout hFe
  obtain ⟨v₀, -, -, hv₀, -⟩ := hcolf (Ioo_subset_Icc_self hr₁) hL
  obtain ⟨cb, -, hlow, hex⟩ := exists_columnBound hF ha hFe' hop hB₀ hκ hKp hKm hgp hgm hcs' hcol₀
    htop fun τ u hu h => by
      obtain ⟨hτ, hu0⟩ := hker τ u hu (by rw [parametrisedLinearization_eq_add]; exact funext h)
      exact ⟨hτ, Subtype.ext hu0⟩
  obtain ⟨R₁, hR₁⟩ := exists_columnSolutionOperator (fun φ => by
    simpa only [movingOrderHessian_zero] using continuous_movingOrderHessian e F hF 0 φ) hlow hex
  exact ⟨B₀, col₀, v₀, R₁, hB₀.apply_coe, hv₀, fun t => by
    rw [hcol₀, pathPairFields_parameterColumn rfl hv₀], hR₁⟩

/-- **The adjoint equations from bounds.**  Where the equations with the columns bordered by the
velocities on a window outside that of the contraction are bounded below by one constant and
solvable, the adjoint equations are solved with one bound. -/
theorem exists_columnAdjoint_of_window {K₁ : ℝ}
    (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    ∃ c₀ ≥ 0, ∀ {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {α β : Form M},
      α ∈ criticalSet P π ∧ IsIrreducible e α → β ∈ criticalSet P π ∧ IsIrreducible e β →
      ∀ {Z : ℝ → Form M} (hZ : IsPathSolution e F (contractionGradient H K T c r) α β Z)
        {χ : ℝ → ℝ} {R τ : ℝ}, ContDiff ℝ ∞ χ → (∀ s, R < |s| → χ s = 0) →
      (∀ t, |t - τ| ≤ R → T + 2 < |t|) → ∀ v : ℝ → formFields e,
      (∀ t, (toPair (v t : PairFields e)).2 =
        -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r Z t).2) →
      (∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        (∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
          (movingPathTerm P P' F hF (fun t => Φ (r, t)) (fun t => Φ' (r, t)) t (hZ.1 t) u :
            Completion (PairFields e))) →
        ∀ col : ℝ →ᵇ Completion (PairFields e), (∀ t, col t =
          ((-scaleFields e (rootMap e (F t)) (v t).1 : PairFields e) :
            Completion (PairFields e))) →
        (∀ (f : ℝ →ᵇ Completion (PairFields e)) (p : ℝ) (u : ℝ →ᵇ Completion (PairFields e)),
          IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) u →
            |p| + ‖u‖ ≤ c₁ * (‖f‖ + |∫ s, χ s * ⟪u (s + τ), ((formField e (vectorField P π
              (Z (s + τ))) (isConnection_vectorField P π (hZ.1 (s + τ))) : PairFields e) :
                Completion (PairFields e))⟫|)) ∧
        ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ),
          ∃ (p : ℝ) (u : ℝ →ᵇ Completion (PairFields e)),
            IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) u ∧
            ∫ s, χ s * ⟪u (s + τ), ((formField e (vectorField P π (Z (s + τ)))
              (isConnection_vectorField P π (hZ.1 (s + τ))) : PairFields e) :
                Completion (PairFields e))⟫ = y) →
      HasColumnAdjoint (hD r hr) hZ.1
        (fun t => χ (t - τ) • scaleForms e (density (hD r hr) t)
          (moverField (hD r hr) t (hZ.1 t))) v (-(T + 2)) (T + 2) c₀ := by
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have ha : (0 : ℝ) ≤ T + 2 := by linarith
  obtain ⟨w₀, w₁, hw₀, -, hw⟩ := exists_density_mem_Icc hF hFe' (hD 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨K₃, -, hcolf⟩ := exists_column_contraction (H := H) (K := K) hF hT hσ hc hσout hFe
  refine ⟨max (√w₁ * c₁ / √w₀) (√w₁ * c₁), le_max_of_le_right (by positivity),
    fun {r} hr {α β} hα hβ {Z} hZ {χ R τ} hχ hχs hwin v hv hbound => ?_⟩
  have hη : ∀ j, IsBddSmooth j fun t => Φ (r, t) := fun j => by
    simpa using isBddSmooth_add_of_support π (ρ := fun t => Φ (r, t) - π)
      ((hΦ.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const) (a := T + 2)
      (fun t ht => by rw [hΦo r t ht, sub_self]) j
  have hη' : ∀ j, IsBddSmooth j fun t => Φ' (r, t) := fun j => by
    simpa using isBddSmooth_add_of_support (0 : P'.Element) (ρ := fun t => Φ' (r, t))
      (hΦ'.comp (contDiff_const.prodMk contDiff_id)) (a := T + 2) (fun t ht => hΦ'o r t ht) j
  obtain ⟨B, C, κ, hκ, hB, hKm, hKp, -, -⟩ := exists_movingPath P P' F hF
    (fun t => Φ (r, t)) (fun t => Φ' (r, t)) ha hFe' hη hη'
    (π := π) (fun t ht => hΦo r t ht.le) (fun t ht => hΦ'o r t ht.le) hα.1.1 hβ.1.1 hZ
  obtain ⟨K', B', hK', hadj⟩ := exists_movingPath_adjoint P P' F hF (fun t => Φ (r, t))
    (fun t => Φ' (r, t)) hFe' hZ.1 hB
  have hgap : ∀ {γ : Form M} (hγ : IsConnection γ), γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      ∀ t, T + 2 ≤ |t| →
        ∃ μ, IsEndGap toCompletion (Cylinder.movingHessian e F t) (endTerm P π hγ) μ :=
    fun hγ h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hγ
      (by simpa using injective_hessianEnd_sub P π hγ hδ h (c := 0) (left_mem_Icc.2 hδ.1.le))
      (endTerm_coe (P := P) (π := π) hγ)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe' t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-(T + 2)) (by rw [abs_neg, abs_of_nonneg ha])
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ (T + 2) (le_abs_self _)
  have hbd : IsBddPairPath e fun t => (0, Z t) := by
    simpa using isBddPairPath_sub_of_ends hZ.1 hZ.2.1 hZ.2.2.2.1 hZ.2.2.2.2 hα.1.1 hβ.1.1
      isConnection_trivial
  have hcs := parameterColumn_twoSegment_mem_sections hF hΦ hΦo hΦ' hΦ'o hG ha hFe' r hZ.1 hbd
  let u : smoothPaths M := ⟨_, ⟨⟨hcs.1, hcs.2.1⟩, hcs.2.2.1⟩⟩
  obtain ⟨col, hcol⟩ := exists_boundedPath_fields hF (rest_left ha hFe') (rest_right hFe')
    (u := u) hcs
  have hcol' : ∀ t, col t = ((-scaleFields e (rootMap e (F t)) (v t).1 : PairFields e) :
      Completion (PairFields e)) := fun t => by
    rw [hcol, pathPairFields_parameterColumn rfl hv]
  obtain ⟨u₀, -, hu₀, hu₀v, -⟩ := hcolf hr hZ
  obtain ⟨hlow, hex⟩ := hbound B hB.apply_coe col hcol'
  exact hasColumnAdjoint_of_windowBound hF ha hFe' hM hZ
    (isMovingOperator_pathLinearization P P' F hF (fun t => Φ (r, t)) (fun t => Φ' (r, t))
      (hG r) hZ.1) hB hK' hadj hκ hKp hKm (adjoint_endTerm hβ.1.1) (adjoint_endTerm hα.1.1)
    hgp hgm hχ hχs hwin (fun t ht => moverForm_contraction_of_lt (by linarith) hFe
      (fun q s hs => funext fun i => by rw [hc, hσout q s hs]; rfl) r
      (lt_trans (by linarith) (hwin t ht)) _)
    hlow hex (hD r hr) hw₀ (fun t y => hw t y) hcol' (by linarith)
    fun t ht => (formFields_ext ((hv t).trans (hu₀v t).symm)).trans (hu₀ t ht)

omit hΦ hΦ' hG hΦo hΦ'o hδ hM [ConnectedSpace M] in
/-- **Columns near that of a solution** along solutions at nearby parameters near it on the
window. -/
theorem exists_radius_column {r₁ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) {α₁ β₁ : Form M}
    {L : ℝ → Form M} (hL : IsPathSolution e F (contractionGradient H K T c r₁) α₁ β₁ L)
    {v₀ : ℝ → formFields e} (hv₀ : ∀ t, (toPair (v₀ t : PairFields e)).2 =
      -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r₁ L t).2)
    {col₀ : ℝ →ᵇ Completion (PairFields e)} (hcol₀ : ∀ t, col₀ t =
      ((-scaleFields e (rootMap e (F t)) (v₀ t).1 : PairFields e) : Completion (PairFields e)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → |r - r₁| ≤ η → ∀ {α β : Form M} {Z : ℝ → Form M},
      IsPathSolution e F (contractionGradient H K T c r) α β Z →
      (∀ t, |t| ≤ T + 2 → ∀ i y, ‖Z t i y - L t i y‖ ≤ η) → ∀ v : ℝ → formFields e,
      (∀ t, (toPair (v t : PairFields e)).2 =
        -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r Z t).2) →
      ∀ col : ℝ →ᵇ Completion (PairFields e), (∀ t, col t =
        ((-scaleFields e (rootMap e (F t)) (v t).1 : PairFields e) : Completion (PairFields e))) →
      ‖col - col₀‖ ≤ ε ∧ ∀ t, T + 2 < |t| → col t = 0 := by
  have hr₁' := Ioo_subset_Icc_self hr₁
  obtain ⟨K₁, -, hD⟩ := exists_isSliceData_contraction (H := H) (K := K) hF hT hσ hc hσout hFe
  obtain ⟨K₃, -, hcolf⟩ := exists_column_contraction (H := H) (K := K) hF hT hσ hc hσout hFe
  obtain ⟨w₀, w₁, -, -, hw⟩ := exists_density_mem_Icc hF hFe (hD r₁ hr₁')
  obtain ⟨C, hC, hcolC⟩ := exists_norm_column_sub_le (H := H) (K := K) hF hT hσ hc hσout hFe
  set e₀ := ε / (√w₁ * (2 * C) + 1)
  have he₀ : 0 < e₀ := by positivity
  set η := min (min 1 e₀) ((1 - r₁) / 2)
  have hη : 0 < η := lt_min (lt_min one_pos he₀) (by linarith [hr₁.2])
  refine ⟨η, hη, fun {r} hr hrr {α β Z} hZ hnear v hv col hcol =>
    ⟨(BoundedContinuousFunction.norm_le hε.le).2 fun t => ?_, fun t ht => ?_⟩⟩
  · have hη2 : η ≤ (1 - r₁) / 2 := min_le_right _ _
    have h1 := hcolC hη hrr hr hr₁' (by linarith only [(abs_le.1 hrr).2, hη2]) hη.le
      ((min_le_left _ _).trans (min_le_left _ _)) hZ hL hnear v v₀ hv hv₀ t
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hcol, hcol₀, ← Completion.coe_sub,
      Completion.norm_coe,
      show -scaleFields e (rootMap e (F t)) (v t).1 - -scaleFields e (rootMap e (F t)) (v₀ t).1 =
        -scaleFields e (rootMap e (F t)) (v t - v₀ t).1 by rw [Submodule.coe_sub, map_sub]; abel,
      norm_neg]
    refine (norm_scaleFields_le _ (Real.sqrt_nonneg w₁) (fun y => ?_) _).trans
      ((mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans ?_)
    · rw [rootMap_apply, abs_of_pos (rootDensity_pos e (F t) y)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq, rootDensity_mul_self (hD r₁ hr₁')]
      exact (hw t y).2
    · have h2 : η ≤ e₀ := (min_le_left _ _).trans (min_le_right _ _)
      rw [show √w₁ * (C * (η + η)) = √w₁ * (2 * C) * η by ring]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  · obtain ⟨u, -, hu0, huv, -⟩ := hcolf hr hZ
    rw [hcol, show v t = 0 from (formFields_ext ((hv t).trans (huv t).symm)).trans
      (hu0 t fun hm => absurd (abs_le.2 hm) ht.not_ge)]
    simp

/-- **The adjoint equations along points near pieces.**  Where the equations with nearby data,
connections, columns and window vectors are bordered below with one constant, the adjoint
equations along points that come near the pieces with their first derivatives are solved with one
bound. -/
theorem exists_columnAdjoint_of_pieces {d : OrientationData P π}
    {a z : IrreducibleCriticalClass P π}
    {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z} {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1)
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x₁)) {α₁ β₁ : Form M} {L : ℝ → Form M}
    (hL : IsPathSolution e F (contractionGradient H K T c x₁) α₁ β₁ L) {A : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    {v₀ : ℝ → formFields e} (hv₀ : ∀ t, (toPair (v₀ t : PairFields e)).2 =
      -(parameterColumn e (fun _ => F) (contractionGradient H K T c) x₁ L t).2)
    {col₀ : ℝ →ᵇ Completion (PairFields e)} (hcol₀ : ∀ t, col₀ t =
      ((-scaleFields e (rootMap e (F t)) (v₀ t).1 : PairFields e) : Completion (PairFields e)))
    {S : ℝ → ℝ → Form M}
    (hjets : ∀ w, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i y, ‖e.iteratedDeriv w (pathForm (E τ).1.2 t i) y -
      e.iteratedDeriv w (S τ t i) y‖ ≤ ε)
    (hSL : ∀ᶠ τ in atTop, ∀ t, |t| ≤ T + 2 → S τ t = L t) {k : ℝ} (hk : k ≠ 0) {χ : ℝ → ℝ}
    {R : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ t, R < |t| → χ t = 0)
    (hSA : ∀ᶠ τ in atTop, ∀ s, |s| ≤ R → S τ (s + k * τ) = A s)
    {K₁ : ℝ} (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁)
    (hbd : ∃ c₁ ε T₀ : ℝ, 0 ≤ c₁ ∧ 0 < ε ∧ ∀ τ, T₀ ≤ τ →
      ∀ (η : ℝ → P.Element) (η' : ℝ → P'.Element),
      (∀ t, ‖η t - Φ (x₁, t)‖ ≤ ε ∧ ‖η' t - Φ' (x₁, t)‖ ≤ ε) →
      (∀ t, T + 2 < |t| → η t = π ∧ η' t = 0) → ∀ (Z : ℝ → Form M) (hZ : ∀ t, IsConnection (Z t)),
      (∀ t i y, ‖Z t i y - S τ t i y‖ ≤ ε) →
      ∀ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      (∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
        (movingPathTerm P P' F hF η η' t (hZ t) v : Completion (PairFields e))) →
      ∀ col : ℝ →ᵇ Completion (PairFields e), ‖col - col₀‖ ≤ ε →
      (∀ t, T + 2 < |t| → col t = 0) →
      ∀ w : ℝ → Completion (PairFields e), Continuous w → (∀ s, |s| ≤ R →
        ‖w s - ((formField e (vectorField P π (A s))
          (isConnection_vectorField P π (hA' s)) : PairFields e) :
            Completion (PairFields e))‖ ≤ ε) →
      (∀ (f : ℝ →ᵇ Completion (PairFields e)) (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) v →
          |p| + ‖v‖ ≤ c₁ * (‖f‖ + |∫ s, χ s * ⟪v (s + k * τ), w s⟫|)) ∧
      ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ),
        ∃ (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
          IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) v ∧
            ∫ s, χ s * ⟪v (s + k * τ), w s⟫ = y) :
    ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
      (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
        (contractionGradient H K T c) (E τ).1.1 (pathForm (E τ).1.2) t).2) →
      let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
      let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
      HasColumnAdjoint hl hE
        (fun t => χ (t - k * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
        v (-(T + 2)) (T + 2) c₀ := by
  obtain ⟨c₁, ε, T₀, hc₁, hε, hbd⟩ := hbd
  obtain ⟨c₀, hc₀, hcolA⟩ := exists_columnAdjoint_of_window hF hT hσ hc hσout hFe hΦ hΦ' hG hΦo
    hΦ'o hδ hM hD hc₁
  obtain ⟨N, hN0, hN⟩ := exists_norm_slice_le hΦ (R := T + 2) fun r t ht => hΦo r t ht.le
  obtain ⟨N', hN0', hN'⟩ := exists_norm_slice_le hΦ' (R := T + 2) fun r t ht => hΦ'o r t ht.le
  obtain ⟨η₁, hη₁, hrad⟩ := exists_radius_column (H := H) (K := K) hF hT hσ hc hσout hFe hx₁ hL
    hv₀ hcol₀ hε
  have hvel := eventually_norm_velocity_sub_le (P := P) (π := π) hA hA'
    (Y := fun τ s => pathForm (E τ).1.2 (s + k * τ))
    (fun τ s => isConnection_pathForm_of_mem_parametrisedModuli (E τ).2 _) R
    (fun η hη => by
      filter_upwards [hjets [] η hη, eventually_all.2 fun j => hjets [j] η hη, hSA]
        with τ h0 h1 hS s hs i y
      refine ⟨?_, fun j => ?_⟩
      · have h' := h0 (s + k * τ) i y
        rw [hS s hs] at h'
        simpa [OrientedFrame.iteratedDeriv] using h'
      · have h' := h1 j (s + k * τ) i y
        rw [hS s hs] at h'
        simpa [OrientedFrame.iteratedDeriv] using h') hε
  set η₂ := min η₁ (ε / (N + N' + 1))
  have hη₂ : 0 < η₂ := lt_min hη₁ (by positivity)
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop ((T + 3 + |R|) / |k|), hvel,
    hjets [] ε hε, hjets [] η₁ hη₁, hSL, Metric.tendsto_nhds.1 hl η₂ hη₂]
    with τ hτ₀ hτ hwτ hZε hZη hS hlτ v hv
  obtain ⟨hr, B, g₂, hg₂, hB, -, hEB⟩ := (E τ).2
  have hBE : B = pathForm (E τ).1.2 :=
    funext fun t => funext fun i => funext fun x => (hEB t x i).symm
  subst hBE
  rw [Real.dist_eq] at hlτ
  have hx₁' := Ioo_subset_Icc_self hx₁
  have hr' := Ioo_subset_Icc_self hr
  have hsmall : (N + N') * |(E τ).1.1 - x₁| ≤ ε := by
    have h1 := hlτ.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg ((E τ).1.1 - x₁)]
  intro hE hlD
  refine hcolA hr' ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
    ⟨gaugeTransform_mem_criticalSet P π hg₂ (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg₂⟩ hB hχ hχs (fun t ht => ?_) v hv
    fun B' hB' col hcol => ?_
  · rw [div_le_iff₀ (abs_pos.2 hk)] at hτ
    have h1 : |k * τ| ≤ |t - k * τ| + |t| := by
      linarith [abs_sub_abs_le_abs_sub (k * τ) t, abs_sub_comm t (k * τ)]
    have h2 : τ * |k| ≤ |k * τ| := by
      rw [abs_mul, mul_comm τ]
      exact mul_le_mul_of_nonneg_left (le_abs_self τ) (abs_nonneg k)
    linarith [le_abs_self R]
  obtain ⟨hcn, hc0⟩ := hrad hr' (hlτ.le.trans (min_le_left _ _)) hB (fun t ht i y => by
    have h := hZη t i y
    rw [hS t ht] at h
    simpa [OrientedFrame.iteratedDeriv] using h) v hv col hcol
  exact hbd τ hτ₀ (fun t => Φ ((E τ).1.1, t)) (fun t => Φ' ((E τ).1.1, t))
    (fun t => ⟨((hN x₁ hx₁' t).2 _ hr').trans (le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hN0') (abs_nonneg _)) hsmall),
      ((hN' x₁ hx₁' t).2 _ hr').trans (le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hN0) (abs_nonneg _)) hsmall)⟩)
    (fun t ht => ⟨hΦo _ t ht.le, hΦ'o _ t ht.le⟩) _ hB.1
    (fun t i y => by simpa [OrientedFrame.iteratedDeriv] using hZε t i y) B' hB' col hcn hc0 _
    ((Completion.continuous_coe _).comp
      ((continuous_formField_vectorField hB.2.1 hB.1).comp (continuous_add_const _)))
    fun s hs => by
      rw [← Completion.coe_sub, Completion.norm_coe]
      exact hwτ s hs

omit hΦ hΦ' hG hΦo hΦ'o

variable (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  {d : OrientationData P π} {a b z : IrreducibleCriticalClass P π}
  (hdec : ∀ u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
  {x : ℝ × (ℝ → Form M)} {g : M → ℍ[ℝ]} {A : ℝ → Form M} {h : M → ℍ[ℝ]}
  (hg : g ∈ gaugeGroup M) (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
  (hker : ∀ τ, ∀ u ∈ sections e,
    parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) x.1 x.2 τ u = 0 →
      τ = 0 ∧ u = 0)

include hπ hinv hadd hreg hrest hdec hg hx₁ hker

/-- **The adjoint equations before**: a trajectory, then an exceptional solution. -/
theorem exists_segmentColumnAdjoint_before
    {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z}
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1))
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hnear : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i y, ‖(E τ).1.2 (t, y) i -
      preglue (gaugeTransform e h (d.rep b)) A (fun r => gaugeTransform (F r) h (x.2 r))
        τ (t + τ) i y‖ ≤ ε)
    {K₁ : ℝ} (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁)
    {χ : ℝ → ℝ} {R : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ t, R < |t| → χ t = 0)
    (hpos : 0 < ∫ t, χ t * l2Inner e (vectorField P π (A t)) (vectorField P π (A t))) :
    ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
      (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
        (contractionGradient H K T c) (E τ).1.1 (pathForm (E τ).1.2) t).2) →
      let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
      let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
      HasColumnAdjoint hl hE
        (fun t => χ (t - (-2) * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
        v (-(T + 2)) (T + 2) c₀ := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hσ hc hσout
  have hΦo : ∀ r t, T + 2 ≤ |t| → Φ (r, t) = π := fun r t ht => (hfar r t (by linarith)).1
  have hΦ'o : ∀ r t, T + 2 ≤ |t| → Φ' (r, t) = 0 := fun r t ht => (hfar r t (by linarith)).2
  have hirr : ∀ {γ : Form M} {k : M → ℍ[ℝ]}, γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      k ∈ gaugeGroup M →
        gaugeTransform e k γ ∈ criticalSet P π ∧ IsIrreducible e (gaugeTransform e k γ) :=
    fun hγ hk => ⟨gaugeTransform_mem_criticalSet P π hk hγ.1, isIrreducible_gaugeTransform hγ.2 hk⟩
  have hrep := fun q => (⟨rep_mem_criticalSet d q, isIrreducible_rep d q⟩ :
    d.rep q ∈ criticalSet P π ∧ IsIrreducible e (d.rep q))
  have hinj : ∀ {γ : Form M} (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ),
      Function.Injective (hessianEnd P π hγ.1.1) := fun hγ => injective_hessianEnd_segment hδ hγ
  obtain ⟨hsol, hpair, hker'⟩ := isRegularPair_gauge_exceptional hF hT hσ hc hσout hFe hδ hM hπ
    hinv hadd hreg hrest (hrep b) (hirr (hrep z) hg) hx₁ hx hker hA.1
  obtain ⟨B₀, col₀, v₀, R₁, hB₀, hv₀, hcol₀, hR₁⟩ := exists_exceptionalColumnPiece hF hT hσ hc
    hσout hFe hΦ hΦ' hG hΦo hΦ'o hδ hM hx₁ (hirr (hrep b) hA.1) (hirr (hirr (hrep z) hg) hA.1)
    hsol hpair hker'
  have hx₁' := Ioo_subset_Icc_self hx₁
  obtain ⟨N, -, hN⟩ := exists_norm_slice_le hΦ (R := T + 2) fun r t ht => hΦo r t ht.le
  obtain ⟨N', -, hN'⟩ := exists_norm_slice_le hΦ' (R := T + 2) fun r t ht => hΦ'o r t ht.le
  obtain ⟨c₁, ε, T₀, hc₁, hε, hbd⟩ := exists_bound_columnWindow_before (π := π) hF
    (a := T + 2) (by linarith) (fun t ht => hFe t (by linarith))
    (σ₀ := fun t => Φ (x.1, t)) (σ₀' := fun t => Φ' (x.1, t)) (N := max N N')
    (fun t => ⟨(hN _ hx₁' t).1.trans (le_max_left _ _), (hN' _ hx₁' t).1.trans (le_max_right _ _)⟩)
    hsol.1 hB₀ hR₁ hA.2.1 (hrep a).1.1 (hirr (hrep b) hA.1).1.1
    (hπ.2.2 _ (hrep a).1 _ (hirr (hrep b) hA.1).1 _ hA.2.1) hA.2.2 (hinj (hrep a))
    (hinj (hirr (hrep b) hA.1))
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hsol.2.2.2.1 hε)
    hχ.continuous hχs hpos.ne'
  have hjets := (isNearPieces_of_subseq_decay (σ := 1) (hrep a).1.1 (hirr (hrep b) hA.1).1.1
    (hirr (hirr (hrep z) hg) hA.1).1.1 (isEndPath_of_isFlowLine hA.2.1)
    ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩ (Z := fun τ => pathForm (E τ).1.2)
    (fun τ => by
      obtain ⟨-, B, g₂, -, hB, -, hEB⟩ := (E τ).2
      rw [show pathForm (E τ).1.2 = B from
        funext fun t => funext fun i => funext fun x => hEB t x i]
      exact ⟨hB.2.1, hB.1, hB.2.2.2.1⟩)
    (fun S hS => exists_subseq_velocity_decay hdec hx₁ hl hS)
    fun ε hε => (hnear ε hε).mono fun τ h t i y => by rw [one_mul]; exact h t i y).1
  simp only [one_mul] at hjets
  refine exists_columnAdjoint_of_pieces hF hT hσ hc hσout hFe hΦ hΦ' hG hΦo hΦ'o hδ hM hx₁ hl
    hsol (isSmoothPath_of_isFlowLine hA.2.1) hA.2.1.1 hv₀ hcol₀ hjets ?_ (k := -2) (by norm_num)
    hχ hχs ?_ hD ⟨c₁, ε, T₀, hc₁, hε, by simpa only [neg_mul] using hbd⟩
  · filter_upwards [eventually_ge_atTop (T + 3)] with τ hτ t ht
    rw [preglue_of_ge _ _ _ _ (by linarith [(abs_le.1 ht).1]), add_sub_cancel_right]
  · filter_upwards [eventually_ge_atTop (|R| + 1)] with τ hτ s hs
    rw [preglue_of_le _ _ _ _ (by linarith [(abs_le.1 hs).2, le_abs_self R])]
    exact congrArg A (by ring)

/-- **The adjoint equations after**: an exceptional solution, then a trajectory. -/
theorem exists_segmentColumnAdjoint_after
    {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z}
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1))
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d b z)
    (hnear : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i y, ‖(E τ).1.2 (t, y) i -
      preglue (gaugeTransform e g (d.rep b)) x.2 (fun r => gaugeTransform e g (A r))
        τ (t - τ) i y‖ ≤ ε)
    {K₁ : ℝ} (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁)
    {χ : ℝ → ℝ} {R : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ t, R < |t| → χ t = 0)
    (hpos : 0 < ∫ t, χ t * l2Inner e (vectorField P π (gaugeTransform e g (A t)))
      (vectorField P π (gaugeTransform e g (A t)))) :
    ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
      (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
        (contractionGradient H K T c) (E τ).1.1 (pathForm (E τ).1.2) t).2) →
      let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
      let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
      HasColumnAdjoint hl hE
        (fun t => χ (t - 2 * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
        v (-(T + 2)) (T + 2) c₀ := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hσ hc hσout
  have hΦo : ∀ r t, T + 2 ≤ |t| → Φ (r, t) = π := fun r t ht => (hfar r t (by linarith)).1
  have hΦ'o : ∀ r t, T + 2 ≤ |t| → Φ' (r, t) = 0 := fun r t ht => (hfar r t (by linarith)).2
  have hirr : ∀ {γ : Form M} {k : M → ℍ[ℝ]}, γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      k ∈ gaugeGroup M →
        gaugeTransform e k γ ∈ criticalSet P π ∧ IsIrreducible e (gaugeTransform e k γ) :=
    fun hγ hk => ⟨gaugeTransform_mem_criticalSet P π hk hγ.1, isIrreducible_gaugeTransform hγ.2 hk⟩
  have hrep := fun q => (⟨rep_mem_criticalSet d q, isIrreducible_rep d q⟩ :
    d.rep q ∈ criticalSet P π ∧ IsIrreducible e (d.rep q))
  have hx₁' := Ioo_subset_Icc_self hx₁
  obtain ⟨hmid, -⟩ := mem_Ioo_and_pathValue_eq_neg_one hF hT hσ hc hσout hFe hx hδ hM hπ.1
    hadd (hrep a) (hirr (hrep b) hg) hreg hrest hx₁ hker
  have hz := hirr (hrep z) hA.1
  have hL' := isFlowLine_gaugeTransform hg (hrep b).1.1 hz.1.1 hA.2.1
  have hidx : HasIndexOne P π fun t => gaugeTransform e g (A t) := by
    have h1 := (hasIndexOne_iff_value hδ hadd (hrep b).1 (hrep b).2 hz.1 hz.2 hA.2.1).1 hA.2.2
    exact (hasIndexOne_iff_value hδ hadd (hirr (hrep b) hg).1 (hirr (hrep b) hg).2
      (hirr hz hg).1 (hirr hz hg).2 hL').2
        ((pathValue_gaugeTransform hinv hg (hrep b).1.1 hz.1.1).trans h1)
  obtain ⟨B₀, col₀, v₀, R₁, hB₀, hv₀, hcol₀, hR₁⟩ := exists_exceptionalColumnPiece hF hT hσ hc
    hσout hFe hΦ hΦ' hG hΦo hΦ'o hδ hM hx₁ (hrep a) (hirr (hrep b) hg) hx
    (isRegularPair_contraction hF hσ hc hσout hFe hx (hrep a) (hirr (hrep b) hg) hreg hmid) hker
  obtain ⟨N, -, hN⟩ := exists_norm_slice_le hΦ (R := T + 2) fun r t ht => hΦo r t ht.le
  obtain ⟨N', -, hN'⟩ := exists_norm_slice_le hΦ' (R := T + 2) fun r t ht => hΦ'o r t ht.le
  obtain ⟨c₁, ε, T₀, hc₁, hε, hbd⟩ := exists_bound_columnWindow_after (π := π) hF
    (a := T + 2) (by linarith) (fun t ht => hFe t (by linarith))
    (σ₀ := fun t => Φ (x.1, t)) (σ₀' := fun t => Φ' (x.1, t)) (N := max N N')
    (fun t => ⟨(hN _ hx₁' t).1.trans (le_max_left _ _), (hN' _ hx₁' t).1.trans (le_max_right _ _)⟩)
    hx.1 hB₀ hR₁ hL' (hirr (hrep b) hg).1.1 (hirr hz hg).1.1
    (hπ.2.2 _ (hirr (hrep b) hg).1 _ (hirr hz hg).1 _ hL') hidx
    (injective_hessianEnd_segment hδ (hirr (hrep b) hg))
    (injective_hessianEnd_segment hδ (hirr hz hg))
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hx.2.2.2.2 hε)
    hχ.continuous hχs hpos.ne'
  have hjets := (isNearPieces_of_subseq_decay (σ := -1) (hrep a).1.1 (hirr (hrep b) hg).1.1
    (hirr hz hg).1.1 ⟨hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩ (isEndPath_of_isFlowLine hL')
    (Z := fun τ => pathForm (E τ).1.2)
    (fun τ => by
      obtain ⟨-, B, g₂, -, hB, -, hEB⟩ := (E τ).2
      rw [show pathForm (E τ).1.2 = B from
        funext fun t => funext fun i => funext fun x => hEB t x i]
      exact ⟨hB.2.1, hB.1, hB.2.2.2.1⟩)
    (fun S hS => exists_subseq_velocity_decay hdec hx₁ hl hS)
    fun ε hε => (hnear ε hε).mono fun τ h t i y => by
      rw [neg_one_mul, ← sub_eq_add_neg]; exact h t i y).1
  simp only [neg_one_mul, ← sub_eq_add_neg] at hjets
  refine exists_columnAdjoint_of_pieces hF hT hσ hc hσout hFe hΦ hΦ' hG hΦo hΦ'o hδ hM hx₁ hl
    hx (isSmoothPath_of_isFlowLine hL') hL'.1 hv₀ hcol₀ hjets ?_ (k := 2) (by norm_num)
    hχ hχs ?_ hD ⟨c₁, ε, T₀, hc₁, hε, hbd⟩
  · filter_upwards [eventually_ge_atTop (T + 3)] with τ hτ t ht
    rw [preglue_of_le _ _ _ _ (by linarith [(abs_le.1 ht).2]), sub_add_cancel]
  · filter_upwards [eventually_ge_atTop (|R| + 1)] with τ hτ s hs
    rw [preglue_of_ge _ _ _ _ (by linarith [(abs_le.1 hs).1, le_abs_self R])]
    exact congrArg (fun r => gaugeTransform e g (A r)) (by ring)

end FarTopology.InstantonClosed

end
