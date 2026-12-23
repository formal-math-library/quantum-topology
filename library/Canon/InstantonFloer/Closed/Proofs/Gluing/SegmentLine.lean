/-
The kernels along a contraction at fixed frames, by the values.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.GoodChoice
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientSegment
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentIsolation
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentReadingForm
import Canon.InstantonFloer.Closed.Proofs.Grading.CompositeValue
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterColumn
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearParameterLine

/-!
# Kernels along a contraction at fixed frames

At fixed frames the gradients of a contraction with smooth coefficients are those of two segments
of moving perturbations, so the column of the parameter along a solution decays.  Where a solution
between irreducible critical points is transversely cut out with the parameter, its value is at
least minus one, it has no kernel with the parameter exactly at value minus one and one line
exactly at value zero.  Where the coefficients do not move the column vanishes, so for good data
one line is again value zero.  The value does not change in uniform limits, so limits of points
of the parametrised moduli space of a regular contraction have one line of kernel.

## Main results

* `FarTopology.InstantonClosed.parameterColumn_contraction_mem_sections`: the column decays.
* `FarTopology.InstantonClosed.parameterKernel_contraction_value`: regular pairs by the value.
* `FarTopology.InstantonClosed.mem_Ioo_and_pathValue_eq_neg_one`: no kernel.
* `FarTopology.InstantonClosed.pathValue_nonpos_of_line`: one line is value at most zero.
* `FarTopology.InstantonClosed.line_iff_pathValue_eq_zero`: one line is value zero.
* `FarTopology.InstantonClosed.exists_line_of_tendstoUniformly_segment`: limits have one line.
* `FarTopology.InstantonClosed.good_of_isGoodPath_constantData`: good coefficients are good data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)

variable {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)

include hT hρ hc hρout

variable {r : ℝ} {α β : Form M} {A : ℝ → Form M}
  (hA : IsPathSolution e F (contractionGradient H K T c r) α β A)

include hF hFe hA

/-- **The column of the parameter decays** along a solution, and vanishes where neither the step
nor the coefficients move. -/
theorem parameterColumn_contraction_mem_sections (hα : IsConnection α) (hβ : IsConnection β) :
    parameterColumn e (fun _ => F) (contractionGradient H K T c) r A ∈ sections e ∧
      (r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → (∀ t, deriv (fun s => ρ (s, t)) r = 0) →
        parameterColumn e (fun _ => F) (contractionGradient H K T c) r A = 0) := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, hrest⟩ :=
    exists_twoGradient_contraction H K hT hρ hc hρout
  set η : ℝ → P.Element := fun t => fderiv ℝ Φ (r, t) (1, 0)
  set η' : ℝ → P'.Element := fun t => fderiv ℝ Φ' (r, t) (1, 0)
  have hd : ∀ t, HasDerivAt (fun s => Φ (s, t)) (η t) r := fun t =>
    ((hΦ.differentiable (by simp)) (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have hd' : ∀ t, HasDerivAt (fun s => Φ' (s, t)) (η' t) r := fun t =>
    ((hΦ'.differentiable (by simp)) (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have hη0 : ∀ t, T + 2 ≤ |t| → η t = 0 := fun t ht => (hd t).unique
    ((hasDerivAt_const r π).congr_of_eventuallyEq
      (.of_forall fun s => (hfar s t (by linarith)).1))
  have hη'0 : ∀ t, T + 2 ≤ |t| → η' t = 0 := fun t ht => (hd' t).unique
    ((hasDerivAt_const r (0 : P'.Element)).congr_of_eventuallyEq
      (.of_forall fun s => (hfar s t (by linarith)).2))
  have hηs : ContDiff ℝ ∞ η :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp (by fun_prop)).clm_apply contDiff_const
  have hη's : ContDiff ℝ ∞ η' :=
    ((hΦ'.fderiv_right (m := ∞) (by simp)).comp (by fun_prop)).clm_apply contDiff_const
  have hp : IsBddPairPath e fun t => (0, A t) := by
    simpa using isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2 hα hβ
      isConnection_trivial
  have hcol : parameterColumn e (fun _ => F) (contractionGradient H K T c) r A =
      -fun t => ((0, matForm (cofactorField e (F t)) (P.gradient (η t)
        (matForm ((F t).transition e) (A t)) + matForm (cofactorField e' e) (P'.gradient (η' t)
          (matForm (e.transition e') (matForm ((F t).transition e) (A t)))))) : Pair M) := by
    funext t
    refine congrArg Neg.neg (Prod.ext rfl (funext fun i => funext fun x => HasDerivAt.deriv ?_))
    have hB := isConnection_matForm (F t) e (hA.1 t)
    have h := fun k => (hasDerivAt_gradient_element (hd t) hB k x).fun_add
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun l _ =>
        (hasDerivAt_gradient_element (hd' t) (isConnection_matForm e e' hB) l x).const_smul
          (cofactorField e' e x k l))
    simp only [pathField, pathGradient_eq, hG _ _ _ hB, Pi.add_apply]
    refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
      (h k).const_smul (cofactorField e (F t) x i k)).const_add _).congr_deriv ?_
    simp [matForm]
  rw [hcol]
  refine ⟨(Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.neg_mem _
    ((Set.ext_iff.1 coe_sectionsSubmodule _).2 (twoGradient_column_mem_sections hF
      (by linarith : 0 ≤ T + 2) (fun t ht => hFe t (by linarith)) hηs hη's hη0 hη'0 hA.1 hp))),
    fun hr h0 => ?_⟩
  funext t
  have hz := (hd t).unique (hrest r hr t (h0 t)).1
  have hz' := (hd' t).unique (hrest r hr t (h0 t)).2
  refine Prod.ext (by simp) (funext fun i => funext fun x => ?_)
  simp [hz, hz', matForm, PerturbationFamily.gradient,
    show ((0 : P.Element).1 : ℕ → ℝ) = 0 from rfl,
    show ((0 : P'.Element).1 : ℕ → ℝ) = 0 from rfl]

variable {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)

include hδ hM hπ hadd hα hβ

/-- **Regular pairs by the value**: at a solution between irreducible critical points that is
transversely cut out with the parameter the value is at least minus one, there is no kernel with
the parameter exactly at value minus one and one line exactly at value zero. -/
theorem parameterKernel_contraction_value (hreg : IsRegularPair H K T c (fun _ => F) (r, A)) :
    -1 ≤ pathValue P π f α β ∧
      ((∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u = 0 →
            τ = 0 ∧ u = 0) ↔ pathValue P π f α β = -1) ∧
      ((∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ₀ v₀ = 0 ∧
          ∀ τ, ∀ u ∈ sections e,
            parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u = 0 →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔ pathValue P π f α β = 0) := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction H K hT hρ hc hρout
  obtain ⟨hcol, -⟩ :=
    parameterColumn_contraction_mem_sections hF hT hρ hc hρout hFe hA hα.1.1 hβ.1.1
  have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (p : X),
      ContDiff ℝ ∞ Ψ → (∀ t, T + 1 < |t| → Ψ (r, t) = p) →
        ∀ j, IsBddSmooth j fun t => Ψ (r, t) := fun {X} _ _ Ψ p hΨ hp j => by
    simpa using isBddSmooth_add_of_support p ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      (r, t))).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hp t (by linarith))) j
  have heq : ∀ τ u,
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u =
        fun t => pathLinearization e F (contractionGradient H K T c r) A u t +
          τ • parameterColumn e (fun _ => F) (contractionGradient H K T c) r A t := fun τ u => by
    rw [parametrisedLinearization_eq_add_column]
    rfl
  have h := parameterKernel_twoGradient_value hF (by linarith : 0 ≤ T + 2)
    (fun t ht => hFe t (by linarith)) (hG r) (hslice Φ π hΦ fun t ht => (hfar r t ht).1)
    (hslice Φ' 0 hΦ' fun t ht => (hfar r t ht).2) (fun t ht => (hfar r t (by linarith)).1)
    (fun t ht => (hfar r t (by linarith)).2) hδ hα hβ hA hM hπ hadd hcol fun w hw => by
      obtain ⟨τ, u, hu, h⟩ := hreg w hw
      exact ⟨τ, u, hu, fun t => by rw [← h t]; exact congrArg Prod.snd (congrFun (heq τ u) t).symm⟩
  simpa only [heq, funext_iff, Pi.zero_apply] using h

variable (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  (hr : r ∈ Ioo (0 : ℝ) 1)

omit [ConnectedSpace M] hT hδ hM hπ hadd in
include hreg in
/-- Between `1/4` and `3/4` the pairs are regular. -/
theorem isRegularPair_contraction (hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    IsRegularPair H K T c (fun _ => F) (r, A) := by
  obtain ⟨N, hN⟩ := (HasCompactSupport.intro (isCompact_Icc (a := -(T + 1)) (b := T + 1))
    fun t ht => hρout r t (le_of_lt (lt_of_not_ge fun h => ht (abs_le.1 h)))
      : HasCompactSupport fun t => ρ (r, t)).exists_bound_of_continuous
        (hρ.continuous.comp (by fun_prop))
  exact hreg r hmid α hα.1 β hβ.1 A hA ⟨0, isIrreducible_of_contraction_start
    (F := fun _ => F) hF hFe (fun t => funext (hc r t)) hN hα.1.1 hβ.1.1 hα.2 hA 0⟩

omit hδ hM hπ hadd in
include hrest hr in
/-- Outside, the parameter does not move the equation and alone is in the kernel. -/
theorem parametrisedLinearization_eq_of_notMem (hmid : r ∉ Ioo (1 / 4 : ℝ) (3 / 4)) (τ : ℝ)
    (u : PairPath M) :
    parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u =
      pathLinearization e F (contractionGradient H K T c r) A u := by
  obtain ⟨-, hzero⟩ :=
    parameterColumn_contraction_mem_sections hF hT hρ hc hρout hFe hA hα.1.1 hβ.1.1
  rw [parametrisedLinearization_eq_add_column, hzero hmid (hrest r hr hmid), smul_zero, add_zero]

include hreg hrest hr

/-- **No kernel with the parameter is only between `1/4` and `3/4`, at value minus one.** -/
theorem mem_Ioo_and_pathValue_eq_neg_one (hker : ∀ τ, ∀ u ∈ sections e,
    parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u = 0 →
      τ = 0 ∧ u = 0) :
    r ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ pathValue P π f α β = -1 := by
  by_cases hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · exact ⟨hmid, (parameterKernel_contraction_value hF hT hρ hc hρout hFe hA hδ hM hπ hadd hα hβ
      (isRegularPair_contraction hF hρ hc hρout hFe hA hα hβ hreg hmid)).2.1.1 hker⟩
  refine absurd (hker 1 0 ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)) ?_).1
    one_ne_zero
  rw [parametrisedLinearization_eq_of_notMem hF hT hρ hc hρout hFe hA hα hβ hrest hr hmid,
    pathLinearization_zero]

/-- **One line of kernel in the parameter gives value at most zero.** -/
theorem pathValue_nonpos_of_line
    (hline : ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ₀ v₀ = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) :
    pathValue P π f α β ≤ 0 := by
  by_cases hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · exact ((parameterKernel_contraction_value hF hT hρ hc hρout hFe hA hδ hM hπ hadd hα hβ
      (isRegularPair_contraction hF hρ hc hρout hFe hA hα hβ hreg hmid)).2.2.1 hline).le
  obtain ⟨τ₀, v₀, hv₀, hne, hz, hl⟩ := hline
  have heq := parametrisedLinearization_eq_of_notMem hF hT hρ hc hρout hFe hA hα hβ hrest hr hmid
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction H K hT hρ hc hρout
  refine twoGradient_value_nonpos_of_kernel_eq_zero (hG r) hF (by linarith : 0 ≤ T + 2)
    (fun t ht => hFe t (by linarith)) (fun j => ?_) (fun j => ?_)
    (fun t ht => (hfar r t (by linarith)).1) (fun t ht => (hfar r t (by linarith)).2) hδ hα hβ
    hA hM hπ hadd fun u hu hu0 => ?_
  · simpa using isBddSmooth_add_of_support π ((hΦ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      (r, t))).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hfar r t (by linarith)).1) j
  · exact (congrArg (IsBddSmooth j) (funext fun t => zero_add (Φ' (r, t)))).mp
      (isBddSmooth_add_of_support 0 (hΦ'.comp (by fun_prop)) (a := T + 2)
        (fun t ht => (hfar r t (by linarith)).2) j)
  obtain ⟨s, hs, hv0⟩ := hl 1 0 ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _))
    ((heq 1 0).trans (pathLinearization_zero F _ A))
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  obtain ⟨s', hs', rfl⟩ := hl 0 u hu ((heq 0 u).trans hu0)
  rcases (smul_eq_zero.1 hv0.symm).resolve_left hs0 with rfl
  exact smul_zero _

/-- **One line of kernel in the parameter and the path is value zero**, where outside a value at
most zero is zero and leaves no kernel in the path. -/
theorem line_iff_pathValue_eq_zero
    (hgood : r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → pathValue P π f α β ≤ 0 →
      pathValue P π f α β = 0 ∧ ∀ u ∈ sections e,
        pathLinearization e F (contractionGradient H K T c r) A u = 0 → u = 0) :
    (∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ₀ v₀ = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔ pathValue P π f α β = 0 := by
  by_cases hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · exact (parameterKernel_contraction_value hF hT hρ hc hρout hFe hA hδ hM hπ hadd hα hβ
      (isRegularPair_contraction hF hρ hc hρout hFe hA hα hβ hreg hmid)).2.2
  refine ⟨fun h => (hgood hmid
    (pathValue_nonpos_of_line hF hT hρ hc hρout hFe hA hδ hM hπ hadd hα hβ hreg hrest hr h)).1,
    fun h0 => ?_⟩
  have heq := parametrisedLinearization_eq_of_notMem hF hT hρ hc hρout hFe hA hα hβ hrest hr hmid
  refine ⟨1, 0, (Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _),
    .inl one_ne_zero, (heq 1 0).trans (pathLinearization_zero F _ A),
    fun τ u hu hz => ⟨τ, by simp, ?_⟩⟩
  rw [smul_zero]
  exact (hgood hmid h0.le).2 u hu ((heq τ u).symm.trans hz)

omit hA hr hα hβ

/-- **Limits of the parametrised moduli space have one line of kernel.** -/
theorem exists_line_of_tendstoUniformly_segment {d : OrientationData P π}
    {a z : IrreducibleCriticalClass P π}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
          B →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
            pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e F (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep z)) L →
      ∀ v : ℕ → parametrisedModuli H K T c (fun _ => F) d a z,
        (∀ j w i, TendstoUniformly
          (fun n (q : ℝ × M) => e.iteratedDeriv w
            (formVelocity^[j] (fun t i x => (v n).1.2 (t, x) i) q.1 i) q.2)
          (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) →
        ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r L τ₀ v₀ = 0 ∧
          ∀ τ, ∀ u ∈ sections e,
            parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r L τ u = 0 →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀ := by
  intro r hr g hg L hL v hv
  refine exists_line_of_tendstoUniformly (f := f) (N := 0) (fun r hr g hg B hB => ?_) hr hg hL v hv
  have hz := rep_mem_criticalSet d z
  rw [(line_iff_pathValue_eq_zero hF hT hρ hc hρout hFe hB hδ hM hπ hadd
      ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hg hz,
        isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩ hreg hrest hr
      fun hmid => hgood r hr hmid g hg B hB),
    pathValue, hinv g hg _ hz.1]

omit hreg hrest hF hT hρ hρout hFe hδ hM hπ hadd [ConnectedSpace M] [T2Space M]
  [CompactSpace M] in
/-- Good coefficients are good data of the contraction of constant data. -/
theorem good_of_isGoodPath_constantData {C : Homotopy P π P π} (hC : ∀ t, C.coeff t = 0) {r : ℝ}
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ (r, t))) :
    ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π, IsIrreducible e q →
      ∀ B, IsPathSolution e F (contractionGradient C C T c r) p q B → pathValue P π f p q ≤ 0 →
        pathValue P π f p q = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient C C T c r) B u = 0 → u = 0 := by
  have h := hgood.congr_gradient (G' := contractionGradient C C T c r)
    fun t B hB => (contractionGradient_constantData hC (hc r t) hB).symm
  exact fun p hp hpi q hq hqi B hB hle => by
    have h0 := le_antisymm hle (h.nonneg p hp q hq B hB)
    exact ⟨h0, h.rigid p hp hpi q hq hqi B hB h0⟩

end FarTopology.InstantonClosed

end
