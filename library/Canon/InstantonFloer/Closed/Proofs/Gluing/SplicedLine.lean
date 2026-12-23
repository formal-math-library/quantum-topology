/-
One line of kernel at sections near broken exceptional solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentNearLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPathGauge

/-!
# One line of kernel at sections near broken exceptional solutions

Let small sections solve the equations of parameters tending to an inner one near paths of bounded
size with common ends.  If the solutions uniformly near the paths have one line of kernel with
the parameter, so do the paths corrected by the sections from some length on.  Along a regular
contraction a path which is spliced from a trajectory of index one and an exceptional solution,
of value minus one, in either order has ends of value zero, so this applies to it.

## Main results

* `FarTopology.InstantonClosed.exists_line_of_sections`: sections near paths of bounded size.
* `FarTopology.InstantonClosed.exists_splicedLine_before`,
  `FarTopology.InstantonClosed.exists_splicedLine_after`: sections near spliced paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o} {F : ℝ → OrientedFrame o} {δ τ₁ r₀ : ℝ} {ρ l : ℝ → ℝ}
  {v : ℝ → PairPath M}

/-- **Sections near paths of bounded size keep one line of kernel**: where the solutions uniformly
near the paths have one line with the parameter, small sections over them which solve the
equations at parameters tending to an inner one have one from some length on. -/
theorem exists_line_of_sections {G : ℝ → ℝ → Form M → Form M}
    (hG : ∀ g ∈ gaugeGroup M, ∀ r t B, IsConnection B →
      G r t (gaugeTransform e g B) = fun a x => star (g x) * G r t B a x * g x)
    {R : ℝ} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    (hFe : ∀ t, R ≤ |t| → F t = e) {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    {S : ℝ → ℝ → Form M} (hS : ∀ τ, IsEndPath e α β (S τ)) {Ha : ℝ}
    (hSb : ∀ τ t i x, ‖S τ t i x‖ ≤ Ha)
    (hline : ∃ ρ₁ > 0, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ A : ℝ → Form M,
      IsExpSmall e (Ici 0) (fun t => (0, A t - β)) → ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (G r) α (gaugeTransform e g β) B →
      (∀ t i x, ‖B t i x - A t i x‖ ≤ ρ₁) →
      ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧ (μ ≠ 0 ∨ k ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) G r B μ k = 0 ∧
        ∀ ν, ∀ w ∈ sections e, parametrisedLinearization e (fun _ => F) G r B ν w = 0 →
          ∃ s : ℝ, ν = s * μ ∧ w = s • k)
    (hδ : 0 < δ) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hl : ∀ τ, τ₁ ≤ τ → |l τ - r₀| ≤ ρ τ)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i x, deriv (fun s => S τ s i x) t -
        pathField e F (G (l τ)) t (S τ t) i x +
      (pathLinearization e F (G (l τ)) (S τ) (v τ) t).2 i x -
        (pathRemainder e F (G (l τ)) t (S τ t) (v τ t)).2 i x = 0)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t x, ‖(v τ t).1 x‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 x‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i x‖ ≤ ρ τ) :
    ∃ τ₂, τ₁ ≤ τ₂ ∧ ∀ τ, τ₂ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧
      (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (G (l τ)) (fun t => S τ t + (v τ t).2) k +
          timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) G (l τ) (fun t => S τ t + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (G (l τ)) (fun t => S τ t + (v τ t).2) w +
            timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) G (l τ) (fun t => S τ t + (v τ t).2) = 0 →
        ∃ s : ℝ, ν = s * μ ∧ w = s • k := by
  obtain ⟨ρ₁, hρ₁, hline⟩ := hline
  obtain ⟨ρ₀, hρ₀, hnear⟩ :=
    exists_radius_parameterLine hG hF hFe hα hβ hδ hρ₁ Ha
  have hl₀ : Tendsto l atTop (𝓝 r₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop τ₁).mono fun τ hτ => hl τ hτ) hρ)
  obtain ⟨τ₂, hτ₂⟩ := eventually_atTop.1 ((hl₀.eventually (isOpen_Ioo.mem_nhds hr₀)).and
    (hρ.eventually (Iic_mem_nhds hρ₀)))
  refine ⟨max τ₁ τ₂, le_max_left _ _, fun τ hτ => ?_⟩
  obtain ⟨h₁, h₂⟩ := And.intro ((le_max_left _ _).trans hτ) ((le_max_right _ _).trans hτ)
  obtain ⟨hA, hAs, hAα, hAβ⟩ := hS τ
  exact hnear (S τ) hA hAs hAα hAβ (hSb τ) (l τ) (v τ) (hsol τ h₁).1 (ρ τ) (hτ₂ τ h₂).2
    (hv τ h₁) (hsol τ h₁).2 (hline (l τ) (hτ₂ τ h₂).1 (S τ) hAβ)

variable [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  (hT : 1 ≤ T) {ρc : ℝ × ℝ → P.Element} (hρc : ContDiff ℝ ∞ ρc)
  (hc : ∀ r t i, c r t i = (ρc (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρc (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {δ' : ℝ} (hδ' : IsShift P π δ')
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ' (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρc (s, t)) r = 0)
  {d : OrientationData P π} {a b z : IrreducibleCriticalClass P π}
  (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
        B →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)

include hF hT hρc hc hρout hFe hδ' hM hπ hadd hinv hreg hrest hgood

/-- Sections near paths of bounded size with ends of value zero keep one line of kernel. -/
private theorem exists_line_of_value_zero {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M)
    (hval : pathValue P π f (d.rep a) (gaugeTransform e g₀ (d.rep z)) = 0)
    {S : ℝ → ℝ → Form M}
    (hS : ∀ τ, IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep z)) (S τ)) {Ha : ℝ}
    (hSb : ∀ τ t i x, ‖S τ t i x‖ ≤ Ha) (hδ : 0 < δ) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hl : ∀ τ, τ₁ ≤ τ → |l τ - r₀| ≤ ρ τ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i x, deriv (fun s => S τ s i x) t -
        pathField e F (contractionGradient H K T c (l τ)) t (S τ t) i x +
      (pathLinearization e F (contractionGradient H K T c (l τ)) (S τ) (v τ) t).2 i x -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t (S τ t) (v τ t)).2 i x = 0)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t x, ‖(v τ t).1 x‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 x‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i x‖ ≤ ρ τ) :
    ∃ τ₂, τ₁ ≤ τ₂ ∧ ∀ τ, τ₂ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧
      (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => S τ t + (v τ t).2) k + timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => S τ t + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => S τ t + (v τ t).2) w + timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => S τ t + (v τ t).2) = 0 → ∃ s : ℝ, ν = s * μ ∧ w = s • k := by
  have hz := rep_mem_criticalSet d z
  exact exists_line_of_sections
    (fun g hg r t B hB => contractionGradient_gaugeTransform H K T c hg r t hB) hF hFe
    (isConnection_rep d a) (isConnection_gaugeTransform e hg₀ (isConnection_rep d z)) hS hSb
    (exists_radius_line_of_value hF hT hρc hc hρout hFe hδ' hM hπ hadd hreg hrest
      (fun r hr hmid g hg B hB hle => by
        rw [← gaugeTransform_mul e hg₀ hg] at hB hle ⊢
        exact hgood r hr hmid _ (mul_mem_gaugeGroup hg₀ hg) B hB hle)
      hinv ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hg₀ hz,
        isIrreducible_gaugeTransform (isIrreducible_rep d z) hg₀⟩ hval)
    hδ hr₀ hl hρ hsol hv

variable {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M} {h g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
  (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)

include hg hx₁

/-- **One line near a trajectory spliced before an exceptional solution**, for small sections
solving the equations at parameters tending to that of the solution. -/
theorem exists_splicedLine_before
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    (hexc : pathValue P π f (d.rep b) (gaugeTransform e g (d.rep z)) = -1)
    (hA : (A, h) ∈ indexOneTrajectories d a b) (hδ : 0 < δ)
    (hl : ∀ τ, τ₁ ≤ τ → |l τ - x.1| ≤ ρ τ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i y,
      deriv (fun s => preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (s + τ) i y) t -
        pathField e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) i y +
        (pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) (v τ) t).2 i y -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) (v τ t)).2 i y = 0)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i y‖ ≤ ρ τ ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ ρ τ) :
    ∃ τ₂, τ₁ ≤ τ₂ ∧ ∀ τ, τ₂ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧
      (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) k +
          timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => preglue (gaugeTransform e h (d.rep b)) A
                (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) w +
            timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => preglue (gaugeTransform e h (d.rep b)) A
                (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) = 0 →
          ∃ s : ℝ, ν = s * μ ∧ w = s • k := by
  have hb := rep_mem_criticalSet d b
  have hz := rep_mem_criticalSet d z
  have hq := isConnection_gaugeTransform e hg hz.1
  have hx' := isPathSolution_gaugeTransform hF hFe hA.1
    (fun t B hB => contractionGradient_gaugeTransform H K T c hA.1 x.1 t hB) hb.1 hq hx
  have htraj : pathValue P π f (d.rep a) (gaugeTransform e h (d.rep b)) = 1 :=
    (hasIndexOne_iff_value hδ' hadd (rep_mem_criticalSet d a) (isIrreducible_rep d a)
      (gaugeTransform_mem_criticalSet P π hA.1 hb)
      (isIrreducible_gaugeTransform (isIrreducible_rep d b) hA.1) hA.2.1).1 hA.2.2
  have hexc' := (pathValue_gaugeTransform (P := P) (π := π) hinv hA.1 hb.1 hq).trans hexc
  rw [← gaugeTransform_mul e hg hA.1] at hx' hexc'
  have hη := isConnection_gaugeTransform e hA.1 hb.1
  have hg₀ := mul_mem_gaugeGroup hg hA.1
  have hend := isConnection_gaugeTransform e hg₀ hz.1
  obtain ⟨-, L₀, -, -, hsz, -, -⟩ := exists_splicedFamily (e := e) (isConnection_rep d a) hη hη
    hend hη (isEndPath_of_isFlowLine hA.2.1) (L' := fun r => gaugeTransform (F r) h (x.2 r))
    ⟨hx'.1, hx'.2.1, hx'.2.2.2.1, hx'.2.2.2.2⟩ 1
  simp only [one_mul] at hsz
  refine exists_line_of_value_zero hF hT hρc hc hρout hFe hδ' hM hπ hadd hinv hreg hrest hgood
    hg₀ ?_ (fun τ => (isEndPath_preglue (isConnection_rep d a) hend hη hA.2.1.1 hA.2.1.2.1 hx'.1
      hx'.2.1 hA.2.1.2.2.2.1 hx'.2.2.2.2 τ).comp_add_time (isConnection_rep d a) hend τ)
    hsz hδ hx₁ hl hρ hsol
    fun τ hτ t y => ⟨(hv τ hτ t y).1, fun i => ⟨((hv τ hτ t y).2 i).1, ((hv τ hτ t y).2 i).2.1⟩⟩
  unfold pathValue at htraj hexc' ⊢
  linarith

/-- **One line near an exceptional solution spliced before a trajectory**, for small sections
solving the equations at parameters tending to that of the solution. -/
theorem exists_splicedLine_after
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hexc : pathValue P π f (d.rep a) (gaugeTransform e g (d.rep b)) = -1)
    (hA : (A, h) ∈ indexOneTrajectories d b z) (hδ : 0 < δ)
    (hl : ∀ τ, τ₁ ≤ τ → |l τ - x.1| ≤ ρ τ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i y,
      deriv (fun s => preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (s - τ) i y) t -
        pathField e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) i y +
        (pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) (v τ) t).2 i y -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) (v τ t)).2 i y = 0)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i y‖ ≤ ρ τ ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ ρ τ) :
    ∃ τ₂, τ₁ ≤ τ₂ ∧ ∀ τ, τ₂ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧
      (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) k +
          timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
                (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) w +
            timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
                (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) = 0 →
          ∃ s : ℝ, ν = s * μ ∧ w = s • k := by
  have hb := rep_mem_criticalSet d b
  have hz := rep_mem_criticalSet d z
  have hq := isConnection_gaugeTransform e hA.1 hz.1
  have hA₂ := isFlowLine_gaugeTransform hg hb.1 hq hA.2.1
  have htraj : pathValue P π f (d.rep b) (gaugeTransform e h (d.rep z)) = 1 :=
    (hasIndexOne_iff_value hδ' hadd hb (isIrreducible_rep d b)
      (gaugeTransform_mem_criticalSet P π hA.1 hz)
      (isIrreducible_gaugeTransform (isIrreducible_rep d z) hA.1) hA.2.1).1 hA.2.2
  have htraj' := (pathValue_gaugeTransform (P := P) (π := π) hinv hg hb.1 hq).trans htraj
  rw [← gaugeTransform_mul e hA.1 hg] at hA₂ htraj'
  have hη := isConnection_gaugeTransform e hg hb.1
  have hg₀ := mul_mem_gaugeGroup hA.1 hg
  have hend := isConnection_gaugeTransform e hg₀ hz.1
  obtain ⟨-, L₀, -, -, hsz, -, -⟩ := exists_splicedFamily (e := e) (isConnection_rep d a) hη hη
    hend hη (L := x.2) ⟨hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
    (L' := fun r => gaugeTransform e g (A r)) (isEndPath_of_isFlowLine hA₂) (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hsz
  refine exists_line_of_value_zero hF hT hρc hc hρout hFe hδ' hM hπ hadd hinv hreg hrest hgood
    hg₀ ?_ (fun τ => (isEndPath_preglue (isConnection_rep d a) hend hη hx.1 hx.2.1 hA₂.1 hA₂.2.1
      hx.2.2.2.1 hA₂.2.2.2.2 τ).comp_add_time (isConnection_rep d a) hend (-τ))
    hsz hδ hx₁ hl hρ hsol
    fun τ hτ t y => ⟨(hv τ hτ t y).1, fun i => ⟨((hv τ hτ t y).2 i).1, ((hv τ hτ t y).2 i).2.1⟩⟩
  unfold pathValue at htraj' hexc ⊢
  linarith

end FarTopology.InstantonClosed

end
