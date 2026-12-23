/-
The half-lines of the moduli spaces of index one at broken solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearIndexOne

/-!
# Glued half-lines

Small decaying sections which correct the spliced paths of a broken solution to solutions give,
far out, one line of kernel, since the values of the two pieces add up to one.  So their
transforms to the temporal gauge are points of the moduli space of index one.

* `FarTopology.InstantonClosed.IsGluedCorrection`: such sections.
* `FarTopology.InstantonClosed.IsGluedHalfLine`: the sections with the points they give.
* `FarTopology.InstantonClosed.exists_kernelLine_glued_before`,
  `FarTopology.InstantonClosed.exists_kernelLine_glued_after`: the line of kernel.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

/-- The sections `v T`, `T₁ ≤ T`, correct the paths `S T` to solutions of the data; they, their
derivatives and their differences are at most `ρ T`, which tends to zero, with a weight on the
time components, and their forms decay at the rate `δ` uniformly in `T`. -/
structure IsGluedCorrection (H : Homotopy P π P' π') (S : ℝ → ℝ → Form M) (δ T₁ : ℝ) (ρ : ℝ → ℝ)
    (v : ℝ → PairPath M) : Prop where
  /-- The rate is positive. -/
  pos : 0 < δ
  /-- The bound tends to zero. -/
  tendsto : Tendsto ρ atTop (𝓝 0)
  /-- The bound is bounded from `T₁` on. -/
  bounded : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K
  /-- The corrections are decaying sections solving the equation. -/
  equation : ∀ T, T₁ ≤ T → v T ∈ sections e ∧ ∀ t i x,
    deriv (fun s => S T s i x) t - pathField e H.frame H.baseGradient t (S T t) i x +
      (H.linearizedOperator (S T) (v T) t).2 i x -
      (pathRemainder e H.frame H.baseGradient t (S T t) (v T t)).2 i x = 0
  /-- The bounds. -/
  bound : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
      ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T
  /-- The speeds. -/
  speed : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
    ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
        ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
      ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|
  /-- The forms decay in both directions. -/
  decay : ∃ R, ∀ T, T₁ ≤ T → ∀ t i x, ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
    ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R * Real.exp (-δ * |t|)

/-- The points `E T` are the transforms to the temporal gauge, by `u T`, of the paths `S T`
corrected by `v T`, where these have one line of kernel, and they are uniformly near `S T`. -/
structure IsGluedHalfLine (S : ℝ → ℝ → Form M) (δ T₁ : ℝ) (ρ : ℝ → ℝ) (v : ℝ → PairPath M)
    (E : ℝ → moduliSpace H d d' a c) (u : ℝ → ℝ → M → ℍ[ℝ]) : Prop
    extends IsGluedCorrection H S δ T₁ ρ v where
  /-- One line of kernel at the corrected paths. -/
  kernel : ∀ T, T₁ ≤ T → ∃ k ∈ sections e, k ≠ 0 ∧
    H.linearizedOperator (fun t => S T t + (v T t).2) k +
      timeBracket (fun t => (v T t).1) k = 0 ∧
    ∀ w ∈ sections e, H.linearizedOperator (fun t => S T t + (v T t).2) w +
      timeBracket (fun t => (v T t).1) w = 0 → ∃ r : ℝ, w = r • k
  /-- The gauges solve the equation of the time components from one in the past. -/
  gauge : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
    IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
    (∀ t x, HasDerivAt (fun r => u T r x) (-(v T t).1 x * u T t x) t) ∧
    (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
    ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0)
  /-- The points are the transforms. -/
  eq : ∀ T, T₁ ≤ T → ∀ t x i,
    (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (S T t + (v T t).2) i x
  /-- The points depend continuously on the length. -/
  continuous : ContinuousOn E (Ici T₁)
  /-- The points are uniformly near the paths. -/
  near : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖(E T).1 (t, x) i - S T t i x‖ ≤ ε

/-- A correction is one from every later length on. -/
theorem IsGluedCorrection.mono {S : ℝ → ℝ → Form M} {δ T₁ T₂ : ℝ} {ρ : ℝ → ℝ} {v : ℝ → PairPath M}
    (h : IsGluedCorrection H S δ T₁ ρ v) (hT : T₁ ≤ T₂) : IsGluedCorrection H S δ T₂ ρ v where
  pos := h.pos
  tendsto := h.tendsto
  bounded := h.bounded.imp fun _ hK T hT' => hK T (hT.trans hT')
  equation T hT' := h.equation T (hT.trans hT')
  bound T hT' := h.bound T (hT.trans hT')
  speed T hT' := h.speed T (hT.trans hT')
  decay := h.decay.imp fun _ hR T hT' => hR T (hT.trans hT')

variable [CompactSpace M] [T2Space M] {f f' : Form M → ℝ}

/-- **One line of kernel at corrections before**, far out. -/
theorem exists_kernelLine_glued_before (hpot : IsFlowPotentialPair H f f')
    (p : brokenBefore H d d' a c)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    {δ T₁ : ℝ} {ρ : ℝ → ℝ} {v : ℝ → PairPath M}
    (hv : IsGluedCorrection H (fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) δ T₁ ρ v) :
    ∃ T₂, T₁ ≤ T₂ ∧ ∀ T, T₂ ≤ T → ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) + (v T t).2) k +
        timeBracket (fun t => (v T t).1) k = 0 ∧
      ∀ w ∈ sections e, H.linearizedOperator (fun t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) + (v T t).2) w +
        timeBracket (fun t => (v T t).1) w = 0 → ∃ r : ℝ, w = r • k := by
  obtain ⟨-, ⟨⟨A', k₁⟩, hk₁, hA'⟩⟩ := p.2
  have hb := rep_mem_criticalSet d p.1.1
  have hc := rep_mem_criticalSet d' c
  have hη := gaugeTransform_mem_criticalSet P π hA.1 hb
  have hkc := gaugeTransform_mem_criticalSet P' π' hk₁.1 hc
  obtain rfl : A' = p.1.2.2 := hA'
  have hL₂ := homotopy_isFlowLine_gaugeTransform H hA.1 hb.1 hkc.1 hk₁.2.1
  have hirr := isIrreducible_gaugeTransform (isIrreducible_rep d' c) hk₁.1
  have hzero := (hpot.kernel_eq_zero_iff _ hη (isIrreducible_gaugeTransform (isIrreducible_rep d _)
    hA.1) _ (gaugeTransform_mem_criticalSet P' π' hA.1 hkc)
    (isIrreducible_gaugeTransform hirr hA.1) _ hL₂).1
      (kernel_gaugeTransform_eq_zero H hA.1 hk₁.2.1.1 hk₁.2.2)
  have hg₀ := mul_mem_gaugeGroup hk₁.1 hA.1
  rw [← gaugeTransform_mul e' hk₁.1 hA.1] at hL₂ hzero
  have hend := isEndPath_leftPreglue H hA.2.1 hL₂ (isConnection_rep d a)
    (isConnection_gaugeTransform e' hg₀ hc.1) hη.1
  have hone : f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' (fun x => k₁ x * h x) (d'.rep c))) = 1 := by
    have h₁ := hpot.indexOneTrajectories_value d hA
    have h₂ := hpot.invariant' _ hg₀ _ hc.1
    dsimp only at h₁ h₂ hzero
    linarith
  obtain ⟨-, P₀, L₀, -, -, hP, -, hsz, -, -⟩ := exists_splicedFamily_before p hA
  obtain ⟨ρ₀, hρ₀, hker⟩ := exists_radius_kernelLine H (hpot.isIndexOneSolution_rep_iff d d' a c)
    (isConnection_rep d a) (rep_mem_criticalSet d' c) hg₀ hone hv.pos L₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hv.tendsto.eventually (eventually_le_nhds hρ₀))
  refine ⟨max T₁ T₀, le_max_left _ _, fun T hT => ?_⟩
  have hT' : T₁ ≤ T := (le_max_left _ _).trans hT
  exact hker _ (hend T).1 (hend T).2.1 (hend T).2.2.1 (hend T).2.2.2
    (fun t i x => hP T t i x ▸ hsz T t i x) _ (hv.equation T hT').1 _
    (hT₀ T ((le_max_right _ _).trans hT)) (fun t x => ⟨(hv.bound T hT' t x).1, fun i =>
      ⟨((hv.bound T hT' t x).2 i).1, ((hv.bound T hT' t x).2 i).2.1⟩⟩) (hv.equation T hT').2

/-- **One line of kernel at corrections after**, far out. -/
theorem exists_kernelLine_glued_after (hpot : IsFlowPotentialPair H f f')
    (p : brokenAfter H d d' a c)
    {A : ℝ → Form M} {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1)
    {δ T₁ : ℝ} {ρ : ℝ → ℝ} {v : ℝ → PairPath M}
    (hv : IsGluedCorrection H (fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) δ T₁ ρ v) :
    ∃ T₂, T₁ ≤ T₂ ∧ ∀ T, T₂ ≤ T → ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T) + (v T t).2) k +
        timeBracket (fun t => (v T t).1) k = 0 ∧
      ∀ w ∈ sections e, H.linearizedOperator
        (fun t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) T (t - T) + (v T t).2) w +
        timeBracket (fun t => (v T t).1) w = 0 → ∃ r : ℝ, w = r • k := by
  have hb := rep_mem_criticalSet d' p.1.1
  have hc := rep_mem_criticalSet d' c
  have hη := gaugeTransform_mem_criticalSet P' π' hk₀.1 hb
  have hhc := gaugeTransform_mem_criticalSet P' π' hA.1 hc
  have hA₂ := isFlowLine_gaugeTransform hk₀.1 hb.1 hhc.1 hA.2.1
  have hg₀ := mul_mem_gaugeGroup hA.1 hk₀.1
  rw [← gaugeTransform_mul e' hA.1 hk₀.1] at hA₂
  have hend := isEndPath_rightPreglue H hk₀.2.1 hA₂ (isConnection_rep d a)
    (isConnection_gaugeTransform e' hg₀ hc.1) hη.1
  have hone : f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' (fun x => h x * k₀ x) (d'.rep c))) = 1 := by
    have h₁ := hpot.indexOneTrajectories_value' d' hA
    have h₂ := hpot.indexZeroSolutions_value d d' hk₀
    rw [gaugeTransform_mul e' hA.1 hk₀.1,
      perturbedChernSimons_gaugeTransform P' π' hhc.1 hk₀.1]
    rw [perturbedChernSimons_gaugeTransform P' π' hb.1 hk₀.1] at h₂
    have h₃ := hpot.invariant' _ hk₀.1 _ hb.1
    have h₄ := hpot.invariant' _ hA.1 _ hc.1
    dsimp only at h₁ h₂ h₃ h₄ ⊢
    linarith
  obtain ⟨-, P₀, L₀, -, -, hP, -, hsz, -, -⟩ := exists_splicedFamily_after p hA hk₀
  obtain ⟨ρ₀, hρ₀, hker⟩ := exists_radius_kernelLine H (hpot.isIndexOneSolution_rep_iff d d' a c)
    (isConnection_rep d a) (rep_mem_criticalSet d' c) hg₀ hone hv.pos L₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hv.tendsto.eventually (eventually_le_nhds hρ₀))
  refine ⟨max T₁ T₀, le_max_left _ _, fun T hT => ?_⟩
  have hT' : T₁ ≤ T := (le_max_left _ _).trans hT
  exact hker _ (hend T).1 (hend T).2.1 (hend T).2.2.1 (hend T).2.2.2
    (fun t i x => hP T t i x ▸ hsz T t i x) _ (hv.equation T hT').1 _
    (hT₀ T ((le_max_right _ _).trans hT)) (fun t x => ⟨(hv.bound T hT' t x).1, fun i =>
      ⟨((hv.bound T hT' t x).2 i).1, ((hv.bound T hT' t x).2 i).2.1⟩⟩) (hv.equation T hT').2

end FarTopology.InstantonClosed

end
