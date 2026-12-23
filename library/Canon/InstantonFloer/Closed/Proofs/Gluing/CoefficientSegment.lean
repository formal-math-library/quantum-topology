/-
The two ends of a contraction count the same up to homotopy, and regular segments of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Naturality.PointFraming
import Canon.InstantonFloer.Closed.Proofs.Naturality.RotatedClasses
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CompositeEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionSequences
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCongr

/-!
# Segments of coefficients

A contraction that does not move near the two ends of its parameter has as ends of its moduli
spaces the rigid solutions of the two ends and exceptional solutions broken against trajectories.
Along the half-lines of the rigid solutions the increasing parameter has their signs.  So, given
curves with readings, the broken half-lines and the compactness, the two ends count the same up to
homotopy.  With constant data in place of interpolating data and their reverse the gradients are
those of the perturbation plus coefficients, and regular coefficients join any two paths of them.

* `FarTopology.InstantonClosed.exists_isRigidSign`: a rigid solution has one sign.
* `FarTopology.InstantonClosed.exists_homotopy_rigidMap_contraction`: the homotopy between the two
  ends of a contraction.
* `FarTopology.InstantonClosed.exists_coefficientSegment`: regular coefficients joining two paths.
* `FarTopology.InstantonClosed.contractionGradient_constantData`: with constant data the
  gradients are those of the perturbation plus coefficients.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

omit [T2Space M] [ConnectedSpace M] in
/-- **A rigid solution has one sign**, if its path is switchable and has a framing without
unknowns and equations. -/
theorem exists_isRigidSign {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {d : OrientationData P π} {a b : IrreducibleCriticalClass P π} {A : ℝ → Form M}
    (hsw : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ → IsEndPath e α β A →
      IsSwitchable e (fun t => pathOperatorAt e F G t (A t)) fα fβ)
    (hfr : ∃ bA : Border (PairPath M) (PairPath M), bA.m = 0 ∧ bA.n = 0 ∧
      IsPathFraming e (fun t => pathOperatorAt e F G t (A t)) bA)
    (hA : A ∈ rigidSolutions F G d a b) :
    ∃ t, IsRigidSign F G d a b A t ∧ ∀ σ, IsRigidSign F G d a b A σ → σ = t := by
  have hswA : ∀ g ∈ gaugeGroup M,
      IsPathSolution e F G (d.rep a) (gaugeTransform e g (d.rep b)) A →
        IsSwitchable e (fun t => pathOperatorAt e F G t (A t)) (d.framing a)
          ((d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) := fun g hg h => by
    refine hsw _ _ A _ _ ?_ ?_ ⟨h.1, h.2.1, h.2.2.2⟩
    · rw [← pointFraming_rep d a]
      exact isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a)
    · rw [← pointFraming_rep_gauge d b hg]
      exact isEndFraming_pointFraming d
        (gaugeTransform_mem_criticalSet P π hg (mem_criticalSet_rep d b))
        (isIrreducible_gaugeTransform (isIrreducible_rep d b) hg)
  obtain ⟨g, hg, hsol, hinj⟩ := hA
  obtain ⟨bA, hm, hn, hb⟩ := hfr
  obtain ⟨t, -, ht⟩ := (hswA g hg hsol).exists_isPathSign hb
  refine ⟨t, ⟨⟨g, hg, hsol, hinj⟩, g, hg, hsol, bA, hm, hn, hb, ht⟩, ?_⟩
  rintro σ ⟨-, g', hg', hsol', bA', hm', hn', hb', ht'⟩
  have hend : gaugeTransform e g' (d.rep b) = gaugeTransform e g (d.rep b) :=
    eq_of_isExpSmall_sub (c := 0) hsol'.2.2.2.2 (by simpa using hsol.2.2.2.2)
  rw [transport_gaugeConj_eq (isIrreducible_rep d b) hg' hg hend] at ht'
  have hlin := (hswA g hg hsol).linear
  rw [(hswA g hg hsol).eq_relSign_mul hb hb' ht ht',
    relSign_eq_one_of_level_zero hlin hm' hn' hm hn hb'.2 hb.2, one_mul]

variable {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

omit [T2Space M] [CompactSpace M] in
/-- The half-line of a rigid solution where the contraction does not move, with the sign of the
increasing parameter along it. -/
theorem exists_halfLine_isParameterSign {U : Set ℝ} (hU : IsOpen U) {r₀ : ℝ}
    (hF : ∀ r ∈ U, F r = F r₀)
    (hG : ∀ r ∈ U, contractionGradient H K T c r = contractionGradient H K T c r₀)
    {ρ : ℝ → ℝ} {T₀ l : ℝ} (hρ : ContinuousOn ρ (Ici T₀)) (hρi : InjOn ρ (Ici T₀))
    (hρU : ∀ τ, ρ τ ∈ U ∩ Ioo 0 1) (hl : l ∉ Ioo (0 : ℝ) 1) (hρl : Tendsto ρ atTop (𝓝 l))
    {B : ℝ → Form M} {σ : ℤ}
    (hB : IsRigidSign (F r₀) (contractionGradient H K T c r₀) d a z B σ)
    (hsw : ∀ g ∈ gaugeGroup M,
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a)
        (gaugeTransform e g (d.rep z)) B →
      IsSwitchable e (fun t => pathOperatorAt e (F r₀) (contractionGradient H K T c r₀) t (B t))
        (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹))) :
    ∃ f : ℝ → parametrisedModuli H K T c F d a z,
      (∀ τ, (f τ).1.1 = ρ τ ∧ ∀ t x i, (f τ).1.2 (t, x) i = B t i x) ∧
      ContinuousOn f (Ici T₀) ∧ InjOn f (Ici T₀) ∧
      (∀ S, IsCompact S → ∀ᶠ τ in atTop, f τ ∉ S) ∧
      ∀ τ, ∃ g ∈ gaugeGroup M,
        IsPathSolution e (F (f τ).1.1) (contractionGradient H K T c (f τ).1.1) (d.rep a)
            (gaugeTransform e g (d.rep z)) B ∧
          IsParameterSign e
            (fun t => pathOperatorAt e (F (f τ).1.1) (contractionGradient H K T c (f τ).1.1) t
              (B t))
            (parameterColumn e F (contractionGradient H K T c) (f τ).1.1 B)
            (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) 1 0 σ := by
  obtain ⟨⟨g₁, hg₁, hsol₁, hinj⟩, g, hg, hsol, bA, hm, hn, hb, hs⟩ := hB
  obtain ⟨f, hf, hfc, hfi, hleave⟩ :=
    exists_halfLine_of_rigid hU hF hG hg hsol hinj hρ hρi hρU hl hρl
  refine ⟨f, hf, hfc, hfi, hleave, fun τ => ?_⟩
  have hr : (f τ).1.1 ∈ U := (hf τ).1 ▸ (hρU τ).1
  have hev : ∀ᶠ s in 𝓝 (f τ).1.1, F s = F (f τ).1.1 ∧
      contractionGradient H K T c s = contractionGradient H K T c (f τ).1.1 := by
    filter_upwards [hU.mem_nhds hr] with s hs
    exact ⟨(hF s hs).trans (hF _ hr).symm, (hG s hs).trans (hG _ hr).symm⟩
  have hcol : parameterColumn e F (contractionGradient H K T c) (f τ).1.1 B = 0 := by
    funext t
    simp only [parameterColumn, deriv_pathField_eq_zero_of_eventually hev]
    exact neg_zero
  rw [hcol, hF _ hr, hG _ hr]
  exact ⟨g, hg, hsol, isParameterSign_of_rigid (hsw g hg hsol) (Submodule.zero_mem _) hm hn hb hs⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The half-lines of the parameter near the two ends of the interval. -/
theorem parameter_halfLine_spec (τ : ℝ) :
    (max τ 5)⁻¹ ∈ Iio (1 / 4 : ℝ) ∩ Ioo 0 1 ∧
      1 - (max τ 5)⁻¹ ∈ Ioi (3 / 4 : ℝ) ∩ Ioo 0 1 := by
  have h1 : 0 < (max τ 5)⁻¹ := inv_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right τ 5))
  have h2 : (max τ 5)⁻¹ ≤ 1 / 5 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_max_right τ 5)
  simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
  exact ⟨⟨by linarith, h1, by linarith⟩, by linarith, by linarith, by linarith⟩

variable (H K T c F d) in
/-- The broken solutions at the ends of one moduli space of a contraction: exceptional solutions
followed by trajectories and trajectories followed by exceptional solutions. -/
abbrev BrokenExceptional (a z : IrreducibleCriticalClass P π) : Type :=
  (Σ b, exceptionalSolutions H K T c F d a b × trajectoryOrbits d b z) ⊕
    (Σ b, trajectoryOrbits d a b × exceptionalSolutions H K T c F d b z)

variable (H K T c F d) in
/-- What the analysis gives on one moduli space of a contraction, for signs `s` of the orbits and
`w` of the exceptional solutions: curves with readings, along which the parameter moves near the
ends of the interval with the sign of the solution, half-lines of the broken solutions with their
directions, and the compactness. -/
structure ContractionEnds (a z : IrreducibleCriticalClass P π)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ) where
  /-- The curves. -/
  curve : parametrisedModuli H K T c F d a z → ℝ → parametrisedModuli H K T c F d a z
  /-- The readings. -/
  reading : parametrisedModuli H K T c F d a z → parametrisedModuli H K T c F d a z → ℝ
  /-- The half-lines of the broken solutions. -/
  broken : BrokenExceptional H K T c F d a z → ℝ → parametrisedModuli H K T c F d a z
  /-- The functions that grow along them. -/
  phase : BrokenExceptional H K T c F d a z → ℝ → parametrisedModuli H K T c F d a z → ℝ
  /-- Where the half-lines start. -/
  start : ℝ
  /-- A point reads zero from itself. -/
  reading_self : ∀ x, reading x x = 0
  /-- The curves are continuous. -/
  continuousOn_curve : ∀ x, ContinuousOn (curve x) (Icc (-1) 1)
  /-- The curves are injective. -/
  injOn_curve : ∀ x, InjOn (curve x) (Icc (-1) 1)
  /-- The curves start at their points. -/
  curve_zero : ∀ x, curve x 0 = x
  /-- The curves fill neighbourhoods. -/
  image_mem_nhds : ∀ x η, 0 < η → η ≤ 1 → curve x '' Ioo (-η) η ∈ 𝓝 x
  /-- The readings increase along the curves. -/
  reading_deriv : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ),
    ∃ q > 0, HasDerivAt (fun u => reading (curve x r) (curve x u)) q r
  /-- Near the ends of the interval the parameter moves along the curves with the sign of the
  increasing parameter. -/
  parameter_deriv : ∀ x, x.1.1 ∉ Icc (1 / 4 : ℝ) (3 / 4) → ∀ h ∈ gaugeGroup M, ∀ B,
    IsPathSolution e (F x.1.1) (contractionGradient H K T c x.1.1) (d.rep a)
      (gaugeTransform e h (d.rep z)) B →
    (∀ t y i, x.1.2 (t, y) i = B t i y) → ∀ σ,
    IsParameterSign e
      (fun t => pathOperatorAt e (F x.1.1) (contractionGradient H K T c x.1.1) t (B t))
      (parameterColumn e F (contractionGradient H K T c) x.1.1 B)
      (d.framing a) ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) 1 0 σ →
    ∃ q, HasDerivAt (fun u => (curve x u).1.1) q 0 ∧ (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)
  /-- The half-lines are continuous. -/
  continuousOn_broken : ∀ i, ContinuousOn (broken i) (Ici start)
  /-- The half-lines are injective. -/
  injOn_broken : ∀ i, InjOn (broken i) (Ici start)
  /-- The half-lines leave every compact set. -/
  leave_broken : ∀ i, ∀ S, IsCompact S → ∀ᶠ τ in atTop, broken i τ ∉ S
  /-- The half-lines are disjoint in the end. -/
  disjoint_broken : Pairwise fun i j => ∃ τ, Disjoint (broken i '' Ici τ) (broken j '' Ici τ)
  /-- Their parameters tend inside the interval. -/
  parameter_broken : ∀ i, ∃ l ∈ Ioo (0 : ℝ) 1, Tendsto (fun τ => (broken i τ).1.1) atTop (𝓝 l)
  /-- The functions grow along them. -/
  phase_lt : ∀ i, ∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, phase i τ (broken i τ) < phase i τ (broken i τ')
  /-- Along the curves the functions move with the product of the two signs. -/
  phase_deriv : ∀ i, ∀ᶠ τ in atTop, ∃ q,
    HasDerivAt (fun u => phase i τ (curve (broken i τ) u)) q 0 ∧
      (Sum.elim (fun p => w a p.1 p.2.1.1 * s p.1 z p.2.2.1)
          (fun p => s a p.1 p.2.1.1 * w p.1 z p.2.2.1) i = 1 ∧ 0 < q ∨
        Sum.elim (fun p => w a p.1 p.2.1.1 * s p.1 z p.2.2.1)
          (fun p => s a p.1 p.2.1.1 * w p.1 z p.2.2.1) i = -1 ∧ q < 0)
  /-- Subsequences with parameters tending inside the interval decay about one centre, or about
  `0` and a time going to an infinity. -/
  decay : ∀ u : ℕ → parametrisedModuli H K T c F d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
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
              C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|)))
  /-- The limits have one line of kernel. -/
  line : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep z)) L →
      ∀ v : ℕ → parametrisedModuli H K T c F d a z,
        Tendsto (fun n => (v n).1.1) atTop (𝓝 r) →
        (∀ j w i, TendstoUniformly
          (fun n (q : ℝ × M) => e.iteratedDeriv w
            (formVelocity^[j] (fun t i x => (v n).1.2 (t, x) i) q.1 i) q.2)
          (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) →
        ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          parametrisedLinearization e F (contractionGradient H K T c) r L τ₀ v₀ = 0 ∧
          ∀ τ, ∀ u ∈ sections e,
            parametrisedLinearization e F (contractionGradient H K T c) r L τ u = 0 →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀
  /-- Solutions near broken ones with a moving trajectory first lie far out on the half-lines. -/
  left : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ g ∈ gaugeGroup M,
        Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
        (∃ t, L t ≠ d.rep a) → IsFlowLine P π (d.rep a) η L →
        IsPathSolution e (F r₀) (contractionGradient H K T c r₀) η
          (gaugeTransform e g (d.rep z)) L' →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
          (formVelocity^[j] (fun t i x => (u n).1.2 (t, x) i) t i) x -
            e.iteratedDeriv w (formVelocity^[j]
              (fun s => preglue η L L' (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
        ∀ τ, start ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, broken i '' Ioi τ
  /-- Solutions near broken ones with a moving trajectory last lie far out on the half-lines. -/
  right : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ g ∈ gaugeGroup M,
        Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
        (∃ t, L' t ≠ gaugeTransform e g (d.rep z)) →
        IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a) η L →
        IsFlowLine P π η (gaugeTransform e g (d.rep z)) L' →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
          (formVelocity^[j] (fun t i x => (u n).1.2 (t, x) i) t i) x -
            e.iteratedDeriv w (formVelocity^[j]
              (fun s => preglue η L L' (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ τ, start ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, broken i '' Ioi τ

/-- **The end system of one moduli space of a contraction that does not move near the two ends of
its parameter**: given curves with readings, along which the parameter moves near the ends with
the sign of the solution, the broken half-lines and the compactness, the rigid solutions of the
two ends and the broken solutions are the ends, with the signs. -/
theorem exists_isEndSystem_contraction [Finite (IrreducibleCriticalClass P π)] (hT : 0 ≤ T)
    {ρ : ℝ × ℝ → P.Element}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i)
    (hFT : ∀ r t, T + 1 ≤ |t| → F r t = e) (hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0)
    (hF₀ : ∀ r ≤ 1 / 4, F r = F 0) (hF₁ : ∀ r, 3 / 4 ≤ r → F r = F 1)
    (hc₀ : ∀ r ≤ 1 / 4, c r = c 0) (hc₁ : ∀ r, 3 / 4 ≤ r → c r = c 1)
    (hsw : HasMovingSwitchTheory P π P π
      fun r t A => pathOperatorAt e (F r) (contractionGradient H K T c r) t A)
    (hR₀ : (rigidSolutions (F 0) (contractionGradient H K T c 0) d a z).Finite)
    (hR₁ : (rigidSolutions (F 1) (contractionGradient H K T c 1) d a z).Finite)
    (hW : ∀ a b, (exceptionalSolutions H K T c F d a b).Finite)
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite) (t₀ t₁ : (ℝ → Form M) → ℤ)
    (ht₀ : ∀ A ∈ rigidSolutions (F 0) (contractionGradient H K T c 0) d a z,
      IsRigidSign (F 0) (contractionGradient H K T c 0) d a z A (t₀ A))
    (ht₁ : ∀ A ∈ rigidSolutions (F 1) (contractionGradient H K T c 1) d a z,
      IsRigidSign (F 1) (contractionGradient H K T c 1) d a z A (t₁ A))
    {s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ}
    {w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ}
    (hends : Nonempty (ContractionEnds H K T c F d a z s w)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (ι : Type)
      (φ : ι → OpenPartialHomeomorph X ℝ)
      (f : rigidSolutions (F 0) (contractionGradient H K T c 0) d a z ⊕
          rigidSolutions (F 1) (contractionGradient H K T c 1) d a z ⊕
          (Σ b, exceptionalSolutions H K T c F d a b × trajectoryOrbits d b z) ⊕
          (Σ b, trajectoryOrbits d a b × exceptionalSolutions H K T c F d b z) → ℝ → X)
      (σ : _ → ℤ) (ε : ℤ), IsOrientedAtlas φ ∧ IsEndSystem φ f σ ∧ IsUnit ε ∧
        (∀ A, σ (.inl A) = ε * t₀ A.1) ∧ (∀ A, σ (.inr (.inl A)) = -(ε * t₁ A.1)) ∧
        (∀ b p q, σ (.inr (.inr (.inl ⟨b, p, q⟩))) = -(ε * (w a b p.1 * s b z q.1))) ∧
        ∀ b p q, σ (.inr (.inr (.inr ⟨b, p, q⟩))) = -(ε * (s a b p.1 * w b z q.1)) := by
  obtain ⟨G, g, fb, ℓ, T₀, hg, hGc, hGi, hG0, hGn, hd, hpar, hbc, hbi, hbleave, hbdisj, hblim,
    hbdir, hbℓ, hdec, hline, hleft, hright⟩ := hends
  have : Finite (rigidSolutions (F 0) (contractionGradient H K T c 0) d a z) := hR₀.to_subtype
  have : Finite (rigidSolutions (F 1) (contractionGradient H K T c 1) d a z) := hR₁.to_subtype
  have : ∀ a b, Finite (exceptionalSolutions H K T c F d a b) := fun a b => (hW a b).to_subtype
  have : ∀ a b, Finite (trajectoryOrbits d a b) := fun a b => (hO a b).to_subtype
  have hG₀ : ∀ r ∈ Iio (1 / 4 : ℝ),
      contractionGradient H K T c r = contractionGradient H K T c 0 := fun r hr =>
    contractionGradient_congr H K (contractionStep_eq_of_notMem.1 (le_of_lt hr))
      (hc₀ r (le_of_lt hr))
  have hG₁ : ∀ r ∈ Ioi (3 / 4 : ℝ),
      contractionGradient H K T c r = contractionGradient H K T c 1 := fun r hr =>
    contractionGradient_congr H K (contractionStep_eq_of_notMem.2 (le_of_lt hr))
      (hc₁ r (le_of_lt hr))
  have hsw' : ∀ r, ∀ B, ∀ h ∈ gaugeGroup M,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e h (d.rep z)) B →
      IsSwitchable e (fun t => pathOperatorAt e (F r) (contractionGradient H K T c r) t (B t))
        (d.framing a) ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) :=
    fun r B h hh hs => by
    refine hsw.switchable r _ _ B _ _ ?_ ?_ ⟨hs.1, hs.2.1, hs.2.2.2⟩
    · rw [← pointFraming_rep d a]
      exact isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a)
    · rw [← pointFraming_rep_gauge d z hh]
      exact isEndFraming_pointFraming d
        (gaugeTransform_mem_criticalSet P π hh (mem_criticalSet_rep d z))
        (isIrreducible_gaugeTransform (isIrreducible_rep d z) hh)
  have hinv : ContinuousOn (fun τ : ℝ => (max τ 5)⁻¹) (Ici 5) :=
    ((continuous_id.max continuous_const).inv₀ fun τ =>
      (lt_of_lt_of_le (by norm_num) (le_max_right τ 5)).ne').continuousOn
  have hinj : InjOn (fun τ : ℝ => (max τ 5)⁻¹) (Ici 5) := fun x hx y hy h => by
    simpa [max_eq_left (mem_Ici.1 hx), max_eq_left (mem_Ici.1 hy)] using h
  have hlim : Tendsto (fun τ : ℝ => (max τ 5)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun τ : ℝ => le_max_left τ 5) tendsto_id)
  choose f₀ hf₀ hf₀c hf₀i hf₀leave hf₀s using fun
      A : rigidSolutions (F 0) (contractionGradient H K T c 0) d a z =>
    exists_halfLine_isParameterSign isOpen_Iio (fun r hr => hF₀ r (le_of_lt hr)) hG₀ hinv hinj
      (fun τ => (parameter_halfLine_spec τ).1) (l := 0) (fun h => lt_irrefl _ h.1) hlim
      (ht₀ A.1 A.2) (hsw' 0 A.1)
  choose f₁ hf₁ hf₁c hf₁i hf₁leave hf₁s using fun
      A : rigidSolutions (F 1) (contractionGradient H K T c 1) d a z =>
    exists_halfLine_isParameterSign (ρ := fun τ => 1 - (max τ 5)⁻¹) isOpen_Ioi
      (fun r hr => hF₁ r (le_of_lt hr)) hG₁ (continuousOn_const.sub hinv)
      (fun x hx y hy h => hinj hx hy (sub_right_injective h))
      (fun τ => (parameter_halfLine_spec τ).2) (l := 1) (fun h => lt_irrefl _ h.2)
      (by simpa using tendsto_const_nhds.sub hlim) (ht₁ A.1 A.2) (hsw' 1 A.1)
  set f := Sum.elim f₀ (Sum.elim f₁ fb) with hf
  let σ := Sum.elim (fun A : rigidSolutions (F 0) (contractionGradient H K T c 0) d a z => -t₀ A.1)
    (Sum.elim (fun A : rigidSolutions (F 1) (contractionGradient H K T c 1) d a z => t₁ A.1)
      (Sum.elim
        (fun p : Σ b, exceptionalSolutions H K T c F d a b × trajectoryOrbits d b z =>
          w a p.1 p.2.1.1 * s p.1 z p.2.2.1)
        fun p : Σ b, trajectoryOrbits d a b × exceptionalSolutions H K T c F d b z =>
          s a p.1 p.2.1.1 * w p.1 z p.2.2.1))
  set T₁ := max T₀ 5
  have h5 : (5 : ℝ) ≤ T₁ := le_max_right _ _
  obtain ⟨G', hG'c, hG'i, hG'0, hG'n, hg', hinc⟩ := exists_readingCurves hg hGc hGi hG0 hGn hd
  have hd0 : ∀ x, ∃ q > 0, HasDerivAt (fun u => g x (G x u)) q 0 := fun x => by
    obtain ⟨q, hq, hq'⟩ := (hd x).self_of_nhds
    rw [hG0] at hq'
    exact ⟨q, hq, hq'⟩
  -- the directions
  have hdir : ∀ i, ∃ τ > T₁, ∀ᶠ τ' in 𝓝[>] τ,
      σ i = 1 ∧ 0 < g (f i τ) (f i τ') ∨ σ i = -1 ∧ g (f i τ) (f i τ') < 0 := fun i => by
    suffices h : ∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
        σ i = 1 ∧ 0 < g (f i τ) (f i τ') ∨ σ i = -1 ∧ g (f i τ) (f i τ') < 0 from
      (((eventually_gt_atTop T₁).and h).exists).imp fun τ h => ⟨h.1, h.2⟩
    rcases i with A | A | i
    · refine eventually_reading_of_curve hg hG0 hGn hd0 (hf₀c A) (fun _ x => -x.1.1) (-t₀ A.1)
        ?_ (Eventually.of_forall fun τ => ?_)
      · filter_upwards [eventually_ge_atTop (5 : ℝ)] with τ hτ
        filter_upwards [self_mem_nhdsWithin] with τ' (hτ' : τ < τ')
        rw [(hf₀ A τ).1, (hf₀ A τ').1, max_eq_left hτ, max_eq_left (hτ.trans hτ'.le),
          neg_lt_neg_iff]
        exact inv_strictAnti₀ (by linarith) hτ'
      · obtain ⟨h, hh, hs, hpsign⟩ := hf₀s A τ
        obtain ⟨q, hq, hq'⟩ := hpar (f₀ A τ) (fun hmem => absurd hmem.1 (not_le.2
          ((hf₀ A τ).1 ▸ (parameter_halfLine_spec τ).1.1))) h hh A.1 hs (hf₀ A τ).2 _ hpsign
        refine ⟨-q, hq.neg, hq'.symm.imp (fun h => ?_) (fun h => ?_)⟩
        · exact ⟨by rw [h.1]; norm_num, neg_pos.2 h.2⟩
        · exact ⟨by rw [h.1], neg_neg_of_pos h.2⟩
    · refine eventually_reading_of_curve hg hG0 hGn hd0 (hf₁c A) (fun _ x => x.1.1) (t₁ A.1)
        ?_ (Eventually.of_forall fun τ => ?_)
      · filter_upwards [eventually_ge_atTop (5 : ℝ)] with τ hτ
        filter_upwards [self_mem_nhdsWithin] with τ' (hτ' : τ < τ')
        rw [(hf₁ A τ).1, (hf₁ A τ').1, max_eq_left hτ, max_eq_left (hτ.trans hτ'.le),
          sub_lt_sub_iff_left]
        exact inv_strictAnti₀ (by linarith) hτ'
      · obtain ⟨h, hh, hs, hpsign⟩ := hf₁s A τ
        exact hpar (f₁ A τ) (fun hmem => absurd hmem.2 (not_le.2
          ((hf₁ A τ).1 ▸ (parameter_halfLine_spec τ).2.1))) h hh A.1 hs (hf₁ A τ).2 _ hpsign
    · exact eventually_reading_of_curve hg hG0 hGn hd0 (hbc i) (ℓ i) _ (hbdir i) (hbℓ i)
  -- the parameters of the three kinds
  have hsep : ∀ i, ∃ l ∈ Ioo (0 : ℝ) 1, ∃ τ, ∀ τ' ≥ τ,
      (fb i τ').1.1 ∈ Ioo (l / 2) ((l + 1) / 2) := fun i => by
    obtain ⟨l, hl, hlim'⟩ := hblim i
    exact ⟨l, hl, eventually_atTop.1 (hlim'.eventually
      (Ioo_mem_nhds (by linarith [hl.1]) (by linarith [hl.2])))⟩
  have hsmall : ∀ ε > (0 : ℝ), ∃ τ, ∀ τ' ≥ τ, (max τ' 5)⁻¹ < ε := fun ε hε =>
    eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hε))
  have hdisj : Pairwise fun i j => ∃ τ, Disjoint (f i '' Ici τ) (f j '' Ici τ) := by
    have hB : ∀ {A A' : ℝ → Form M} {x y : parametrisedModuli H K T c F d a z},
        (∀ t y i, x.1.2 (t, y) i = A t i y) → (∀ t z i, y.1.2 (t, z) i = A' t i z) → x = y →
          A = A' := fun {A A' x y} hx hy hxy => by
      subst hxy
      exact funext fun t => funext fun i => funext fun v => (hx t v i).symm.trans (hy t v i)
    have key₀ : ∀ A i, ∃ τ, Disjoint (f₀ A '' Ici τ) (fb i '' Ici τ) := fun A i => by
      obtain ⟨l, hl, τ₁, hτ₁⟩ := hsep i
      obtain ⟨τ₂, hτ₂⟩ := hsmall (l / 2) (by linarith [hl.1])
      refine ⟨max τ₁ τ₂, disjoint_left.2 ?_⟩
      rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      have h1 := (hτ₁ v ((le_max_left _ _).trans hv)).1
      rw [hvu, (hf₀ A u).1] at h1
      linarith [hτ₂ u ((le_max_right _ _).trans hu)]
    have key₁ : ∀ A i, ∃ τ, Disjoint (f₁ A '' Ici τ) (fb i '' Ici τ) := fun A i => by
      obtain ⟨l, hl, τ₁, hτ₁⟩ := hsep i
      obtain ⟨τ₂, hτ₂⟩ := hsmall ((1 - l) / 2) (by linarith [hl.2])
      refine ⟨max τ₁ τ₂, disjoint_left.2 ?_⟩
      rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      have h1 := (hτ₁ v ((le_max_left _ _).trans hv)).2
      rw [hvu, (hf₁ A u).1] at h1
      linarith [hτ₂ u ((le_max_right _ _).trans hu)]
    have key₀₁ : ∀ A A', ∃ τ, Disjoint (f₀ A '' Ici τ) (f₁ A' '' Ici τ) := fun A A' => by
      refine ⟨0, disjoint_left.2 ?_⟩
      rintro x ⟨u, -, rfl⟩ ⟨v, -, hvu⟩
      have h1 := mem_Ioi.1 (parameter_halfLine_spec v).2.1
      rw [← (hf₁ A' v).1, hvu, (hf₀ A u).1] at h1
      linarith [mem_Iio.1 (parameter_halfLine_spec u).1.1]
    have hswap : ∀ {S S' : ℝ → Set (parametrisedModuli H K T c F d a z)},
        (∃ τ, Disjoint (S τ) (S' τ)) → ∃ τ, Disjoint (S' τ) (S τ) := fun h =>
      h.imp fun _ hS => hS.symm
    rintro (A | A | i) (A' | A' | j) hij
    · refine ⟨0, disjoint_left.2 ?_⟩
      rintro x ⟨u, -, rfl⟩ ⟨v, -, hvu⟩
      exact hij (congrArg _ (Subtype.ext (hB (hf₀ A u).2 (hf₀ A' v).2 hvu.symm)))
    · exact key₀₁ A A'
    · exact key₀ A j
    · exact hswap (key₀₁ A' A)
    · refine ⟨0, disjoint_left.2 ?_⟩
      rintro x ⟨u, -, rfl⟩ ⟨v, -, hvu⟩
      exact hij (congrArg (fun A => Sum.inr (Sum.inl A))
        (Subtype.ext (hB (hf₁ A u).2 (hf₁ A' v).2 hvu.symm)))
    · exact key₁ A j
    · exact hswap (key₀ A' i)
    · exact hswap (key₁ A' i)
    · exact hbdisj fun h => hij (by rw [h])
  -- the sequences
  have hlift : ∀ {u : ℕ → parametrisedModuli H K T c F d a z} {τ : ℝ},
      (∀ᶠ n in atTop, u n ∈ ⋃ i, fb i '' Ioi τ) → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ :=
    fun h => h.mono fun n hn => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hn
      exact mem_iUnion.2 ⟨.inr (.inr i), hi⟩
  have hzero : ∀ u : ℕ → parametrisedModuli H K T c F d a z,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 0) →
        ∀ τ, T₁ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ := fun u hu τ hτ => by
    refine eventually_mem_ends_of_flat isOpen_Iio (by norm_num [mem_Iio])
      (fun r hr => hF₀ r (le_of_lt hr)) hG₀ (ρ := fun τ => (max τ 5)⁻¹) (fun τ hτ => ?_)
      (fun h hh B hsol hinj => ⟨.inl ⟨B, h, hh, hsol, hinj⟩, fun τ _ => hf₀ _ τ⟩) hu hτ
    have hτ0 : 0 < τ := by linarith
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds (inv_pos.2 hτ0))] with r hr
    have h2 : τ < r⁻¹ := (lt_inv_comm₀ hτ0 hr.1.1).2 hr.2
    exact ⟨r⁻¹, h2, by simp [max_eq_left ((h5.trans hτ).trans h2.le)]⟩
  have hone : ∀ u : ℕ → parametrisedModuli H K T c F d a z,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 1) →
        ∀ τ, T₁ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ := fun u hu τ hτ => by
    refine eventually_mem_ends_of_flat isOpen_Ioi (by norm_num [mem_Ioi])
      (fun r hr => hF₁ r (le_of_lt hr)) hG₁ (ρ := fun τ => 1 - (max τ 5)⁻¹) (fun τ hτ => ?_)
      (fun h hh B hsol hinj => ⟨.inr (.inl ⟨B, h, hh, hsol, hinj⟩), fun τ _ => hf₁ _ τ⟩) hu hτ
    have hτ0 : 0 < τ := by linarith
    filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds
      (show 1 - τ⁻¹ < 1 by simpa using hτ0))] with r hr
    have h1 : 0 < 1 - r := sub_pos.2 hr.1.2
    have h2 : τ < (1 - r)⁻¹ := (lt_inv_comm₀ hτ0 h1).2 (by linarith [mem_Ioi.1 hr.2])
    exact ⟨(1 - r)⁻¹, h2, by simp [max_eq_left ((h5.trans hτ).trans h2.le)]⟩
  obtain ⟨φ, f', hφ, hf'⟩ := exists_isEndSystem_of_curves G' g f σ T₁ hG'c hG'i hG'0 hG'n hg'
    hinc
    (by
      rintro (A | A | i)
      exacts [(hf₀c A).mono (Ici_subset_Ici.2 h5), (hf₁c A).mono (Ici_subset_Ici.2 h5),
        (hbc i).mono (Ici_subset_Ici.2 (le_max_left _ _))])
    (by
      rintro (A | A | i)
      exacts [(hf₀i A).mono (Ici_subset_Ici.2 h5), (hf₁i A).mono (Ici_subset_Ici.2 h5),
        (hbi i).mono (Ici_subset_Ici.2 (le_max_left _ _))])
    (by rintro (A | A | i); exacts [hf₀leave A, hf₁leave A, hbleave i]) hdisj
    (exists_subseq_tendsto_or_mem_contractionEnds hF hρ hc hT hFT hcT f T₁ hdec hline
      (fun u S L L' r₀ hr η hη k hk h1 h2 hm h3 h4 h5' τ hτ =>
        hlift (hleft u S L L' r₀ hr η hη k hk h1 h2 hm h3 h4 h5' τ ((le_max_left _ _).trans hτ)))
      (fun u S L L' r₀ hr η hη k hk h1 h2 hm h3 h4 h5' τ hτ =>
        hlift (hright u S L L' r₀ hr η hη k hk h1 h2 hm h3 h4 h5' τ ((le_max_left _ _).trans hτ)))
      hzero hone)
    hdir
  refine ⟨_, inferInstance, inferInstance, _, φ, f', σ, -1, hφ, hf', isUnit_one.neg,
    fun A => ?_, fun A => ?_, fun b p q => ?_, fun b p q => ?_⟩ <;>
  simp [σ]

/-- **The two ends of a contraction that does not move near them count the same up to homotopy**,
given the signs, finitely many solutions, and for each two classes curves with readings, the
broken half-lines and the compactness. -/
theorem exists_homotopy_rigidMap_contraction [Finite (IrreducibleCriticalClass P π)] (hT : 0 ≤ T)
    {ρ : ℝ × ℝ → P.Element}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i)
    (hFT : ∀ r t, T + 1 ≤ |t| → F r t = e) (hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0)
    (hF₀ : ∀ r ≤ 1 / 4, F r = F 0) (hF₁ : ∀ r, 3 / 4 ≤ r → F r = F 1)
    (hc₀ : ∀ r ≤ 1 / 4, c r = c 0) (hc₁ : ∀ r, 3 / 4 ≤ r → c r = c 1)
    (hsw : HasMovingSwitchTheory P π P π
      fun r t A => pathOperatorAt e (F r) (contractionGradient H K T c r) t A)
    (hfr : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ a b,
      ∀ A ∈ rigidSolutions (F r) (contractionGradient H K T c r) d a b,
        ∃ bA : Border (PairPath M) (PairPath M), bA.m = 0 ∧ bA.n = 0 ∧
          IsPathFraming e
            (fun t => pathOperatorAt e (F r) (contractionGradient H K T c r) t (A t)) bA)
    (hR : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ a b,
      (rigidSolutions (F r) (contractionGradient H K T c r) d a b).Finite)
    (hW : ∀ a b, (exceptionalSolutions H K T c F d a b).Finite)
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ)
    (hends : ∀ a z, Nonempty (ContractionEnds H K T c F d a z s w)) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      rigidMap (F 0) (contractionGradient H K T c 0) d -
        rigidMap (F 1) (contractionGradient H K T c 1) d =
          differential d ∘ₗ k + k ∘ₗ differential d := by
  have hsign : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ a b, ∀ A : ℝ → Form M, ∃ t : ℤ,
      A ∈ rigidSolutions (F r) (contractionGradient H K T c r) d a b →
        IsRigidSign (F r) (contractionGradient H K T c r) d a b A t ∧
          ∀ σ, IsRigidSign (F r) (contractionGradient H K T c r) d a b A σ → σ = t :=
    fun r hr a b A => by
    by_cases hA : A ∈ rigidSolutions (F r) (contractionGradient H K T c r) d a b
    · obtain ⟨t, ht⟩ := exists_isRigidSign (fun α β A fα fβ => hsw.switchable r α β A fα fβ)
        (hfr r hr a b A hA) hA
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hA⟩
  choose t₀ ht₀ using hsign 0 (Or.inl rfl)
  choose t₁ ht₁ using hsign 1 (Or.inr rfl)
  let : ∀ a b, Fintype (exceptionalSolutions H K T c F d a b) := fun a b => (hW a b).fintype
  refine exists_homotopy_rigidMap (F 0) (F 1) _ _ d (hR 0 (Or.inl rfl)) (hR 1 (Or.inr rfl)) hO
    t₀ t₁ s (fun a b A hA => ht₀ a b A hA)
    (fun a b A hA => ht₁ a b A hA) hs
    (fun a b => exceptionalSolutions H K T c F d a b) (fun a b p => w a b p.1) fun a z => ?_
  exact exists_isEndSystem_contraction hT hF hρ hc hFT hcT hF₀ hF₁ hc₀ hc₁ hsw
    (hR 0 (Or.inl rfl) a z) (hR 1 (Or.inr rfl) a z) hW hO (t₀ a z) (t₁ a z)
    (fun A hA => (ht₀ a z A hA).1) (fun A hA => (ht₁ a z A hA).1) (hends a z)

variable {C : Homotopy P π P π}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- With constant data the gradient of the contraction at a connection is that of the perturbation
plus the coefficients. -/
theorem contractionGradient_constantData (hC : ∀ t, C.coeff t = 0) {r t : ℝ}
    {η : P.Element} (hη : ∀ i, c r t i = η.1 i) {A : Form M} (hA : IsConnection A) :
    contractionGradient C C T c r t A = P.gradient (π + η) A := by
  have hbase : ∀ s B, C.baseGradient s B = P.gradient π B := fun s B => by
    funext a x
    simp [Homotopy.baseGradient, hC, transition_self_eq_one, matForm_one, ← add_smul]
  have hconcat : concatGradient C C T t A = P.gradient π A := by
    unfold concatGradient
    split_ifs <;> simp [hbase, transition_self_eq_one, matForm_one]
  have hsum : (fun a x => ∑' i, c r t i • P.grad i A a x) = P.gradient η A := by
    simp only [hη]
    rfl
  rw [gradient_add_element P π η hA, contractionGradient, hconcat, hsum, ← add_smul,
    sub_add_cancel, one_smul]

/-- **Regular coefficients join two paths of coefficients** at a fixed path of frames: they are
those of the paths near the two ends of the parameter and have a regular contraction, given
models of regularity. -/
theorem exists_coefficientSegment (hT : 1 ≤ T) {F : ℝ → OrientedFrame o}
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {η η' : ℝ → P.Element}
    (hη : ContDiff ℝ ∞ η) (hη0 : ∀ t, T + 1 ≤ |t| → η t = 0) (hη' : ContDiff ℝ ∞ η')
    (hη'0 : ∀ t, T + 1 ≤ |t| → η' t = 0) {δ : ℝ} (hδ : 0 < δ)
    (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hmodel : ∀ k a, ‖a‖ < δ → ∀ p ∈ contractionPiece H K T
        (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
      HasRegularityModel (contractionPiece H K T
          (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
        (fun a p => IsRegularPair H K T
          ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
            surfaceCoeff P T a) (fun _ => F) p)
        (fun p => (p.1, pathClass e F p.2)) dirs a p) :
    ∃ ρ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ ρ ∧ (∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0) ∧
      (∀ r ≤ 1 / 4, ∀ t, ρ (r, t) = η t) ∧ (∀ r, 3 / 4 ≤ r → ∀ t, ρ (r, t) = η' t) ∧
      IsRegularContraction H K T (fun r t => (ρ (r, t)).1) fun _ => F := by
  have := P.completeSpace_element
  set ρ₀ : ℝ → ℝ → P.Element := fun r t =>
    (1 - contractionStep r) • η t + contractionStep r • η' t with hρ₀
  have hstep : Continuous contractionStep := Real.smoothTransition.continuous.comp (by fun_prop)
  have hρ₀c : Continuous fun p : ℝ × ℝ => ρ₀ p.1 p.2 :=
    ((continuous_const.sub (hstep.comp continuous_fst)).smul
      (hη.continuous.comp continuous_snd)).add
      ((hstep.comp continuous_fst).smul (hη'.continuous.comp continuous_snd))
  have hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0 := fun r t ht => by
    simp [hρ₀, hη0 t ht, hη'0 t ht]
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => contractionStep p.1 :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hρ₀d : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2 :=
    ((contDiff_const.sub hs).smul (hη.comp contDiff_snd)).add (hs.smul (hη'.comp contDiff_snd))
  obtain ⟨a, -, ha⟩ := exists_isRegularContraction_of_models (H := H) (K := K) (ρ₀ := ρ₀)
    (zero_le_one.trans hT) hρ₀c (fun _ _ => rfl) hout hF hFe hδ
    (hasUniformPathJetBounds_surfaceGradient (ρ₀ := ρ₀) H K hT hρ₀d (fun _ _ => rfl) hout hF hFe
      isCompact_Icc δ)
    dirs hmodel
  refine ⟨fun p => ρ₀ p.1 p.2 + coefficientSurface P T a (2 * p.1 - 1 / 2, p.2), ?_, ?_, ?_, ?_,
    ha⟩
  · exact hρ₀d.add (((contDiff_coefficientSurface P T).1 a).comp (by fun_prop))
  · intro r t ht
    dsimp only
    rw [coefficientSurface_eq_zero P T a fun h => by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + 1)] at h
      exact absurd (abs_lt.2 h.2) (not_lt.2 ht)]
    simp [hρ₀, hη0 t ht, hη'0 t ht]
  · intro r hr t
    dsimp only
    rw [coefficientSurface_eq_zero P T a fun h => by linarith [h.1.1]]
    simp [hρ₀, contractionStep_of_le hr]
  · intro r hr t
    dsimp only
    rw [coefficientSurface_eq_zero P T a fun h => by linarith [h.1.2]]
    simp [hρ₀, contractionStep_of_ge hr]

end FarTopology.InstantonClosed

end
