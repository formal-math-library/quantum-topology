/-
Tests for critical points, trajectories and admissible perturbations.
-/
import Canon.InstantonFloer.Closed.Perturbation.Sanity
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBrokenLimit
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.GaugeAnalysis.BinaryIcosahedralQuotient
import Canon.Lemmas.GaugeAnalysis.ClosedConstantValues
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift
import Canon.Lemmas.GaugeAnalysis.ClosedGradientWitness
import Canon.Lemmas.GaugeAnalysis.ClosedHessianWaves
import Canon.Lemmas.GaugeAnalysis.ClosedOperatorConventions
import Canon.Lemmas.GaugeAnalysis.ClosedRegularSeparation
import Canon.Lemmas.GaugeAnalysis.ClosedTrajectoryDrop
import Canon.Lemmas.GaugeAnalysis.QuotientExample
import Canon.Lemmas.GaugeAnalysis.RadialInstanton
import Canon.Lemmas.GaugeAnalysis.SphereAdmissible
import Canon.Lemmas.GaugeAnalysis.SphereGeneric
import Canon.Lemmas.GaugeAnalysis.SphereRegular
import Canon.Lemmas.InstantonFloer.Admissible.TorusKernel
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.InstantonFloer.Closed.HessianSpectrum
import Canon.Lemmas.InstantonFloer.EmptyModel
import Canon.Lemmas.InstantonFloer.TorusReducible
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.FurtherNotions.InstantonFloer.FrameIndependence
import Canon.Lemmas.FurtherNotions.InstantonFloer.QuotientAdmissible
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Tests for critical points and trajectories

On the flat torus with the family of constant cylinder functions, whose gradients vanish: the
critical points are the flat connections, the trivial connection is degenerate, so no perturbation
of the family is small, and the constant trajectory at the trivial connection is not transversely
cut out.  Over the three-sphere the radial instanton is a trajectory and its time reversal is none,
the trivial connection and its gauge transform `(i, j, k)` are non-degenerate, constant cylinder
functions are admissible, the trajectories at the trivial connection and of the instanton are
transversely cut out, and the Hessian has its computed values at constant connections.  Over
projective space the trivial connection is non-degenerate but not the only reducible critical
point: constant cylinder functions are generic there and not admissible.  On the Poincaré sphere
there are non-degenerate irreducible points, and constant cylinder functions are admissible.
On the empty manifold every perturbation is admissible.  Which perturbations are admissible depends
on the metric and not on the frame.  Along a moving path on the torus the linearised operator is
taken at the moving connection, and what a perturbation adds to the Hessian depends on the
connection.  Trajectories run between critical points, and gauge transformations carry them to
trajectories.  Without perturbation the Hessian, the critical points and the non-degenerate points
on the torus are those of the theory of marked bifolds, for a bifold without singular points.
-/

namespace InstantonFloer.Closed

open scoped Manifold ContDiff Quaternion
open GaugeAnalysis
open MeasureTheory Filter Topology
open Manifold (RoundThree)

noncomputable section

theorem isConnection_zero : IsConnection (0 : Form (Manifold.FlatTorus 3)) :=
  fun _ => ⟨contMDiff_const, fun _ => by simp⟩

theorem starCurvature_zero : starCurvature torusModel 0 = 0 := by
  funext a x
  simp [starCurvature]

theorem isConnection_qi : IsConnection (constForm (M := Manifold.FlatTorus 3) ![qi, 0, 0]) := by
  refine (isConnection_constForm_iff ![qi, 0, 0]).2 fun a => ?_
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals simp

/-! ### Critical points -/

/-- The flat connection `(i, 0, 0)` is critical. -/
theorem mem_criticalSet_constForm_i :
    constForm ![qi, 0, 0] ∈ criticalSet constantFamily constantFamily.zero := by
  refine ⟨isConnection_qi, ?_⟩
  simp [vectorField, gradient_constantFamily, starCurvature_constForm_i]

/-- The connection `(i, j, 0)` is not critical. -/
theorem notMem_criticalSet_constForm_ij :
    constForm ![qi, qj, 0] ∉ criticalSet constantFamily constantFamily.zero := by
  rintro ⟨-, h⟩
  have h1 := congrFun (congrFun h 2) (0 : Manifold.FlatTorus 3)
  simp [vectorField, gradient_constantFamily, starCurvature_constForm_ij, constForm,
    imUnit_ne_zero] at h1

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- Without perturbation the critical points are the flat connections. -/
theorem criticalSet_zero :
    criticalSet P P.zero = {A | IsConnection A ∧ starCurvature e A = 0} := by
  ext A
  simp [criticalSet, vectorField, gradient_zero]

/-- Without perturbation the Hessian is the extended Hessian of the Chern-Simons functional. -/
theorem hessian_zero (A : Form M) (u : Pair M) :
    hessian P P.zero A u = extendedHessian e A u := by
  change extendedHessian e A u + ((0 : M → ℍ[ℝ]), P.gradientDeriv P.zero A u.2) = _
  rw [gradientDeriv_zero]
  exact add_zero _

/-- With one coefficient the vector field is the curvature plus that multiple of the gradient. -/
theorem vectorField_singleElement (i : ℕ) (c : ℝ) (A : Form M) :
    vectorField P (singleElement P i c) A = starCurvature e A + c • P.grad i A := by
  rw [vectorField, gradient_singleElement]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The zero section. -/
theorem zero_mem_sections : (0 : PairPath M) ∈ sections e := by
  have ht : ∀ j, timeDeriv^[j] (0 : PairPath M) = 0 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [timeDeriv]
  have hw : ∀ w : List (Fin 3), e.iteratedDeriv w (0 : M → ℍ[ℝ]) = 0 := fun w => by
    induction w with
    | nil => rfl
    | cons c v ih =>
      change e.deriv c (e.iteratedDeriv v 0) = 0
      rw [ih]
      funext y
      exact deriv_zero e c y
  refine ⟨contMDiff_const, fun _ => contMDiff_const, fun t x => ⟨by simp, fun _ => by simp⟩,
    1, one_pos, fun j w => ⟨0, fun t _ x => ?_⟩⟩
  rw [ht]
  simp [hw]

/-- The constant path at a connection is a trajectory from it to itself exactly when it is
critical. -/
theorem isFlowLine_const_iff (π : P.Element) (A : Form M) :
    IsFlowLine P π A A (fun _ => A) ↔ A ∈ criticalSet P π := by
  constructor
  · intro h
    refine ⟨h.1 0, ?_⟩
    funext a x
    simpa using (h.2.2.1 0 a x).symm
  · intro h
    have hs : IsExpSmall e Set.univ (fun _ : ℝ => ((0 : M → ℍ[ℝ]), A - A)) := by
      have h0 := (zero_mem_sections (e := e)).2.2.2
      rw [sub_self]
      exact h0
    obtain ⟨δ, hδ, hC⟩ := hs
    refine ⟨fun _ => h.1, fun a => ((h.1 a).1).comp contMDiff_snd, fun t a x => ?_,
      ⟨δ, hδ, fun j w => ?_⟩, ⟨δ, hδ, fun j w => ?_⟩⟩
    · simp [congrFun (congrFun h.2 a) x]
    all_goals
      obtain ⟨C, hC'⟩ := hC j w
      exact ⟨C, fun t _ x => hC' t (Set.mem_univ t) x⟩

/-- A path along which the whole gauge fixed operator maps the decaying sections onto themselves
is transversely cut out. -/
theorem isRegular_of_surjOn (π : P.Element) {A : ℝ → Form M}
    (h : Set.SurjOn (linearizedOperator P π A) (sections e) (sections e)) : IsRegular P π A :=
  fun w hw => by
    obtain ⟨u, hu, rfl⟩ := h hw
    exact ⟨u, hu, fun _ => rfl⟩

/-- It is enough to ask that the 1-forms in the kernel of the Hessian vanish: the function that
comes with a vanishing 1-form is parallel. -/
theorem isNondegenerate_iff (π : P.Element) {A : Form M} :
    IsNondegenerate P π A ↔ ∀ u, IsSmoothPair u → hessian P π A u = 0 → u.2 = 0 := by
  refine ⟨fun h u hu h0 => (h u hu h0).1, fun h u hu h0 => ⟨h u hu h0, ?_⟩⟩
  have hd (a : Fin 3) (x : M) : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := deriv_zero e a x
  funext a x
  simpa [hessian, extendedHessian, h u hu h0, starCovCurl, hd, Ring.lie_def,
    PerturbationFamily.gradientDeriv] using congrFun (congrFun (congrArg Prod.snd h0) a) x

/-- For a critical point the non-degeneracy condition gives the vanishing of the 1-form part of the
kernel of the Hessian in the slice `d_A^* b = 0`, with no function. -/
theorem IsNondegenerate.eq_zero_of_hessian (π : P.Element) {A b : Form M}
    (h : IsNondegenerate P π A) (hb : IsConnection b)
    (h0 : hessian P π A ((fun _ => 0), b) = 0) : b = 0 :=
  (h ((fun _ => 0), b) ⟨contMDiff_const, fun _ => by simp, hb⟩ h0).1

/-- A small perturbation keeps the trivial connection as the only reducible critical point and
non-degenerate. -/
theorem IsSmall.hasOnlyTrivialReducible {π : P.Element} (h : IsSmall P π) :
    HasOnlyTrivialReducible P π := by
  obtain ⟨r, hr, hall⟩ := h
  exact hall π hr

/-- **The first cohomology of the trivial connection vanishes** for such a perturbation: a coclosed
1-form is zero if its curl and the linearised gradient at the trivial connection cancel.  Without
perturbation these are the harmonic 1-forms. -/
theorem HasOnlyTrivialReducible.eq_zero {π : P.Element} (h : HasOnlyTrivialReducible P π)
    {b : Form M} (hb : IsConnection b) (hdiv : covAdjoint e 0 b = 0)
    (hcurl : starCovCurl e 0 b = -P.gradientDeriv π 0 b) : b = 0 := by
  refine h.2.1.eq_zero_of_hessian P π hb (Prod.ext ?_ (funext fun a => funext fun x => ?_))
  · simp [hessian, extendedHessian, hdiv]
  · have hd : e.deriv a (fun _ => (0 : ℍ[ℝ])) x = 0 := deriv_zero e a x
    simp [hessian, extendedHessian, covDeriv, hcurl, hd, Ring.lie_def]

/-- Non-degeneracy is a property of the gauge class. -/
theorem IsNondegenerate.gaugeTransform [T2Space M] [CompactSpace M] (π : P.Element)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {A : Form M} (hA : IsConnection A) (h : IsNondegenerate P π A) :
    IsNondegenerate P π (InstantonFloer.Closed.gaugeTransform e g A) := by
  intro u hu h0
  have hs := star_mem_gaugeGroup hg
  have h1 : ∀ x w, star (g x) * (g x * w) = w := fun x w => by
    rw [← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
  have h2 : ∀ x w, g x * (star (g x) * w) = w := fun x w => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  obtain ⟨v, hv, huv⟩ : ∃ v : Pair M, IsSmoothPair v ∧ u =
      (fun x => star (g x) * v.1 x * g x, fun a x => star (g x) * v.2 a x * g x) := by
    refine ⟨_, hu.gaugeConj hs, Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)⟩
    all_goals simp [mul_assoc, h1, star_mul_of_mem_gaugeGroup hg]
  subst huv
  rw [hessian_gaugeTransform P π hg hA hv] at h0
  have hz : ∀ x w, star (g x) * w * g x = 0 → w = 0 := fun x w hw => by
    have := congrArg (fun r => g x * r * star (g x)) hw
    simpa [mul_assoc, h2, mul_star_of_mem_gaugeGroup hg] using this
  have h00 : hessian P π A v = 0 := Prod.ext
    (funext fun x => hz x _ (congrFun (congrArg Prod.fst h0) x))
    (funext fun a => funext fun x => hz x _ (congrFun (congrFun (congrArg Prod.snd h0) a) x))
  obtain ⟨hb, hd⟩ := h v hv h00
  refine ⟨by funext a x; simp [hb], funext fun a => funext fun x => ?_⟩
  have hc := congrFun (congrFun hd a) x
  simp only [covDeriv, Pi.zero_apply] at hc ⊢
  rw [deriv_conj_add_lie e hg A hv.1 a x, hc, mul_zero, zero_mul]

/-- A small perturbation is admissible if its irreducible critical points are non-degenerate and
every trajectory is transversely cut out: the reducible critical points are the gauge transforms
of the trivial connection, which is non-degenerate. -/
theorem isAdmissible_iff [T2Space M] [CompactSpace M] (π : P.Element) :
    IsAdmissible P π ↔ IsSmall P π ∧
      (∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) ∧
        HasRegularTrajectories P π (criticalSet P π) := by
  refine ⟨fun h => ⟨h.1, fun A hA _ => h.2.1 A hA, h.2.2⟩, fun h => ⟨h.1, fun A hA => ?_, h.2.2⟩⟩
  by_cases hi : IsIrreducible e A
  · exact h.2.1 A hA hi
  · obtain ⟨h00, hn, hr⟩ := IsSmall.hasOnlyTrivialReducible P h.1
    obtain ⟨g, hg, rfl⟩ := hr A hA hi
    exact IsNondegenerate.gaugeTransform P π hg h00.1 hn

/-- The trivial connection is non-degenerate for an admissible perturbation. -/
theorem IsAdmissible.isNondegenerate_zero {π : P.Element} (h : IsAdmissible P π) :
    IsNondegenerate P π 0 :=
  h.2.1 0 (IsSmall.hasOnlyTrivialReducible P h.1).1

/-- Smallness passes to the perturbations of smaller norm, as does no condition on one
perturbation alone. -/
theorem IsSmall.of_norm_le {π π' : P.Element} (h : IsSmall P π) (hle : P.norm π' ≤ P.norm π) :
    IsSmall P π' := by
  obtain ⟨r, hr, hall⟩ := h
  exact ⟨r, hle.trans_lt hr, hall⟩

/-- **Near zero smallness is no further condition.**  On an integral homology sphere all
perturbations in a ball around zero are small, so there the admissible perturbations are the
generic ones. -/
theorem exists_pos_isAdmissible_iff_isGeneric [T2Space M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ r > 0, ∀ π : P.Element, P.norm π < r →
      IsSmall P π ∧ (IsAdmissible P π ↔ IsGeneric P π) := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨r, hr, h⟩ := FarTopology.InstantonClosed.exists_pos_isSmall P hM
  exact ⟨r, hr, fun π hπ => ⟨h π hπ, and_iff_right (h π hπ)⟩⟩

/-- **The frame is harmless**: the notions depend on the metric alone.  In another frame that is
orthonormal for the same metric, with the same orientation, there are the same perturbations, and
the same of them are small, admissible or generic. -/
theorem exists_isAdmissible_iff_frame [T2Space M] {e' : OrientedFrame o}
    (h : ∀ x, e.transition e' x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ P' : PerturbationFamily e', P'.data = P.data ∧ P'.weight = P.weight ∧
      ∀ (π : P.Element) (π' : P'.Element), π'.1 = π.1 →
        (IsSmall P' π' ↔ IsSmall P π) ∧ (IsAdmissible P' π' ↔ IsAdmissible P π) ∧
          (IsGeneric P' π' ↔ IsGeneric P π) :=
  FurtherNotions.InstantonFloer.exists_rotated h P

/-- The trivial connection is a reducible critical point of every perturbation, small or not: in
the trivial bundle no perturbation has irreducible critical points alone. -/
theorem exists_reducible_critical [Nonempty M] (π : P.Element) :
    ∃ A ∈ criticalSet P π, ¬ IsIrreducible e A := by
  have := P.compactSpace
  refine ⟨0, FarTopology.InstantonClosed.zero_mem_criticalSet P π, fun h => ?_⟩
  have hd : ∀ a x, e.deriv a (fun _ => 1) x = 0 := fun a x => by
    rw [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
    rfl
  have h0 : gaugeTransform e (fun _ => 1) (0 : Form M) = 0 := by
    funext a x
    simp [gaugeTransform, hd]
  exact not_isIrreducible_trivialOrbit (e := e) one_mem_gaugeGroup (by rwa [h0])

/-- The unperturbed critical set is stable under constant gauge transformations. -/
theorem gaugeTransform_const_mem_criticalSet (p : ℍ[ℝ]) (hp : ‖p‖ = 1) {A : Form M}
    (hA : A ∈ criticalSet P P.zero) :
    gaugeTransform e (fun _ => p) A ∈ criticalSet P P.zero := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  rw [criticalSet_zero, Set.mem_ofPred_eq] at hA ⊢
  refine ⟨fun a => ?_, funext fun a => funext fun x => ?_⟩
  · have hf : gaugeTransform e (fun _ => p) A a = fun x => p⁻¹ * A a x * p := by
      funext x
      simp [gaugeTransform, deriv_const]
    refine ⟨?_, fun x => ?_⟩
    · rw [hf]
      exact (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p).contMDiff.comp
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ] p⁻¹).contMDiff.comp (hA.1 a).1))
    · have hn : Quaternion.normSq p = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hp, one_mul]
      rw [hf, Quaternion.inv_def, hn, inv_one, one_smul]
      simp [(hA.1 a).2 x]
      ring
  · rw [starCurvature_gaugeTransform_const e p hp0 A hA.1 a x]
    simp [hA.2]

/-- A trajectory translated in time is a trajectory with the same ends. -/
theorem IsFlowLine.translate [T2Space M] [CompactSpace M] (π : P.Element) {α β : Form M}
    {A : ℝ → Form M} (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (c : ℝ) : IsFlowLine P π α β fun t => A (t + c) :=
  (GaugeAnalysis.Closed.isFlowLine_add_time hα hβ c).2 h

/-- Along a trajectory that is not constant the Chern-Simons functional goes down. -/
theorem IsFlowLine.chernSimons_lt [T2Space M] [CompactSpace M] {α β : Form M} {A : ℝ → Form M}
    (h : IsFlowLine P P.zero α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hne : ∃ t, A t ≠ α) : chernSimons e β < chernSimons e α :=
  GaugeAnalysis.Closed.chernSimons_lt_of_isFlowLine h hα hβ hne

/-- A constant path is a trajectory to no other connection: the ends are its limits. -/
theorem not_isFlowLine_const_of_ne {π : P.Element} {A β : Form M} (hne : β ≠ A) :
    ¬ IsFlowLine P π A β fun _ => A := by
  rintro ⟨-, -, -, -, δ, hδ, h⟩
  obtain ⟨C, hC⟩ := h 0 []
  refine hne (funext fun a => funext fun x => ?_)
  have hlim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -δ < 0 by linarith))).const_mul C
  rw [mul_zero] at hlim
  have hle : ‖A a x - β a x‖ ≤ 0 := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    have h1 := (hC t ht x).2 a
    rw [abs_of_nonneg ht] at h1
    exact h1
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 hle)).symm

end General

/-- A form with a real value is no critical point, although its curvature vanishes. -/
theorem notMem_criticalSet_one :
    (fun a _ => ![(1 : ℍ[ℝ]), 0, 0] a : Form (Manifold.FlatTorus 3)) ∉
      criticalSet constantFamily constantFamily.zero := fun h =>
  not_isConnection_one h.1

/-- For the constant family the Hessian is the extended Hessian at the same connection. -/
theorem hessian_constantFamily :
    ∀ (A : Form (Manifold.FlatTorus 3)) (u : Pair (Manifold.FlatTorus 3)),
      hessian constantFamily constantFamily.zero A u = extendedHessian torusModel A u :=
  hessian_zero constantFamily

/-! ### Degeneracy on the torus -/

/-- The functions of smooth pairs take their values in the Lie algebra: a constant quaternion is
such a function exactly when it is imaginary. -/
theorem isSmoothPair_const_iff :
    ∀ q : ℍ[ℝ], IsSmoothPair ((fun _ => q), (0 : Form (Manifold.FlatTorus 3))) ↔ q.re = 0 :=
  fun _ => ⟨fun h => h.2.1 0, fun hq => ⟨contMDiff_const, fun _ => hq, isConnection_zero⟩⟩

/-- The trivial connection of the torus is degenerate: constant 1-forms are harmonic. -/
theorem not_isNondegenerate_zero (π : constantFamily.Element) :
    ¬ IsNondegenerate constantFamily π 0 := by
  intro h
  have hu : IsSmoothPair ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]), constForm ![qi, 0, 0]) :=
    ⟨contMDiff_const, fun _ => by simp, isConnection_qi⟩
  have h0 : hessian constantFamily π 0 (0, constForm ![qi, 0, 0]) = 0 := by
    change extendedHessian torusModel 0 ((fun _ => 0), constForm ![qi, 0, 0]) +
      ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]), constantFamily.gradientDeriv π 0 _) = 0
    rw [extendedHessian_zero_const, gradientDeriv_constantFamily]
    simp
  have h1 := congrFun (congrFun (h _ hu h0).1 0) (0 : Manifold.FlatTorus 3)
  simp [constForm, imUnit_ne_zero] at h1

/-- The connection `(i, 0, 0)` is degenerate as well, by the 1-form `(i, 0, 0)`. -/
theorem not_isNondegenerate_constForm_i (π : constantFamily.Element) :
    ¬ IsNondegenerate constantFamily π (constForm ![qi, 0, 0]) := by
  intro h
  have hu : IsSmoothPair ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]), constForm ![qi, 0, 0]) :=
    ⟨contMDiff_const, fun _ => by simp, isConnection_qi⟩
  have h0 : hessian constantFamily π (constForm ![qi, 0, 0]) (0, constForm ![qi, 0, 0]) = 0 := by
    change extendedHessian torusModel (constForm ![qi, 0, 0]) (0, constForm ![qi, 0, 0]) +
      ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]), constantFamily.gradientDeriv π _ _) = 0
    rw [gradientDeriv_constantFamily]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint, torusModel_frameDivergence]
    · fin_cases a <;>
        simp [extendedHessian, covDeriv, starCovCurl, torusModel_structureFunction] <;>
        simp [constForm]
  have h1 := congrFun (congrFun (h _ hu h0).1 0) (0 : Manifold.FlatTorus 3)
  simp [constForm, imUnit_ne_zero] at h1

/-- On the torus the trivial connection is degenerate, so it is no only reducible point. -/
theorem not_hasOnlyTrivialReducible_torus (π : constantFamily.Element) :
    ¬ HasOnlyTrivialReducible constantFamily π :=
  fun h => not_isNondegenerate_zero π h.2.1

/-- No perturbation of the family is small on the torus. -/
theorem not_isSmall_torus (π : constantFamily.Element) : ¬ IsSmall constantFamily π :=
  fun h => not_isNondegenerate_zero π (IsSmall.hasOnlyTrivialReducible constantFamily h).2.1

/-- **The reducible critical points count.**  On the torus there are no others, and no perturbation
of the family is generic or admissible, as the trivial connection is degenerate. -/
theorem not_isGeneric_torus (π : constantFamily.Element) :
    (∀ A ∈ criticalSet constantFamily π, ¬ IsIrreducible torusModel A) ∧
      ¬ IsGeneric constantFamily π ∧ ¬ IsAdmissible constantFamily π := by
  have hgen : ¬ IsGeneric constantFamily π := fun h => not_isNondegenerate_zero π
    (h.1 0 (FarTopology.InstantonClosed.zero_mem_criticalSet constantFamily π))
  refine ⟨fun A hA => not_isIrreducible_of_flat_torus hA.1 ?_, hgen, fun h => hgen h.2⟩
  have := hA.2
  rwa [vectorField, gradient_constantFamily, add_zero] at this

/-! ### Exponential decay and regularity -/

/-- A constant non-zero path is not exponentially small for positive times. -/
theorem not_isExpSmall_const :
    ¬ IsExpSmall torusModel (Set.Ici 0)
      (fun _ : ℝ => ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]),
        (fun a _ => ![SingularInstanton.imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)))) := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨C, hC⟩ := h 0 []
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ C * Real.exp (-δ * |t|) := fun t ht => by
    have := (hC t ht (0 : Manifold.FlatTorus 3)).2 0
    simpa [OrientedFrame.iteratedDeriv, constForm, norm_imUnit] using this
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) atTop (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
  have := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, h1⟩)
  linarith

/-- A constant non-zero path of functions is not exponentially small for positive times. -/
theorem not_isExpSmall_const_fun :
    ¬ IsExpSmall torusModel (Set.Ici 0)
      (fun _ : ℝ => ((fun _ => SingularInstanton.imUnit 0 : Manifold.FlatTorus 3 → ℍ[ℝ]),
        (0 : Form (Manifold.FlatTorus 3)))) := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨C, hC⟩ := h 0 []
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ C * Real.exp (-δ * |t|) := fun t ht => by
    have := (hC t ht (0 : Manifold.FlatTorus 3)).1
    simpa [OrientedFrame.iteratedDeriv, norm_imUnit] using this
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) atTop (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
  have := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, h1⟩)
  linarith

/-- Along the constant path at `(i, 0, 0)` the linearised operator sends the constant function `j`
to minus the 1-form `(2k, 0, 0)`. -/
theorem linearizedOperator_const :
    linearizedOperator constantFamily constantFamily.zero
        (fun _ => (fun a _ => ![SingularInstanton.imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)))
        (fun _ => ((fun _ => SingularInstanton.imUnit 1 : Manifold.FlatTorus 3 → ℍ[ℝ]), 0)) 0 =
      -((0, fun a _ => ![(2 : ℝ) • SingularInstanton.imUnit 2, 0, 0] a) :
        Pair (Manifold.FlatTorus 3)) := by
  have ht : timeDeriv (fun _ : ℝ => ((fun _ => qj : Manifold.FlatTorus 3 → ℍ[ℝ]),
      (0 : Form (Manifold.FlatTorus 3)))) 0 = 0 := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;> simp [timeDeriv]
  rw [linearizedOperator, ht, hessian_zero]
  exact (congrArg ((0 : Pair (Manifold.FlatTorus 3)) - ·) extendedHessian_function).trans
    (zero_sub _)

/-- A bump function of time. -/
def timeBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

theorem iteratedDeriv_timeBump_smul (p : ℍ[ℝ]) (j : ℕ) :
    ∀ t : ℝ, deriv^[j] (fun s => timeBump s • p) t = (deriv^[j] timeBump t) • p := by
  have hd : ∀ n, ContDiff ℝ ∞ (deriv^[n] (timeBump : ℝ → ℝ)) := fun n =>
    timeBump.contDiff.iterate_deriv n
  induction j with
  | zero => exact fun t => rfl
  | succ j ih =>
    intro t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih]
    exact ((((hd j).differentiable (by simp)) t).hasDerivAt.smul_const p).deriv

/-- The path which is the constant form `(i, 0, 0)` switched on for a while. -/
def switchedForm : PairPath (Manifold.FlatTorus 3) :=
  fun t => (0, constForm ![timeBump t • qi, 0, 0])

theorem switchedForm_mem_sections : switchedForm ∈ sections torusModel := by
  have ht : ∀ j, timeDeriv^[j] switchedForm =
      fun t => (0, constForm ![(deriv^[j] timeBump t) • qi, 0, 0]) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      refine Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => ?_)
      fin_cases a
      · simp only [timeDeriv, constForm, Fin.zero_eta, Matrix.cons_val_zero]
        have e := iteratedDeriv_timeBump_smul qi (j + 1) t
        rw [Function.iterate_succ_apply', funext (iteratedDeriv_timeBump_smul qi j)] at e
        exact e
      all_goals simp [timeDeriv, constForm]
  have hw : ∀ (w : List (Fin 3)) (p : ℍ[ℝ]) (x : Manifold.FlatTorus 3),
      ‖torusModel.iteratedDeriv w (fun _ => p) x‖ ≤ ‖p‖ := fun w => by
    induction w with
    | nil => exact fun p x => le_rfl
    | cons c v ih =>
      intro p x
      have e : torusModel.iteratedDeriv v (fun _ => p) =
          fun y => torusModel.iteratedDeriv v (fun _ => p) y := rfl
      cases v with
      | nil =>
        change ‖torusModel.deriv c (fun _ => p) x‖ ≤ ‖p‖
        simp [torusModel_deriv_const]
      | cons d v' =>
        have hz : ∀ v'' : List (Fin 3), ∀ d', torusModel.iteratedDeriv (d' :: v'')
            (fun _ => p) = fun _ => 0 := fun v'' => by
          induction v'' with
          | nil => exact fun d' => funext fun y => torusModel_deriv_const d' p y
          | cons e' v''' ih' =>
            intro d'
            change torusModel.deriv d' (torusModel.iteratedDeriv (e' :: v''') fun _ => p) = _
            rw [ih']
            exact funext fun y => torusModel_deriv_const d' 0 y
        rw [hz (d :: v') c]
        simp
  have hcd : ∀ n, ContDiff ℝ ∞ (deriv^[n] (timeBump : ℝ → ℝ)) := fun n =>
    timeBump.contDiff.iterate_deriv n
  refine ⟨contMDiff_const, fun a => ?_, fun t x => ⟨by simp [switchedForm],
    fun a => by fin_cases a <;> simp [switchedForm, constForm]⟩, 1, one_pos, fun j w => ?_⟩
  · fin_cases a
    · exact ((timeBump.contDiff.smul contDiff_const).contMDiff).comp contMDiff_fst
    all_goals exact contMDiff_const
  · -- the derivatives of the bump function vanish outside `[-2, 2]` and are bounded there
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      ((hcd j).continuous.continuousOn)
    refine ⟨(max C 0) * Real.exp 2, fun t _ x => ?_⟩
    have hb : |deriv^[j] (timeBump : ℝ → ℝ) t| ≤ (max C 0) * Real.exp 2 * Real.exp (-1 * |t|) := by
      by_cases htI : t ∈ Set.Icc (-2 : ℝ) 2
      · have h2 : |t| ≤ 2 := abs_le.2 htI
        rw [mul_assoc, ← Real.exp_add]
        refine (hC t htI).trans ?_
        exact (le_max_left C 0).trans
          (le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (by linarith)))
      · have hz : ∀ n, deriv^[n] (timeBump : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
          intro n
          induction n with
          | zero =>
            filter_upwards [(isClosed_Icc (a := (-2 : ℝ)) (b := 2)).isOpen_compl.mem_nhds htI]
              with s hs
            refine timeBump.zero_of_le_dist ?_
            rw [dist_zero_right, Real.norm_eq_abs]
            by_contra hlt
            exact hs (abs_le.1 (le_of_lt (not_le.1 hlt)))
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            refine ih.deriv.trans (Eventually.of_forall fun s => ?_)
            simp
        rw [(hz j).eq_of_nhds]
        simp only [Pi.zero_apply, abs_zero]
        positivity
    rw [ht]
    refine ⟨?_, fun a => ?_⟩
    · refine (hw w 0 x).trans ?_
      simp only [norm_zero]
      positivity
    · refine (hw w _ x).trans ?_
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      · change ‖(deriv^[j] (timeBump : ℝ → ℝ) t) • qi‖ ≤ _
        rw [norm_smul, norm_imUnit, mul_one]
        exact hb
      all_goals
        change ‖(0 : ℍ[ℝ])‖ ≤ _
        rw [norm_zero]
        positivity

/-- The flat form `(i, 0, 0)` switched on for a while approaches the trivial connection at both
ends, but it moves where the vector field vanishes: it is no trajectory. -/
theorem not_isFlowLine_switchedForm :
    ¬ IsFlowLine constantFamily constantFamily.zero 0 0 (fun t => (switchedForm t).2) := by
  rintro ⟨-, -, h, -⟩
  have hd : ∀ t : ℝ, deriv (fun s => timeBump s • qi) t = 0 := fun t => by
    have h1 := h t 0 (0 : Manifold.FlatTorus 3)
    simpa [switchedForm, vectorField, gradient_constantFamily, starCurvature, constForm,
      torusModel_structureFunction, torusModel_deriv_const] using h1
  have hdiff : Differentiable ℝ fun s => timeBump s • qi :=
    ((timeBump.contDiff (n := 1)).smul contDiff_const).differentiable one_ne_zero
  have e := is_const_of_deriv_eq_zero hdiff hd 0 3
  rw [timeBump.one_of_mem_closedBall (by simp [timeBump]),
    timeBump.zero_of_le_dist (by simp [timeBump]; norm_num), one_smul, zero_smul] at e
  exact imUnit_ne_zero 0 e

/-- The mean over the torus of the `i`-coefficient of the first component of a 1-form. -/
def meanValue (b : Form (Manifold.FlatTorus 3)) : ℝ :=
  ∫ x, (b 0 x).imI ∂Manifold.FlatTorus.haar 3

/-- The imaginary `i`-coefficient as a continuous linear map. -/
def imIMap : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun q => q.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      ℍ[ℝ] →ₗ[ℝ] ℝ)

theorem imIMap_qi : imIMap qi = 1 := rfl

/-- The constant trajectory at the trivial connection of the torus is not transversely cut out:
the switched on harmonic form is not hit. -/
theorem not_isRegular_torus :
    ¬ IsRegular constantFamily constantFamily.zero
      (fun _ => (0 : Form (Manifold.FlatTorus 3))) := by
  intro h
  obtain ⟨u, ⟨hu1, hu2, -, δ, hδ, hexp⟩, hu⟩ := h _ switchedForm_mem_sections
  let F : ℝ → Manifold.FlatTorus 3 → ℝ := fun t x => imIMap ((u t).2 0 x)
  -- the pull-backs to the space of times and `ℝ³`
  have hG : ∀ a, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      imIMap ((u p.1).2 a (Manifold.FlatTorus.proj p.2)) := fun a => by
    refine imIMap.contDiff.comp ?_
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (u p.1).2 a (Manifold.FlatTorus.proj p.2) :=
      (hu2 a).comp (contMDiff_fst.prodMk
        ((Manifold.FlatTorus.contMDiff_proj ∞).comp contMDiff_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact h1.contDiff
  have hslice : ∀ a t, ContDiff ℝ 1 ((fun x => imIMap ((u t).2 a x)) ∘ Manifold.FlatTorus.proj) :=
    fun a t => ((hG a).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hslice0 : ∀ t, ContDiff ℝ 1
      ((fun x => imIMap ((u t).1 x)) ∘ Manifold.FlatTorus.proj) := fun t => by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (u t).1 x) :=
      hu1.comp (contMDiff_const.prodMk contMDiff_id)
    exact (imIMap.contDiff.comp
      ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).1 h1)).of_le (by simp)
  have hcomp : ∀ a (f : Manifold.FlatTorus 3 → ℍ[ℝ]),
      ContDiff ℝ 1 (f ∘ Manifold.FlatTorus.proj) → ∀ x,
      imIMap (torusModel.deriv a f x) =
        Manifold.frameDeriv Manifold.FlatTorus.torusFrame a (fun y => imIMap (f y)) x :=
    fun a f hf x => (Manifold.FlatTorus.frameDeriv_torusFrame_clm_comp imIMap hf a x).symm
  have hq : ∀ a t, ContDiff ℝ 1 ((fun x => (u t).2 a x) ∘ Manifold.FlatTorus.proj) := fun a t =>
    ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).1
      ((hu2 a).comp (contMDiff_const.prodMk contMDiff_id))).of_le (by simp)
  have hq0 : ∀ t, ContDiff ℝ 1 ((fun x => (u t).1 x) ∘ Manifold.FlatTorus.proj) := fun t =>
    ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).1
      (hu1.comp (contMDiff_const.prodMk contMDiff_id))).of_le (by simp)
  -- the equation in the first component
  have heq : ∀ t x, deriv (fun s => (u s).2 0 x) t =
      timeBump t • qi + (torusModel.deriv 0 (u t).1 x + (torusModel.deriv 1 ((u t).2 2) x -
        torusModel.deriv 2 ((u t).2 1) x)) := by
    intro t x
    have h1 := congrFun (congrFun (hu t) 0) x
    change deriv (fun s => (u s).2 0 x) t -
      ((extendedHessian torusModel 0 (u t)).2 0 x +
        constantFamily.gradientDeriv constantFamily.zero 0 (u t).2 0 x) = timeBump t • qi at h1
    rw [gradientDeriv_constantFamily] at h1
    simp [extendedHessian, covDeriv, starCovCurl, torusModel_structureFunction] at h1
    linear_combination (norm := module) h1
  have hdF : ∀ t x, HasDerivAt (fun s => F s x) (deriv (fun s => F s x) t) t := fun t x => by
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    exact ((((hG 0).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
      t).hasDerivAt
  -- the derivative of `F` in time, and its mean
  have hdF' : ∀ t x, deriv (fun s => F s x) t = timeBump t +
      (Manifold.frameDeriv Manifold.FlatTorus.torusFrame 0 (fun y => imIMap ((u t).1 y)) x +
        (Manifold.frameDeriv Manifold.FlatTorus.torusFrame 1 (fun y => imIMap ((u t).2 2 y)) x -
          Manifold.frameDeriv Manifold.FlatTorus.torusFrame 2
            (fun y => imIMap ((u t).2 1 y)) x)) := by
    intro t x
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    have hd : DifferentiableAt ℝ (fun s => (u s).2 0 (Manifold.FlatTorus.proj z)) t := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞
          fun s => (u s).2 0 (Manifold.FlatTorus.proj z) :=
        (hu2 0).comp (contMDiff_id.prodMk contMDiff_const)
      exact (h2.contDiff.differentiable (by simp)) t
    change deriv (imIMap ∘ fun s => (u s).2 0 (Manifold.FlatTorus.proj z)) t = _
    rw [(imIMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv, heq]
    simp only [map_add, map_sub, map_smul, hcomp 0 (u t).1 (hq0 t), hcomp 1 _ (hq 2 t),
      hcomp 2 _ (hq 1 t)]
    simp [imIMap_qi]
  -- bounds from exponential decay
  obtain ⟨C₁, hC₁⟩ := hexp 1 []
  have hbound : ∀ t x, |deriv (fun s => F s x) t| ≤ ‖imIMap‖ * max C₁ 0 := by
    intro t x
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    have hd : DifferentiableAt ℝ (fun s => (u s).2 0 (Manifold.FlatTorus.proj z)) t := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞
          fun s => (u s).2 0 (Manifold.FlatTorus.proj z) :=
        (hu2 0).comp (contMDiff_id.prodMk contMDiff_const)
      exact (h2.contDiff.differentiable (by simp)) t
    change |deriv (imIMap ∘ fun s => (u s).2 0 (Manifold.FlatTorus.proj z)) t| ≤ _
    rw [(imIMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv, ← Real.norm_eq_abs]
    refine (imIMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h3 := (hC₁ t (Set.mem_univ t) (Manifold.FlatTorus.proj z)).2 0
    refine h3.trans ?_
    calc C₁ * Real.exp (-δ * |t|) ≤ max C₁ 0 * Real.exp (-δ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₁ 0 * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])) (le_max_right _ _)
      _ = max C₁ 0 := mul_one _
  have hcont : ∀ t, Continuous (F t) := fun t => by
    exact (Manifold.FlatTorus.isQuotientMap_proj.continuous_iff).2 (hslice 0 t).continuous
  have hint : ∀ {f : Manifold.FlatTorus 3 → ℝ}, Continuous f →
      Integrable f (Manifold.FlatTorus.haar 3) := fun hf =>
    (Manifold.FlatTorus.memLp_haar_of_continuous hf 1).integrable le_rfl
  have hm : ∀ t, HasDerivAt (fun s => meanValue (u s).2) (timeBump t) t := by
    intro t
    have hc : ∀ a {f : Manifold.FlatTorus 3 → ℝ}, ContDiff ℝ 1 (f ∘ Manifold.FlatTorus.proj) →
        Continuous (Manifold.frameDeriv Manifold.FlatTorus.torusFrame a f) := fun a _ hf =>
      Manifold.FlatTorus.continuous_frameDeriv_torusFrame hf a
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := Manifold.FlatTorus.haar 3) (F := F) (F' := fun s x => deriv (fun r => F r x) s)
      (bound := fun _ => ‖imIMap‖ * max C₁ 0) (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable) (hint (hcont t))
      (by
        refine Continuous.aestronglyMeasurable ?_
        simp only [hdF']
        exact continuous_const.add ((hc 0 (hslice0 t)).add
          ((hc 1 (hslice 2 t)).sub (hc 2 (hslice 1 t)))))
      (Eventually.of_forall fun x s _ => by rw [Real.norm_eq_abs]; exact hbound s x)
      (integrable_const _) (Eventually.of_forall fun x s _ => hdF s x)
    refine key.2.congr_deriv ?_
    simp only [hdF']
    have h0 := Manifold.FlatTorus.integral_frameDeriv_torusFrame (hslice0 t) 0
    have h1 := Manifold.FlatTorus.integral_frameDeriv_torusFrame (hslice 2 t) 1
    have h2 := Manifold.FlatTorus.integral_frameDeriv_torusFrame (hslice 1 t) 2
    have i12 : Integrable (fun x =>
        Manifold.frameDeriv Manifold.FlatTorus.torusFrame 1 (fun y => imIMap ((u t).2 2 y)) x -
          Manifold.frameDeriv Manifold.FlatTorus.torusFrame 2 (fun y => imIMap ((u t).2 1 y)) x)
        (Manifold.FlatTorus.haar 3) :=
      (hint (hc 1 (hslice 2 t))).sub (hint (hc 2 (hslice 1 t)))
    have i012 : Integrable (fun x =>
        Manifold.frameDeriv Manifold.FlatTorus.torusFrame 0 (fun y => imIMap ((u t).1 y)) x +
          (Manifold.frameDeriv Manifold.FlatTorus.torusFrame 1 (fun y => imIMap ((u t).2 2 y)) x -
            Manifold.frameDeriv Manifold.FlatTorus.torusFrame 2 (fun y => imIMap ((u t).2 1 y)) x))
        (Manifold.FlatTorus.haar 3) :=
      (hint (hc 0 (hslice0 t))).add i12
    rw [integral_add (integrable_const _) i012, integral_add (hint (hc 0 (hslice0 t))) i12,
      integral_sub (hint (hc 1 (hslice 2 t))) (hint (hc 2 (hslice 1 t))), h0, h1, h2]
    simp
  -- the mean is small at both ends
  obtain ⟨C₀, hC₀⟩ := hexp 0 []
  have hsmall : ∀ t, |meanValue (u t).2| ≤ ‖imIMap‖ * (max C₀ 0) * Real.exp (-δ * |t|) := by
    intro t
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    refine (imIMap.le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact ((hC₀ t (Set.mem_univ t) x).2 0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop →
      Tendsto (fun t => meanValue (u t).2) l (𝓝 0) := by
    intro l hl
    refine squeeze_zero_norm (fun t => hsmall t) ?_
    have := (Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg
      (neg_lt_zero.2 hδ))).const_mul (‖imIMap‖ * max C₀ 0)
    simpa using this
  have hmono : Monotone fun t => meanValue (u t).2 :=
    monotone_of_hasDerivAt_nonneg hm fun t => timeBump.nonneg
  have hzero : ∀ t, meanValue (u t).2 = 0 := fun t => le_antisymm
    (hmono.ge_of_tendsto (hlim tendsto_abs_atTop_atTop) t)
    (hmono.le_of_tendsto (hlim tendsto_abs_atBot_atTop) t)
  have h1 : timeBump (0 : ℝ) = (0 : ℝ) := by
    have h2 := hm 0
    simp only [hzero] at h2
    exact h2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [timeBump.one_of_mem_closedBall (by simp [timeBump])] at h1
  norm_num at h1

/-- Not every trajectory between trivial connections of the torus is transversely cut out. -/
theorem not_hasRegularTrajectories_torus :
    ¬ HasRegularTrajectories constantFamily constantFamily.zero
      {(0 : Form (Manifold.FlatTorus 3))} := fun h =>
  not_isRegular_torus (h 0 rfl 0 rfl _ ((isFlowLine_const_iff constantFamily _ 0).2
    ⟨isConnection_zero, by simp [vectorField, gradient_constantFamily, starCurvature_zero]⟩))

/-! ### A trajectory over the three-sphere -/

/-- A path of constant multiples of `(i, j, k)` is exponentially small as soon as the multiples
and their derivatives are. -/
theorem isExpSmall_smul_imUnit {S : Set ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ j, ∃ C : ℝ, ∀ t ∈ S, |deriv^[j] g t| ≤ C * Real.exp (-2 * |t|)) :
    IsExpSmall sphereModel S fun t =>
      ((0 : RoundThree → ℍ[ℝ]),
        (fun a _ => g t • SingularInstanton.imUnit a : Form RoundThree)) := by
  have ht : ∀ j, timeDeriv^[j] (fun t =>
      ((0 : RoundThree → ℍ[ℝ]),
        (fun a _ => g t • SingularInstanton.imUnit a : Form RoundThree))) =
      fun t => ((0 : RoundThree → ℍ[ℝ]),
        fun a _ => deriv^[j] g t • SingularInstanton.imUnit a) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      refine Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => ?_)
      rw [Function.iterate_succ_apply']
      exact deriv_smul_const (((hg.iterate_deriv j).differentiable (by simp)) t) _
  have hw : ∀ (w : List (Fin 3)) (q : ℍ[ℝ]) (x : RoundThree),
      ‖sphereModel.iteratedDeriv w (fun _ => q) x‖ ≤ ‖q‖ := by
    suffices ∀ (w : List (Fin 3)) (q : ℍ[ℝ]), ∃ r : ℍ[ℝ], ‖r‖ ≤ ‖q‖ ∧
        sphereModel.iteratedDeriv w (fun _ : RoundThree => q) = fun _ => r by
      intro w q x
      obtain ⟨r, hr, he⟩ := this w q
      rwa [he]
    intro w q
    induction w with
    | nil => exact ⟨q, le_rfl, rfl⟩
    | cons c v ih =>
      obtain ⟨r, -, he⟩ := ih
      refine ⟨0, by simp, funext fun y => ?_⟩
      change sphereModel.deriv c (sphereModel.iteratedDeriv v fun _ => q) y = 0
      rw [he]
      exact deriv_constForm sphereModel ![r, r, r] c 0 y
  refine ⟨2, two_pos, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := h j
  refine ⟨C, fun t htS x => ?_⟩
  rw [ht]
  have hb := (abs_nonneg _).trans (hC t htS)
  refine ⟨(hw w 0 x).trans (by simpa using hb), fun a => (hw w _ x).trans ?_⟩
  exact ((norm_smul (deriv^[j] g t) (SingularInstanton.imUnit a)).trans
    (by rw [norm_imUnit, mul_one, Real.norm_eq_abs])).trans_le (hC t htS)

/-- The radial instanton is a trajectory from `(i, j, k)` to the trivial connection: trajectories
run along `*F_A`, the direction in which the functional decreases. -/
theorem isFlowLine_sphereInstanton :
    IsFlowLine sphereFamily sphereFamily.zero sphereMaurerCartan 0 sphereInstanton := by
  refine ⟨fun t a => ⟨contMDiff_const, fun x => by simp [sphereInstanton, re_imUnit]⟩, fun a => ?_,
    fun t a x => ?_, ?_, ?_⟩
  · exact ((contDiff_instantonProfile.smul contDiff_const).contMDiff).comp contMDiff_fst
  · rw [(hasDerivAt_sphereInstanton t a x).deriv]
    simp [vectorField, gradient_zero]
  · have he : (fun t => ((0 : RoundThree → ℍ[ℝ]), sphereInstanton t - sphereMaurerCartan)) =
        fun t => ((0 : RoundThree → ℍ[ℝ]),
          (fun a _ => (instantonProfile t - 1) • SingularInstanton.imUnit a :
            Form RoundThree)) := by
      funext t
      simp [sphereInstanton, sphereMaurerCartan, sub_smul, funext_iff]
    rw [he]
    refine isExpSmall_smul_imUnit (contDiff_instantonProfile.sub contDiff_const) fun j => ?_
    cases j with
    | zero =>
      refine ⟨1, fun t ht => ?_⟩
      have h1 := instantonProfile_mem_Ioo t
      rw [Function.iterate_zero_apply, abs_of_neg (sub_neg.2 h1.2), neg_sub, one_mul,
        abs_of_nonpos (Set.mem_Iic.1 ht), neg_mul, mul_neg, neg_neg]
      exact one_sub_instantonProfile_le t
    | succ j =>
      obtain ⟨C, hC⟩ := exists_bound_iterate_deriv_instantonProfile j
      refine ⟨C, fun t _ => ?_⟩
      rw [Function.iterate_succ_apply, deriv_sub_const_fun, ← Function.iterate_succ_apply]
      exact hC t
  · have he : (fun t => ((0 : RoundThree → ℍ[ℝ]), sphereInstanton t - 0)) =
        fun t => ((0 : RoundThree → ℍ[ℝ]),
        (fun a _ => instantonProfile t • SingularInstanton.imUnit a : Form RoundThree)) := by
      funext t
      rw [sub_zero]
      rfl
    rw [he]
    refine isExpSmall_smul_imUnit contDiff_instantonProfile fun j => ?_
    cases j with
    | zero =>
      refine ⟨1, fun t ht => ?_⟩
      rw [Function.iterate_zero_apply, abs_of_pos (instantonProfile_mem_Ioo t).1, one_mul,
        abs_of_nonneg (Set.mem_Ici.1 ht), neg_mul]
      exact instantonProfile_le t
    | succ j =>
      obtain ⟨C, hC⟩ := exists_bound_iterate_deriv_instantonProfile j
      exact ⟨C, fun t _ => hC t⟩

/-- The radial instanton with time reversed is no trajectory. -/
theorem not_isFlowLine_sphereInstanton_reverse :
    ¬ IsFlowLine sphereFamily sphereFamily.zero 0 sphereMaurerCartan
      (fun t => sphereInstanton (-t)) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 4)) (x := 0)
    (r := 1) |>.2 zero_le_one
  have h0 := h 0 0 ⟨x, hx⟩
  rw [deriv_comp_neg (f := fun s => sphereInstanton s 0 ⟨x, hx⟩),
    (hasDerivAt_sphereInstanton _ 0 _).deriv] at h0
  simp only [neg_zero, vectorField, gradient_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h0
  rw [show sphereInstanton 0 = (fun b _ => instantonProfile 0 • SingularInstanton.imUnit b :
    Form RoundThree) from rfl, starCurvature_sphereModel_const, ← neg_smul] at h0
  have := smul_left_injective ℝ (imUnit_ne_zero 0) h0
  norm_num [instantonProfile] at this

/-- The trivial connection of the three-sphere is non-degenerate although its Hessian kills the
constant function `i`: non-degeneracy is injectivity only across the gauge orbit. -/
theorem exists_kernel_isNondegenerate_sphere :
    IsNondegenerate sphereFamily sphereFamily.zero (0 : Form RoundThree) ∧
      ∃ u, IsSmoothPair u ∧ hessian sphereFamily sphereFamily.zero (0 : Form RoundThree) u = 0 ∧
        u.1 ≠ 0 := by
  refine ⟨GaugeAnalysis.isNondegenerate_zero_sphere _, ((fun _ => SingularInstanton.imUnit 0), 0),
    ⟨contMDiff_const, fun _ => re_imUnit 0, fun _ => ⟨contMDiff_const, fun _ => rfl⟩⟩, ?_,
    fun h => ?_⟩
  · have hd : ∀ a x, sphereModel.deriv a (fun _ : RoundThree => SingularInstanton.imUnit 0) x = 0 :=
      fun a x => deriv_constForm sphereModel ![SingularInstanton.imUnit 0, 0, 0] a 0 x
    rw [hessian_zero]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint]
    · simp [extendedHessian, covDeriv, starCovCurl, hd]
  · obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 4)) (x := 0)
      (r := 1) |>.2 zero_le_one
    exact imUnit_ne_zero 0 (congrFun h ⟨x, hx⟩)

/-- The constant cylinder functions of the three-sphere are small and generic. -/
theorem isGeneric_sphere (π : sphereFamily.Element) :
    HasOnlyTrivialReducible sphereFamily π ∧ IsSmall sphereFamily π ∧ IsGeneric sphereFamily π :=
  ⟨GaugeAnalysis.hasOnlyTrivialReducible_sphereFamily π, GaugeAnalysis.isSmall_sphereFamily π,
    (GaugeAnalysis.isAdmissible_sphereFamily π).2⟩

/-- The constant trajectory at the trivial connection of the three-sphere is transversely cut out,
though its linearised operator with the gauge fixing is not onto. -/
theorem isRegular_sphere_not_surjOn :
    IsRegular sphereFamily sphereFamily.zero (fun _ => (0 : Form RoundThree)) ∧
      ¬ Set.SurjOn
        (linearizedOperator sphereFamily sphereFamily.zero fun _ => (0 : Form RoundThree))
        (sections sphereModel) (sections sphereModel) :=
  have : Nonempty RoundThree := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  ⟨GaugeAnalysis.isRegular_zero_sphere sphereFamily.zero,
    GaugeAnalysis.InstantonClosed.not_surjOn_linearizedOperator_trivial _ _⟩

/-- Every constant cylinder function of the three-sphere is admissible, and some trajectory of it,
the radial instanton, is not constant and is transversely cut out. -/
theorem isAdmissible_sphere :
    (∀ π : sphereFamily.Element, IsAdmissible sphereFamily π) ∧
      IsRegular sphereFamily sphereFamily.zero sphereInstanton :=
  ⟨GaugeAnalysis.isAdmissible_sphereFamily, by
    refine GaugeAnalysis.isRegular_of_isFlowLine_sphere ⟨fun a => ⟨contMDiff_const, fun x => ?_⟩, ?_⟩
      (GaugeAnalysis.hasOnlyTrivialReducible_sphereFamily _).1 isFlowLine_sphereInstanton
    · simp [re_imUnit]
    · funext a x
      have h := starCurvature_sphereModel_const 1 a x
      simp only [one_smul, one_pow, sub_self, mul_zero, zero_smul] at h
      simpa [vectorField, gradient_zero, sphereMaurerCartan] using h⟩

/-- Of the connections `c (i, j, k)` on the three-sphere those with `c = 0` and `c = 1` are
critical, and the linearisation there multiplies the form `(i, j, k)` by `2 (2c - 1)`. -/
theorem criticalSet_hessian_sphere_const (c : ℝ) :
    ((fun a _ => c • SingularInstanton.imUnit a : Form RoundThree) ∈
        criticalSet sphereFamily sphereFamily.zero ↔ c = 0 ∨ c = 1) ∧
      hessian sphereFamily sphereFamily.zero (fun a _ => c • SingularInstanton.imUnit a)
          (0, sphereMaurerCartan) =
        ((0 : RoundThree → ℍ[ℝ]), (2 * (2 * c - 1)) • sphereMaurerCartan) :=
  ⟨GaugeAnalysis.const_mem_criticalSet_sphereFamily_iff _ c, GaugeAnalysis.hessian_sphereFamily_const _ c⟩

/-- The gauge transform `(i, j, k)` of the trivial connection is non-degenerate, and the function
of some element of the kernel of its Hessian is parallel for it but not constant. -/
theorem exists_kernel_isNondegenerate_maurerCartan :
    IsNondegenerate sphereFamily sphereFamily.zero sphereMaurerCartan ∧
      ∃ u, IsSmoothPair u ∧ hessian sphereFamily sphereFamily.zero sphereMaurerCartan u = 0 ∧
        ∀ x, ∃ a, sphereModel.deriv a u.1 x ≠ 0 := by
  obtain ⟨g, hg, hgA⟩ := GaugeAnalysis.exists_gaugeTransform_eq_frameForm
  obtain ⟨u, hu, hu0, -, hud⟩ := GaugeAnalysis.exists_kernel_sphereMaurerCartan sphereFamily.zero
  have h := IsNondegenerate.gaugeTransform sphereFamily sphereFamily.zero hg
    (A := 0) (fun a => ⟨contMDiff_const, fun _ => rfl⟩)
    (GaugeAnalysis.isNondegenerate_zero_sphere sphereFamily.zero)
  rw [hgA] at h
  exact ⟨h, u, hu, hu0, hud⟩

/-- At the flat connection `(i, 0, 0)` of the torus the Hessian exchanges `j` and `k` with these
signs. -/
theorem hessian_torus_abelian :
    let A : Form (Manifold.FlatTorus 3) := fun a _ => ![SingularInstanton.imUnit 0, 0, 0] a
    let H := hessian constantFamily constantFamily.zero A
    H (0, fun a _ => ![0, SingularInstanton.imUnit 1, 0] a) =
        (0, fun a _ => ![0, 0, (2 : ℝ) • SingularInstanton.imUnit 2] a) ∧
      H (0, fun a _ => ![SingularInstanton.imUnit 1, 0, 0] a) =
          (fun _ => -((2 : ℝ) • SingularInstanton.imUnit 2), 0) ∧
      H (fun _ => SingularInstanton.imUnit 1, 0) =
          (0, fun a _ => ![(2 : ℝ) • SingularInstanton.imUnit 2, 0, 0] a) :=
  GaugeAnalysis.hessian_constantFamily_qi

/-- On waves of the torus, at the trivial connection, the Hessian differentiates with these signs:
with `c, s` the cosine and sine waves, `s` goes to `(2π c, 0, 0)`, the 1-form `(s, 0, 0)` to the
function `-2π c`, and the 1-form `(0, c, s)` to `-2π` times itself. -/
theorem hessian_torus_waves :
    let H := hessian constantFamily constantFamily.zero 0
    let w := phaseForm (SingularInstanton.imUnit 0)
    H (w 2, 0) = (0, fun a q => ![(2 * Real.pi) • w 1 q, 0, 0] a) ∧
      H (0, ![w 2, 0, 0]) = ((-(2 * Real.pi)) • w 1, 0) ∧
      H (0, w) = (0, (-(2 * Real.pi)) • w) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine (hessian_zero constantFamily _ _).trans ?_
  exacts [GaugeAnalysis.extendedHessian_wave_function _,
    GaugeAnalysis.extendedHessian_wave_longitudinal _, GaugeAnalysis.extendedHessian_wave_transverse _]

/-! ### Projective space -/

/-- Over projective space the trivial connection is critical and non-degenerate, but another
reducible connection is critical and no gauge transform of it. -/
theorem not_hasOnlyTrivialReducible_projective
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.signSubgroup)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.signSubgroup)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.signSubgroup))
      (P : PerturbationFamily e),
      0 ∈ criticalSet P P.zero ∧ IsNondegenerate P P.zero 0 ∧
        ¬ HasOnlyTrivialReducible P P.zero := by
  obtain ⟨e, P, h0, hn, -, hnot⟩ := GaugeAnalysis.exists_projectiveSpace_reducible
  exact ⟨e, P, h0, hn, hnot⟩

/-- **Generic but not small.**  Over projective space, in some frame, every constant cylinder
function is generic, and none is small or admissible: the connection of holonomy `-1` is a second
reducible critical point, non-degenerate as well. -/
theorem isGeneric_not_isAdmissible_projective
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.signSubgroup)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.signSubgroup)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.signSubgroup),
      ∀ π : (loopFreeFamily e).Element, IsGeneric (loopFreeFamily e) π ∧
        ¬ IsSmall (loopFreeFamily e) π ∧ ¬ IsAdmissible (loopFreeFamily e) π := by
  obtain ⟨e, he⟩ := FurtherNotions.InstantonFloer.exists_not_isSmall_projective
  exact ⟨e, fun π => ⟨(he π).2, (he π).1, fun h => (he π).1 h.1⟩⟩

/-! ### The Poincaré sphere -/

/-- At an irreducible connection non-degeneracy is injectivity of the Hessian. -/
theorem IsNondegenerate.eq_zero_of_isIrreducible {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [PreconnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
    {P : PerturbationFamily e} {π : P.Element} {A : Form M} (h : IsNondegenerate P π A)
    (hirr : IsIrreducible e A) {u : Pair M} (hu : IsSmoothPair u) (h0 : hessian P π A u = 0) :
    u = 0 :=
  FarTopology.InstantonClosed.eq_zero_of_isNondegenerate P π hirr h hu h0

/-- On the Poincaré sphere, in some frame, every constant cylinder function is small and has an
irreducible critical point, and every critical point is non-degenerate. -/
theorem exists_isNondegenerate_irreducible_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element,
        IsSmall (loopFreeFamily e) π ∧
          (∀ A ∈ criticalSet (loopFreeFamily e) π, IsNondegenerate (loopFreeFamily e) π A) ∧
            ∃ A ∈ criticalSet (loopFreeFamily e) π, IsIrreducible e A := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  refine ⟨e, fun π => ⟨(he π).1, (he π).2.1, ?_⟩⟩
  obtain ⟨⟨_, B, -⟩⟩ := (he π).2.2
  exact ⟨B.1, B.2.1, B.2.2⟩

/-- On the Poincaré sphere, in some frame, every constant cylinder function is admissible and
generic, and has an irreducible critical point: a generator of the complex. -/
theorem exists_isAdmissible_irreducible_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element,
        IsAdmissible (loopFreeFamily e) π ∧ IsGeneric (loopFreeFamily e) π ∧
          ∃ A ∈ criticalSet (loopFreeFamily e) π, IsIrreducible e A := by
  obtain ⟨e, he⟩ := FurtherNotions.InstantonFloer.exists_isAdmissible_poincare
  exact ⟨e, fun π => ⟨(he π).1, (he π).1.2, (he π).2⟩⟩

/-! ### The empty manifold -/

/-- On the empty manifold every critical point is non-degenerate. -/
theorem isNondegenerate_empty (π : emptyFamily.Element) (A : Form EmptyThreeManifold) :
    IsNondegenerate emptyFamily π A :=
  fun _ _ _ => ⟨form_eq _ _, form_eq _ _⟩

/-- On the empty manifold every trajectory is transversely cut out. -/
theorem isRegular_path_empty (π : emptyFamily.Element) (A : ℝ → Form EmptyThreeManifold) :
    IsRegular emptyFamily π A :=
  fun w hw => ⟨w, hw, fun _ => form_eq _ _⟩

/-- On the empty manifold every perturbation is small: there is no reducible connection. -/
theorem isSmall_empty (π : emptyFamily.Element) : IsSmall emptyFamily π :=
  ⟨emptyFamily.norm π + 1, lt_add_one _, fun π' _ =>
    ⟨(mem_criticalSet_empty π' 0).1, isNondegenerate_empty π' 0,
      fun A _ h => absurd (mem_criticalSet_empty π' A).2 h⟩⟩

/-- On the empty manifold every perturbation is admissible. -/
theorem isAdmissible_empty (π : emptyFamily.Element) : IsAdmissible emptyFamily π :=
  ⟨isSmall_empty π, fun A _ => isNondegenerate_empty π A,
    fun _ _ _ _ A _ => isRegular_path_empty π A⟩

end

noncomputable section

section CriticalPoints

open FarTopology.InstantonClosed
open scoped RealInnerProductSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

omit [T2Space M] in
/-- **The critical set is invariant under every gauge transformation**, constant or not. -/
theorem gaugeTransform_mem_criticalSet_iff {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M} :
    gaugeTransform e g A ∈ criticalSet P π ↔ A ∈ criticalSet P π := by
  refine ⟨fun h => ?_, gaugeTransform_mem_criticalSet P π hg⟩
  have h' := gaugeTransform_mem_criticalSet P π (star_mem_gaugeGroup hg) h
  rwa [← gaugeTransform_mul e hg (star_mem_gaugeGroup hg),
    funext fun x => mul_star_of_mem_gaugeGroup hg x,
    show gaugeTransform e (fun _ => (1 : ℍ[ℝ])) A = A from (gaugeTransform_center e A).1] at h'

/-- The derivative of `cs - f_π / 2π²` along the line from `A` in the direction `b`. -/
theorem hasDerivAt_perturbedChernSimons_line {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => perturbedChernSimons P π (A + s • b))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (vectorField P π A) b) 0 := by
  have hsm : IsSmoothPath fun s : ℝ => A + s • b := fun a =>
    ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have h := hasDerivAt_perturbedChernSimons P π hsm (fun s => hA.add (hb.smul s)) 0
  have hv : formVelocity (fun s : ℝ => A + s • b) 0 = b := funext fun a => funext fun x => by
    simpa [formVelocity] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (b a x)).const_add (A a x)).deriv
  simpa [hv] using h

/-- **The critical set consists of the critical points of the perturbed functional**
`cs - f_π / 2π²` on the space of connections. -/
theorem mem_criticalSet_iff_hasDerivAt {A : Form M} :
    A ∈ criticalSet P π ↔ IsConnection A ∧ ∀ b, IsConnection b →
      HasDerivAt (fun s : ℝ => perturbedChernSimons P π (A + s • b)) 0 0 := by
  refine ⟨fun h => ⟨h.1, fun b hb => ?_⟩, fun ⟨hA, h⟩ => ⟨hA, ?_⟩⟩
  · simpa [h.2, l2Inner] using hasDerivAt_perturbedChernSimons_line h.1 hb (P := P) (π := π)
  · have hV := isConnection_vectorField P π hA
    have h0 := (h _ hV).unique (hasDerivAt_perturbedChernSimons_line hA hV)
    have hne : -(1 / (2 * Real.pi ^ 2)) ≠ 0 := neg_ne_zero.2 (by positivity)
    have hc : ∀ a, Continuous (vectorField P π A a) := fun a => (hV a).1.continuous
    have hz := eq_zero_of_integral_eq_zero (e := e)
      (continuous_finsetSum _ fun a _ => (hc a).inner (hc a))
      (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
      (integrable_inner_forms e hc hc) ((mul_eq_zero.1 h0.symm).resolve_left hne)
    funext a x
    exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => real_inner_self_nonneg).1 (congrFun hz x) a (Finset.mem_univ a))

omit [T2Space M] in
/-- **The Hessian linearises the vector field**: on a 1-form its second component is the
derivative of `*F + grad π` along that form, at the connection where it is taken. -/
theorem hasDerivAt_vectorField_hessian {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) (x : M) :
    HasDerivAt (fun s : ℝ => vectorField P π (A + s • b) a x)
      ((hessian P π A (0, b)).2 a x) 0 := by
  have hsm : IsSmoothPath fun s : ℝ => A + s • b := fun a =>
    ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have hv : formVelocity (fun s : ℝ => A + s • b) 0 = b := funext fun a => funext fun x => by
    simpa [formVelocity] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (b a x)).const_add (A a x)).deriv
  have h1 := hasDerivAt_starCurvature e hsm 0 a x
  simp only [zero_smul, add_zero, hv] at h1
  refine (h1.add (hasDerivAt_gradient_zero P π hA hb a x)).congr_deriv ?_
  simp [hessian, extendedHessian, covDeriv, OrientedFrame.deriv, Manifold.frameDeriv,
    Pi.zero_def, Ring.lie_def]
  exact add_zero (0 : ℍ[ℝ])

/-- **The Hessian is symmetric** for the `L²` inner product of smooth pairs. -/
theorem hessian_symmetric {A : Form M} (hA : IsConnection A) {u v : Pair M}
    (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    ∫ x, ⟪(hessian P π A u).1 x, v.1 x⟫ + ∑ a, ⟪(hessian P π A u).2 a x, v.2 a x⟫
        ∂Manifold.frameVolume e.toFun =
      ∫ x, ⟪u.1 x, (hessian P π A v).1 x⟫ + ∑ a, ⟪u.2 a x, (hessian P π A v).2 a x⟫
        ∂Manifold.frameVolume e.toFun :=
  integral_pairInner_hessian_comm P π hA hu hv

omit [T2Space M] in
/-- **It follows the connection covariantly**: gauge transforming the connection conjugates it. -/
theorem hessian_follows_gauge {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) {u : Pair M} (hu : IsSmoothPair u) :
    hessian P π (gaugeTransform e g A)
        (fun x => star (g x) * u.1 x * g x, fun a x => star (g x) * u.2 a x * g x) =
      (fun x => star (g x) * (hessian P π A u).1 x * g x,
        fun a x => star (g x) * (hessian P π A u).2 a x * g x) :=
  hessian_gaugeTransform P π hg hA hu

omit [T2Space M] in
/-- On smooth pairs with values in the imaginary quaternions it has again such values. -/
theorem re_hessian_eq_zero {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) (x : M) :
    ((hessian P π A u).1 x).re = 0 ∧ ∀ a, ((hessian P π A u).2 a x).re = 0 := by
  have hE := isSmoothPair_extendedHessian e hA hu
  refine ⟨by simpa [hessian] using hE.2.1 x, fun a => ?_⟩
  have hd : (P.gradientDeriv π A u.2 a x).re = 0 := by
    have h := (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_gradient_zero P π hA hu.2.2 a x)
    have h' := h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => by
        simp [Quaternion.inner_def,
          (P.isConnection_gradient π (hA.add (hu.2.2.smul s)) a).2 x]))
    simpa [Quaternion.inner_def] using h'
  simp [hessian, (hE.2.2 a).2 x, hd]

omit [T2Space M] in
/-- **At a critical point its square on functions is the covariant Laplacian**: `(γ, 0)` goes to
`(0, d_A γ)`, and that to `(d_A^* d_A γ, 0)`, as infinitesimal gauge transformations are in the
kernel of the linearised equation. -/
theorem hessian_hessian_function {A : Form M} (hA : A ∈ criticalSet P π) {γ : M → ℍ[ℝ]}
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (hre : ∀ x, (γ x).re = 0) :
    hessian P π A (γ, 0) = (0, covDeriv e A γ) ∧
      hessian P π A (0, covDeriv e A γ) = (covAdjoint e A (covDeriv e A γ), 0) := by
  have hd0 : ∀ (a : Fin 3) (x : M), e.deriv a (fun _ => (0 : ℍ[ℝ])) x = 0 := fun a x => by
    simp [OrientedFrame.deriv, Manifold.frameDeriv]
    rfl
  refine ⟨Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_),
    Prod.ext ?_ (funext fun a => funext fun x => ?_)⟩
  · simp [hessian, extendedHessian, covAdjoint, Pi.zero_def, hd0, Ring.lie_def]
  · have hG : P.gradientDeriv π A (fun _ _ => 0) a x = 0 := by
      have h0 : ∀ s : ℝ, A + s • (fun _ _ => (0 : ℍ[ℝ]) : Form M) = A := fun s => by
        funext b y
        simp
      simp only [PerturbationFamily.gradientDeriv, h0]
      exact _root_.deriv_const _ _
    simp [hessian, extendedHessian, hG, starCovCurl, Pi.zero_def, hd0, Ring.lie_def]
  · simp [hessian, extendedHessian]
  · have h := Cylinder.starCovCurl_add_gradientDeriv_covDeriv P π hA.1 hγ hre a x
    rw [congrFun (congrFun hA.2 a) x] at h
    simpa [hessian, extendedHessian, covDeriv, Pi.zero_def, hd0, Ring.lie_def] using h

/-- **The velocity of a trajectory solves the linearised equation**, since the translates of a
trajectory are trajectories: the linearised operator is taken at the moving connection, with the
time derivative and the Hessian of this sign. -/
theorem IsFlowLine.linearizedOperator_deriv_eq_zero {α β : Form M} {A : ℝ → Form M}
    (h : IsFlowLine P π α β A) :
    linearizedOperator P π A (fun t => (0, fun a x => deriv (fun s => A s a x) t)) = 0 :=
  linearizedOperator_velocity h

/-- **Trajectories descend the perturbed functional**: for every element, `cs - f_π / 2π²` is
smaller at the end than at the start of a trajectory that is not constant. -/
theorem IsFlowLine.chernSimons_sub_eval_lt {α β : Form M} {A : ℝ → Form M}
    (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hne : ∃ t, A t ≠ α) :
    chernSimons e β - 1 / (2 * Real.pi ^ 2) * P.eval π β <
      chernSimons e α - 1 / (2 * Real.pi ^ 2) * P.eval π α :=
  GaugeAnalysis.Closed.perturbedChernSimons_lt_of_isFlowLine h hα hβ hne

omit [T2Space M] in
/-- **A trajectory runs between critical points**: two connections that a solution of the flow
equation approaches exponentially are zeros of the perturbed vector field. -/
theorem IsFlowLine.mem_criticalSet {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A)
    (hα : IsConnection α) (hβ : IsConnection β) : α ∈ criticalSet P π ∧ β ∈ criticalSet P π := by
  have hf : ∀ t, formVelocity A t = vectorField P π (A t) := fun t =>
    funext fun a => funext fun x => h.2.2.1 t a x
  exact ⟨mem_criticalSet_of_isExpSmall h.1 hα (S := Set.Iic 0) (s := fun n => -n) (fun n => by simp)
      (by simpa using tendsto_natCast_atTop_atTop) (fun n => hf _) h.2.2.2.1,
    mem_criticalSet_of_isExpSmall h.1 hβ (S := Set.Ici 0) (s := fun n => n) (fun n => by simp)
      (by simpa using tendsto_natCast_atTop_atTop) (fun n => hf _) h.2.2.2.2⟩

/-- **A gauge transformation of the manifold carries trajectories to trajectories.** -/
theorem IsFlowLine.gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {α β : Form M}
    {A : ℝ → Form M} (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β) :
    IsFlowLine P π (Closed.gaugeTransform e g α) (Closed.gaugeTransform e g β)
      fun t => Closed.gaugeTransform e g (A t) :=
  isFlowLine_gaugeTransform hg hα hβ h

omit [T2Space M] [CompactSpace M] in
/-- For an admissible perturbation the constant trajectory at every critical point, the trivial
connection included, is transversely cut out. -/
theorem IsAdmissible.isRegular_const (h : IsAdmissible P π) {A : Form M}
    (hA : A ∈ criticalSet P π) : IsRegular P π fun _ => A :=
  h.2.2 A hA A hA _ ((isFlowLine_const_iff P π A).2 hA)

end CriticalPoints

end

end InstantonFloer.Closed

namespace InstantonFloer.Closed

open scoped Manifold ContDiff Quaternion

noncomputable section

/-- **The perturbation enters the Hessian**: on the torus some space of holonomy perturbations has
an element whose Hessian differs from the extended Hessian of the unperturbed functional.  Were
they equal, the bounded value of a holonomy would be linear along a line in the direction of its
gradient, and that gradient is not zero everywhere. -/
theorem exists_hessian_ne_extendedHessian :
    ∃ (P : PerturbationFamily torusModel) (π : P.Element) (A : Form (Manifold.FlatTorus 3))
      (u : Pair (Manifold.FlatTorus 3)), hessian P π A u ≠ extendedHessian torusModel A u := by
  obtain ⟨S, A, hA, hne⟩ := exists_space_grad_ne_zero
  obtain ⟨π, B, b, -, -, hb⟩ :=
    GaugeAnalysis.exists_gradientDeriv_ne_zero (P := S.toPerturbationFamily) (i := 0) hA hne
  exact ⟨S.toPerturbationFamily, π, B, (0, b), fun h =>
    hb (by simpa [hessian] using congrArg Prod.snd h)⟩

/-- **The perturbation moves flat connections**: at some flat connection of the torus a space of
perturbations has a non-zero gradient, which is the whole vector field there, so the connection is
not critical.  Were all those gradients zero the holonomy round the first circle would have the
same mean real part at `0` and at `(π i, 0, 0)`. -/
theorem exists_flat_vectorField_gradient :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (A : Form (Manifold.FlatTorus 3)), IsConnection A ∧ starCurvature torusModel A = 0 ∧
        P.toPerturbationFamily.gradient π A ≠ 0 ∧
        vectorField P.toPerturbationFamily π A = P.toPerturbationFamily.gradient π A ∧
        A ∉ criticalSet P.toPerturbationFamily π := by
  obtain ⟨S, hS⟩ := exists_space_on_torus (axisData 1 0 1)
  set v : Form (Manifold.FlatTorus 3) := constForm ![Real.pi • qi, 0, 0] with hv
  have hvc : IsConnection v := fun a => ⟨contMDiff_const, fun x => by
    fin_cases a <;> simp [hv, constForm]⟩
  have hflat : ∀ s : ℝ, starCurvature torusModel (s • v) = 0 := fun s => by
    have e : s • v = constForm ![(s * Real.pi) • qi, 0, 0] := funext fun a => funext fun x => by
      fin_cases a <;> simp [hv, constForm, mul_smul]
    rw [e]
    funext a x
    fin_cases a <;>
      simp [starCurvature, torusModel_structureFunction] <;> simp [constForm]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, S.grad 0 (s • v) ≠ 0 := by
    by_contra hne
    push Not at hne
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (S.data 0).eval torusModel (r • v)) 0 s := by
      intro s
      have h := (S.isGradient 0 (s • v) (hvc.smul s)).2 v hvc fun _ => .of_compactSpace _
      rw [hne s] at h
      have h0 : l2Inner torusModel 0 v = 0 := by simp [l2Inner]
      rw [h0, ← sub_self s] at h
      have h2 := h.comp_sub_const s s
      simpa [← add_smul] using h2
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) 0 1
    simp only [zero_smul, one_smul, hS, eval_axisData_zero, hv, eval_axisData_loop] at h
    norm_num at h
  refine ⟨S, singleElement S.toPerturbationFamily 0 1, s • v, hvc.smul s, hflat s, ?_, ?_, ?_⟩
  · rwa [gradient_singleElement, one_smul]
  · simp [vectorField, hflat s]
  · intro h
    have h2 := h.2
    rw [vectorField, hflat s, zero_add, gradient_singleElement, one_smul] at h2
    exact hs h2

/-- Along the moving path `t i dx₀` the linearised operator sends the function `t j` at the time
`1` to the velocity `j` less the 1-form `2k dx₀`: it is taken at the moving connection. -/
theorem linearizedOperator_moving :
    linearizedOperator constantFamily constantFamily.zero
        (fun t =>
          (fun a _ => ![t • SingularInstanton.imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)))
        (fun t => ((fun _ => t • SingularInstanton.imUnit 1 :
          Manifold.FlatTorus 3 → ℍ[ℝ]), 0)) 1 =
      ((fun _ => SingularInstanton.imUnit 1),
        fun a _ => ![-((2 : ℝ) • SingularInstanton.imUnit 2), 0, 0] a) :=
  GaugeAnalysis.linearizedOperator_moving_line

/-- What the perturbation adds to the Hessian depends on the connection at which it is taken. -/
theorem exists_hessian_perturbation_ne :
    ∃ (P : PerturbationFamily torusModel) (π : P.Element) (B b : Form (Manifold.FlatTorus 3)),
      hessian P π B (0, b) - extendedHessian torusModel B (0, b) ≠
        hessian P π 0 (0, b) - extendedHessian torusModel 0 (0, b) := by
  obtain ⟨S, A, hA, hne⟩ := exists_space_grad_ne_zero
  obtain ⟨π, B, b, -, -, hb⟩ :=
    GaugeAnalysis.exists_gradientDeriv_ne_at_zero (P := S.toPerturbationFamily) (i := 0) hA hne
  exact ⟨S.toPerturbationFamily, π, B, b, fun h =>
    hb (by simpa [hessian] using congrArg Prod.snd h)⟩

/-- A bump in time times a real constant is no section: their values are imaginary. -/
theorem timeBump_real_notMem_sections :
    ((fun t => ((fun _ =>
        (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) t • (1 : ℍ[ℝ])), 0)) :
      PairPath (Manifold.FlatTorus 3)) ∉ sections torusModel := by
  rintro ⟨-, -, h, -⟩
  have h2 := (h 0 (0 : Manifold.FlatTorus 3)).1
  simp [ContDiffBump.one_of_mem_closedBall (x := (0 : ℝ))
    (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ))
    (Metric.mem_closedBall_self zero_le_one)] at h2

/-- Sections decay with their derivatives: `exp (-t²) sin (exp t²)` times the constant function `i`
decays faster than any exponential, but its derivative in time takes the value `2t` at arbitrarily
late times `t`. -/
theorem oscillation_notMem_sections :
    ((fun t => ((fun _ => (Real.exp (-t ^ 2) * Real.sin (Real.exp (t ^ 2))) •
        SingularInstanton.imUnit 0), 0)) : PairPath (Manifold.FlatTorus 3)) ∉
      sections torusModel := by
  rintro ⟨-, -, -, δ, hδ, h⟩
  obtain ⟨C, hC⟩ := h 1 []
  have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s ^ 2) * Real.sin (Real.exp (s ^ 2)))
      (2 * t * (Real.cos (Real.exp (t ^ 2)) - Real.exp (-t ^ 2) * Real.sin (Real.exp (t ^ 2)))) t :=
    fun t => by
      have h1 := (((hasDerivAt_id t).pow 2).neg.exp).mul (((hasDerivAt_id t).pow 2).exp.sin)
      refine (h1.congr_deriv ?_)
      have h2 : Real.exp (-t ^ 2) * Real.exp (t ^ 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      simp only [id, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, mul_one, pow_one, Nat.reduceSub]
      linear_combination (2 * t * Real.cos (Real.exp (t ^ 2))) * h2
  -- at the times with `exp t² = 2πn` the derivative is `2t`
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp ((|C| + 1) ^ 2))
  have hpos : (1 : ℝ) < n * (2 * Real.pi) := by
    have := Real.one_le_exp (sq_nonneg (|C| + 1))
    nlinarith [Real.pi_gt_three]
  set t := √(Real.log (n * (2 * Real.pi))) with ht
  have hsq : Real.exp (t ^ 2) = n * (2 * Real.pi) := by
    rw [ht, Real.sq_sqrt (Real.log_nonneg hpos.le), Real.exp_log (by linarith)]
  have hlt : |C| + 1 < t := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    nlinarith [Real.pi_gt_three, Real.exp_pos ((|C| + 1) ^ 2)]
  have h0 := (hC t trivial (0 : Manifold.FlatTorus 3)).1
  have hv : deriv (fun s => (Real.exp (-s ^ 2) * Real.sin (Real.exp (s ^ 2))) •
      SingularInstanton.imUnit 0) t = (2 * t) • SingularInstanton.imUnit 0 := by
    rw [((hd t).smul_const (SingularInstanton.imUnit 0)).deriv, hsq, Real.cos_nat_mul_two_pi]
    have : Real.sin (n * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_nat_mul_two_pi_sub 0 n
    rw [this]; simp
  change ‖deriv (fun s => (Real.exp (-s ^ 2) * Real.sin (Real.exp (s ^ 2))) •
      SingularInstanton.imUnit 0) t‖ ≤ _ at h0
  rw [hv, norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs] at h0
  have h1 : C * Real.exp (-δ * |t|) ≤ |C| := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
    nlinarith [abs_nonneg t]
  have h2 := le_abs_self (2 * t)
  have h3 := abs_nonneg C
  linarith

/-- A decaying section over the torus whose function has no derivative along the torus is a function
of the time alone: sections are smooth, so only constants are parallel for the trivial connection. -/
theorem eq_of_covDeriv_eq_zero_of_mem_sections {u : PairPath (Manifold.FlatTorus 3)}
    (hu : u ∈ sections torusModel) {t : ℝ} (h : covDeriv torusModel 0 (u t).1 = 0)
    (x y : Manifold.FlatTorus 3) : (u t).1 x = (u t).1 y := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u t).1 :=
    hu.1.comp (contMDiff_const.prodMk contMDiff_id)
  have hc := (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).1 hs
  have hd : ∀ z, fderiv ℝ ((u t).1 ∘ Manifold.FlatTorus.proj) z = 0 := fun z => by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun a => ?_)
    have := congrFun (congrFun h a) (Manifold.FlatTorus.proj z)
    simpa [covDeriv, Ring.lie_def, torusModel_deriv_proj] using this
  have := is_const_of_fderiv_eq_zero (hc.differentiable (by simp)) hd
    (Manifold.FlatTorus.lift x) (Manifold.FlatTorus.lift y)
  simpa [Manifold.FlatTorus.proj_lift] using this

/-- **What decays, and what is transversely cut out.** A bump in time times a real constant is no
section, a constant non-zero function or 1-form is not exponentially small, and on the torus the
constant trajectory at the trivial connection is not transversely cut out. -/
theorem notMem_sections_and_not_isRegular_torus :
    (((fun t => ((fun _ =>
          (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) t • (1 : ℍ[ℝ])), 0)) :
        PairPath (Manifold.FlatTorus 3)) ∉ sections torusModel ∧
      ¬ IsExpSmall torusModel (Set.Ici 0)
        (fun _ : ℝ => ((fun _ => SingularInstanton.imUnit 0 : Manifold.FlatTorus 3 → ℍ[ℝ]),
          (0 : Form (Manifold.FlatTorus 3)))) ∧
      ¬ IsExpSmall torusModel (Set.Ici 0)
        (fun _ : ℝ => ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]),
          (fun a _ => ![SingularInstanton.imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3))))) ∧
    ¬ IsRegular constantFamily constantFamily.zero
      (fun _ => (0 : Form (Manifold.FlatTorus 3))) :=
  ⟨⟨timeBump_real_notMem_sections, not_isExpSmall_const_fun, not_isExpSmall_const⟩,
    not_isRegular_torus⟩

/-- **The linearised operator, and what is transversely cut out.** Its values along the constant
path at `i dx₀` and along the moving path `t i dx₀`; and on the torus not every decaying family of
1-forms is its 1-form part on a decaying section for the constant trajectory at the trivial
connection. -/
theorem linearizedOperator_and_not_isRegular_torus :
    (linearizedOperator constantFamily constantFamily.zero
          (fun _ =>
            (fun a _ => ![SingularInstanton.imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)))
          (fun _ => ((fun _ => SingularInstanton.imUnit 1 : Manifold.FlatTorus 3 → ℍ[ℝ]), 0)) 0 =
        -((0, fun a _ => ![(2 : ℝ) • SingularInstanton.imUnit 2, 0, 0] a) :
          Pair (Manifold.FlatTorus 3)) ∧
      linearizedOperator constantFamily constantFamily.zero
          (fun t =>
            (fun a _ => ![t • SingularInstanton.imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)))
          (fun t => ((fun _ => t • SingularInstanton.imUnit 1 :
            Manifold.FlatTorus 3 → ℍ[ℝ]), 0)) 1 =
        ((fun _ => SingularInstanton.imUnit 1),
          fun a _ => ![-((2 : ℝ) • SingularInstanton.imUnit 2), 0, 0] a)) ∧
    ¬ IsRegular constantFamily constantFamily.zero
      (fun _ => (0 : Form (Manifold.FlatTorus 3))) :=
  ⟨⟨linearizedOperator_const, linearizedOperator_moving⟩, not_isRegular_torus⟩

/-- On the torus not every trajectory from the trivial connection to itself is transversely cut
out, and the trivial perturbation is not admissible. -/
theorem not_hasRegularTrajectories_and_not_isAdmissible_torus :
    ¬ HasRegularTrajectories constantFamily constantFamily.zero
        {(0 : Form (Manifold.FlatTorus 3))} ∧
      ¬ IsAdmissible constantFamily constantFamily.zero :=
  ⟨not_hasRegularTrajectories_torus, (not_isGeneric_torus _).2.2⟩

end

section MarkedBifolds

open scoped Manifold ContDiff Quaternion Topology
open Admissible.TorusModel SingularInstanton
open InstantonWeb (End3 Coord FrameZeroForm FrameOneForm pderiv)

noncomputable section

/-- The rotation generator `v ↦ q v - v q` of an imaginary quaternion. -/
def ad : ℍ[ℝ] →L[ℝ] End3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => so3 (2 * q.imI) (2 * q.imJ) (2 * q.imK)
      map_add' := fun p q => by rw [add_so3]; simp [mul_add]
      map_smul' := fun r q => by rw [RingHom.id_apply, smul_so3]; simp [mul_left_comm] }

theorem ad_apply (q : ℍ[ℝ]) : ad q = so3 (2 * q.imI) (2 * q.imJ) (2 * q.imK) := rfl

theorem ad_lie (p q : ℍ[ℝ]) : ad ⁅p, q⁆ = ad p * ad q - ad q * ad p := by
  simp only [ad_apply, bracket_so3, Ring.lie_def]
  congr 1 <;> simp <;> ring

theorem ad_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) (h : ad q = 0) : q = 0 := by
  rw [ad_apply, ← so3_zero] at h
  obtain ⟨h1, h2, h3⟩ := so3_injective h
  ext <;> simp_all

/-- The imaginary quaternion of an element of `so(3)`. -/
def spin : End3 →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ⟨0, entry 2 1 a / 2, entry 0 2 a / 2, entry 1 0 a / 2⟩
      map_add' := fun a b => by
        simp only [map_add, add_div]
        exact QuaternionAlgebra.ext (add_zero 0).symm rfl rfl rfl
      map_smul' := fun r a => by
        simp only [map_smul, smul_eq_mul, mul_div_assoc]
        exact QuaternionAlgebra.ext (mul_zero r).symm rfl rfl rfl }

theorem ad_spin {a : End3} (h : star a = -a) : ad (spin a) = a := by
  conv_rhs => rw [eq_so3_of_star h]
  rw [ad_apply]
  congr 1 <;> exact mul_div_cancel₀ _ two_ne_zero

open Classical in
/-- The section of the adjoint bundle over the torus given by a function. -/
def adSection (γ : Torus → ℍ[ℝ]) : FrameZeroForm atlas :=
  fun i x => if x ∈ atlas.domain i then ad (γ (atlas.chart i x)) else 0

open Classical in
/-- The `SO(3)` connection of an `SU(2)` connection, or the 1-form of a 1-form, in the charts. -/
def adForm (b : Form Torus) : FrameOneForm atlas :=
  fun i x μ => if x ∈ atlas.domain i then ad (b μ (atlas.chart i x)) else 0

variable {i : atlas.Index} {x : Coord 3}

theorem adSection_apply (γ : Torus → ℍ[ℝ]) (hx : x ∈ atlas.domain i) :
    adSection γ i x = ad (γ (atlas.chart i x)) := if_pos hx

theorem adForm_apply (b : Form Torus) (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    adForm b i x μ = ad (b μ (atlas.chart i x)) := if_pos hx

/-- Derivatives in a chart are those along the frame. -/
theorem pderiv_eq {γ : Torus → ℍ[ℝ]} (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) {f : Coord 3 → End3}
    (hf : ∀ y ∈ atlas.domain i, f y = ad (γ (atlas.chart i y))) (hx : x ∈ atlas.domain i)
    (μ : Fin 3) : pderiv μ f x = ad (torusModel.deriv μ γ (atlas.chart i x)) := by
  have he : f =ᶠ[𝓝 x] ad ∘ γ ∘ Manifold.FlatTorus.proj := by
    filter_upwards [(atlas.isOpen_domain i).mem_nhds hx] with y hy using hf y hy
  have hd : DifferentiableAt ℝ (γ ∘ Manifold.FlatTorus.proj) x :=
    ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj γ).1 hγ).differentiable (by simp) x
  rw [pderiv, he.fderiv_eq, (ad.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  exact congrArg ad (torusModel_deriv_proj μ γ x).symm

theorem isZeroForm_adSection {γ : Torus → ℍ[ℝ]} (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) :
    bundle.IsZeroForm (adSection γ) := by
  refine ⟨fun i => ?_, fun i x hx => if_neg hx, fun i x => ?_, fun i j U ψ hl r hr _ => ?_⟩
  · exact (ad.contDiff.comp
      ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj γ).1 hγ)).contDiffOn.congr
        fun x hx => adSection_apply γ hx
  · by_cases hx : x ∈ atlas.domain i
    · rw [adSection_apply γ hx, ad_apply, star_so3]
    · rw [show adSection γ i x = 0 from if_neg hx, InstantonWeb.FlatModel.star_zero_end, neg_zero]
  · rw [adSection_apply γ (hl.2.1 hr), adSection_apply γ (hl.2.2.1 hr), hl.2.2.2.2 r hr]
    exact (mul_one _).trans (one_mul _).symm

theorem isOneForm_adForm {b : Form Torus} (hb : IsConnection b) : bundle.IsOneForm (adForm b) := by
  have h := fun μ => isZeroForm_adSection (hb μ).1
  refine ⟨fun i μ => (h μ).1 i, fun i x hx => funext fun μ => (h μ).2.1 i x hx,
    fun i x μ => (h μ).2.2.1 i x, fun i j U ψ hl r hr hf μ => ?_⟩
  rw [jacobian_lift hl hr]
  simpa [Matrix.one_apply, ite_smul, InstantonWeb.FlatModel.zero_smul_end] using!
    (h μ).2.2.2 i j U ψ hl r hr hf

/-- Every section of the adjoint bundle comes from a function with imaginary values. -/
theorem exists_eq_adSection {θ : FrameZeroForm atlas} (hθ : bundle.IsZeroForm θ) :
    ∃ γ : Torus → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ ∧ (∀ p, (γ p).re = 0) ∧
      adSection γ = θ := by
  let γ : Torus → ℍ[ℝ] := fun p => spin (unfold₀ θ (Manifold.FlatTorus.lift p))
  have hu : ∀ x y : Coord 3, Manifold.FlatTorus.proj x = Manifold.FlatTorus.proj y →
      unfold₀ θ y = unfold₀ θ x := fun x y h => by
    obtain ⟨U, ψ, hU, hx, hd, rfl, hm, hs, hc⟩ :=
      atlas.exists_lift x y x (self_mem_domain x) y (self_mem_domain y) h
    have := hθ.2.2.2 x (ψ x : Coord 3) U ψ ⟨hU, hd, hm, hs, hc⟩ x hx
      (InstantonWeb.FlatModel.isFree_empty x)
    simpa [bundle, unfold₀] using this
  have hγ : γ ∘ Manifold.FlatTorus.proj = spin ∘ unfold₀ θ :=
    funext fun x => congrArg spin (hu x _ (Manifold.FlatTorus.proj_lift _).symm)
  refine ⟨γ, (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj γ).2 ?_, fun _ => rfl, ?_⟩
  · exact hγ ▸ spin.contDiff.comp (contDiff_unfold hθ)
  · funext i x
    by_cases hx : x ∈ atlas.domain i
    · rw [adSection_apply γ hx, zeroForm_eq_unfold hθ hx]
      exact (congrArg ad (congrFun hγ x)).trans (ad_spin (hθ.2.2.1 x x))
    · exact (if_neg hx).trans (hθ.2.1 i x hx).symm

/-- Every 1-form of the adjoint bundle comes from one with imaginary values. -/
theorem exists_eq_adForm {θ : FrameOneForm atlas} (hθ : bundle.IsOneForm θ) :
    ∃ b : Form Torus, IsConnection b ∧ adForm b = θ := by
  have h : ∀ μ, bundle.IsZeroForm fun i x => θ i x μ := fun μ =>
    ⟨fun i => hθ.1 i μ, fun i x hx => congrFun (hθ.2.1 i x hx) μ, fun i x => hθ.2.2.1 i x μ,
      fun i j U ψ hl r hr hf => by
        have := hθ.2.2.2 i j U ψ hl r hr hf μ
        rw [jacobian_lift hl hr] at this
        simpa [Matrix.one_apply, ite_smul, InstantonWeb.FlatModel.zero_smul_end] using this⟩
  choose b hb hr he using fun μ => exists_eq_adSection (h μ)
  exact ⟨b, fun μ => ⟨hb μ, hr μ⟩,
    funext fun i => funext fun x => funext fun μ => congrFun (congrFun (he μ) i) x⟩

variable {U w : Set Torus} (L : InstantonWeb.SpinLift bundle (U \ (∅ ∪ w)))
  (π : constantFamily.Element) {A b : Form Torus} {γ : Torus → ℍ[ℝ]}

theorem covAdjoint_adForm (A : Form Torus) (hb : IsConnection b) (hx : x ∈ atlas.domain i) :
    InstantonWeb.covAdjoint metric (adForm A) (adForm b) i x =
      ad (covAdjoint torusModel A b (atlas.chart i x)) := by
  have hd : ∀ μ, pderiv μ (InstantonWeb.raised metric (adForm b) i μ) x =
      ad (torusModel.deriv μ (b μ) (atlas.chart i x)) := fun μ =>
    pderiv_eq (hb μ).1 (fun y hy => (raised_metric _ i μ y).trans (adForm_apply b hy μ)) hx μ
  simp [InstantonWeb.covAdjoint, covAdjoint, hd, raised_metric, gram_metric, adForm_apply _ hx,
    ← ad_lie, torusModel_frameDivergence]

theorem covDeriv_adSection (A : Form Torus) (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ)
    (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    InstantonWeb.covDeriv (adForm A) (adSection γ) i x μ =
      ad (covDeriv torusModel A γ μ (atlas.chart i x)) := by
  simp [InstantonWeb.covDeriv, covDeriv, pderiv_eq hγ (fun y hy => adSection_apply γ hy) hx,
    adForm_apply _ hx, adSection_apply _ hx, ← ad_lie]

theorem starTwo_covCurl_adForm (A : Form Torus) (hb : IsConnection b) (hx : x ∈ atlas.domain i)
    (μ : Fin 3) :
    InstantonWeb.starTwo metric (InstantonWeb.covCurl (adForm A) (adForm b)) i x μ =
      ad (starCovCurl torusModel A b μ (atlas.chart i x)) := by
  have hd : ∀ μ ν, pderiv μ (fun y => adForm b i y ν) x =
      ad (torusModel.deriv μ (b ν) (atlas.chart i x)) := fun μ ν =>
    pderiv_eq (hb ν).1 (fun y hy => adForm_apply b hy ν) hx μ
  simp [InstantonWeb.starTwo, InstantonWeb.covCurl, starCovCurl, hd, gram_metric, adForm_apply _ hx,
    ← ad_lie, torusModel_structureFunction, Matrix.one_apply, ite_smul,
    InstantonWeb.FlatModel.zero_smul_end]

theorem starTwo_curvature_adForm (hA : IsConnection A) (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    InstantonWeb.starTwo metric (InstantonWeb.curvature (adForm A)) i x μ =
      ad (starCurvature torusModel A μ (atlas.chart i x)) := by
  have hd : ∀ μ ν, pderiv μ (fun y => adForm A i y ν) x =
      ad (torusModel.deriv μ (A ν) (atlas.chart i x)) := fun μ ν =>
    pderiv_eq (hA ν).1 (fun y hy => adForm_apply A hy ν) hx μ
  simp [InstantonWeb.starTwo, InstantonWeb.curvature, starCurvature, hd, gram_metric,
    adForm_apply _ hx, ← ad_lie, torusModel_structureFunction, Matrix.one_apply, ite_smul,
    InstantonWeb.FlatModel.zero_smul_end, Finset.sum_add_distrib]

/-- The two extended Hessians agree, up to the sign of the function. -/
theorem extendedHessian_adForm (A : Form Torus) (hb : IsConnection b)
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (hx : x ∈ atlas.domain i) :
    (InstantonWeb.extendedHessian metric [] L (adForm A) (adSection (-γ), adForm b)).1 i x =
      -ad ((hessian constantFamily π A (γ, b)).1 (atlas.chart i x)) ∧
    ∀ μ, (InstantonWeb.extendedHessian metric [] L (adForm A) (adSection (-γ), adForm b)).2 i x μ =
      ad ((hessian constantFamily π A (γ, b)).2 μ (atlas.chart i x)) := by
  have hg : InstantonWeb.Perturbation.gradientDeriv [] metric L (adForm A) (adForm b) = 0 := by
    funext i x μ
    simp [InstantonWeb.Perturbation.gradientDeriv, InstantonWeb.FlatModel.gradient_nil_eq]
  have hn : ∀ μ p, covDeriv torusModel A (-γ) μ p = -covDeriv torusModel A γ μ p := fun μ p => by
    simp only [covDeriv, GaugeAnalysis.torusModel_deriv_neg, Pi.neg_apply, Ring.lie_def]
    noncomm_ring
  constructor
  · simp [InstantonWeb.extendedHessian, hessian, extendedHessian, covAdjoint_adForm A hb hx]
  · intro μ
    simp [InstantonWeb.extendedHessian, hessian, extendedHessian, hg, gradientDeriv_constantFamily,
      starTwo_covCurl_adForm A hb hx, covDeriv_adSection (γ := -γ) A hγ.neg hx, hn, add_comm]

theorem adSection_injective {γ : Torus → ℍ[ℝ]} (hr : ∀ p, (γ p).re = 0) (h : adSection γ = 0) :
    γ = 0 := by
  funext p
  have hx := self_mem_domain (Manifold.FlatTorus.lift p)
  have := congrFun (congrFun h (Manifold.FlatTorus.lift p)) (Manifold.FlatTorus.lift p)
  rw [adSection_apply γ hx] at this
  have hp : atlas.chart (Manifold.FlatTorus.lift p) (Manifold.FlatTorus.lift p) = p :=
    Manifold.FlatTorus.proj_lift p
  rw [hp] at this
  exact ad_eq_zero (hr p) this

/-- For the trivial bundle over the torus and no perturbation, non-degeneracy in the sense of
marked bifolds without singular points says that a connection is non-degenerate and that no
section of the adjoint bundle is parallel. -/
theorem isNondegenerate_iff_web (hA : IsConnection A) :
    InstantonWeb.IsNondegenerate metric [] L (adForm A) ↔
      IsNondegenerate constantFamily π A ∧ ∀ γ : Torus → ℍ[ℝ],
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ → (∀ p, (γ p).re = 0) → covDeriv torusModel A γ = 0 →
          γ = 0 := by
  constructor
  · intro H
    have key : ∀ u, IsSmoothPair u → hessian constantFamily π A u = 0 → u = 0 := by
      rintro ⟨γ, b⟩ ⟨hγ, hr, hb⟩ h0
      have h := H (adSection (-γ), adForm b) (isZeroForm_adSection hγ.neg) (isOneForm_adForm hb)
        fun i x hx => by
          obtain ⟨h1, h2⟩ := extendedHessian_adForm L π A hb hγ hx
          rw [h0] at h1 h2
          exact ⟨h1.trans (by simp), funext fun μ => (h2 μ).trans (by simp)⟩
      have e1 := adSection_injective (γ := -γ) (by simpa using hr) (congrArg Prod.fst h)
      refine Prod.ext (neg_eq_zero.1 e1) (funext fun μ => adSection_injective (hb μ).2 ?_)
      exact funext fun i => funext fun x =>
        congrFun (congrFun (congrFun (congrArg Prod.snd h) i) x) μ
    have hd : ∀ μ p, torusModel.deriv μ 0 p = 0 := fun μ p => torusModel_deriv_const μ 0 p
    refine ⟨fun u hu h0 => ?_, fun γ hγ hr hp => congrArg Prod.fst (key (γ, 0)
      ⟨hγ, hr, fun _ => ⟨contMDiff_const, fun _ => rfl⟩⟩ (Prod.ext ?_ ?_))⟩
    · rw [key u hu h0]
      exact ⟨rfl, by funext μ p; simp [covDeriv, hd, Ring.lie_def]⟩
    · funext p
      simp [hessian, extendedHessian, covAdjoint, hd, Ring.lie_def]
    · funext μ p
      simp [hessian, extendedHessian, starCovCurl, hd, Ring.lie_def, hp,
        gradientDeriv_constantFamily]
  · rintro ⟨hn, hp⟩ ⟨θ, β⟩ h1 h2 h0
    obtain ⟨γ, hγ, hr, rfl⟩ := exists_eq_adSection h1
    obtain ⟨b, hb, rfl⟩ := exists_eq_adForm h2
    obtain ⟨γ, rfl⟩ := neg_surjective γ
    have hu : IsSmoothPair (γ, b) := ⟨by simpa using! hγ.neg, by simpa using hr, hb⟩
    have hz : hessian constantFamily π A (γ, b) = 0 := by
      have h : ∀ p, ad ((hessian constantFamily π A (γ, b)).1 p) = 0 ∧
          ∀ μ, ad ((hessian constantFamily π A (γ, b)).2 μ p) = 0 := fun p => by
        have hx := self_mem_domain (Manifold.FlatTorus.lift p)
        have hq : atlas.chart (Manifold.FlatTorus.lift p) (Manifold.FlatTorus.lift p) = p :=
          Manifold.FlatTorus.proj_lift p
        obtain ⟨e1, e2⟩ := extendedHessian_adForm L π A hb hu.1 hx
        rw [hq] at e1 e2
        obtain ⟨e3, e4⟩ := h0 _ _ hx
        exact ⟨neg_eq_zero.1 (e1.symm.trans e3), fun μ => (e2 μ).symm.trans (congrFun e4 μ)⟩
      exact Prod.ext (funext fun p => ad_eq_zero (re_hessian_eq_zero hA hu p).1 (h p).1)
        (funext fun μ => funext fun p =>
          ad_eq_zero ((re_hessian_eq_zero hA hu p).2 μ) ((h p).2 μ))
    obtain ⟨hb0, hc⟩ := hn _ hu hz
    obtain rfl : γ = 0 := hp _ hu.1 hu.2.1 hc
    obtain rfl : b = 0 := hb0
    exact Prod.ext (funext fun i => funext fun x => by simp [adSection])
      (funext fun i => funext fun x => funext fun μ => by simp [adForm])

/-- In this case the two sets of critical points agree as well. -/
theorem mem_criticalSet_iff_web (hA : IsConnection A) :
    adForm A ∈ InstantonWeb.criticalForms metric [] L ↔
      A ∈ criticalSet constantFamily π := by
  have hB : bundle.IsConnection (adForm A) := by
    obtain ⟨h1, h2, h3, h4⟩ := isOneForm_adForm hA
    refine ⟨h1, h2, h3, fun i j U ψ hl r hr hf μ => ?_⟩
    rw [h4 i j U ψ hl r hr hf μ]
    simp [bundle, pderiv]
  have hv : ∀ i, ∀ x ∈ atlas.domain i, ∀ μ, InstantonWeb.vectorField metric [] L (adForm A) i x μ =
        ad (vectorField constantFamily π A μ (atlas.chart i x)) := fun i x hx μ => by
    simp [InstantonWeb.vectorField, vectorField, InstantonWeb.FlatModel.gradient_nil_eq,
      gradient_constantFamily, starTwo_curvature_adForm hA hx]
  have hr := fun μ => (FarTopology.InstantonClosed.isConnection_vectorField constantFamily π hA μ).2
  refine ⟨fun h => ⟨hA, funext fun μ => funext fun p => ad_eq_zero (hr μ p) ?_⟩,
    fun h => ⟨hB, fun i x hx => funext fun μ => ?_⟩⟩
  · have hx := self_mem_domain (Manifold.FlatTorus.lift p)
    have h0 := (hv _ _ hx μ).symm.trans (congrFun (h.2 _ _ hx) μ)
    rwa [show atlas.chart (Manifold.FlatTorus.lift p) (Manifold.FlatTorus.lift p) = p from
      Manifold.FlatTorus.proj_lift p] at h0
  · rw [hv i x hx μ, h.2]
    exact map_zero ad

end

end MarkedBifolds

end InstantonFloer.Closed
