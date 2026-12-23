/-
Tests for Floer's instanton complex.
-/
import Canon.Algebra.TwoElementSet.Sanity
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints.Witnesses.TorusSetting
import Canon.Gauge.MatrixBundle.HalfCylinder
import Canon.InstantonFloer.Closed.Complex
import Canon.InstantonFloer.Closed.Connection.Sanity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.SignatureHessian
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.FurtherTheory.EmptyLink.FormalGradient
import Canon.Lemmas.FurtherTheory.InstantonClosed.PathForm
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.GaugeAnalysis.ClosedEndOperatorMoves
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndOrientation
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GaugeGrade
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.IndexOne
import Canon.Lemmas.GaugeAnalysis.ClosedOperatorConventions
import Canon.Lemmas.GaugeAnalysis.ClosedOrientationExample
import Canon.Lemmas.GaugeAnalysis.ClosedRegauge
import Canon.Lemmas.GaugeAnalysis.ClosedTrajectoryDrop
import Canon.Lemmas.GaugeAnalysis.DegreeExample
import Canon.Lemmas.GaugeAnalysis.HalfTurnFlatConnection
import Canon.Lemmas.GaugeAnalysis.IndexDegreeExample
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.TwoGenerators
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Directed
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Sign
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Trajectory
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.InstantonFloer.Closed.SphereModel
import Canon.Lemmas.InstantonFloer.Closed.TorusFunctionPath
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.InstantonFloer.EmptyModel
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TorusReducible
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.InstantonFloer.TransportUnique
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits
import Canon.Lemmas.FurtherNotions.PoincareClasses.Classes
import Canon.Lemmas.FurtherNotions.PoincareGrade.PoincareValue
import Canon.Lemmas.FurtherNotions.PoincareParity.Grade
import Canon.Manifold3.HomologySphere.Sanity
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Canon.Gauge.MatrixBundle.Sanity
import Canon.InstantonFloer.Closed.Grading.Sanity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.DegreeLowering

/-!
# Tests for the instanton complex

On the three-sphere, and on every simply connected manifold, there is no generator, every flat
connection being gauge equivalent to the trivial one, and the homology vanishes; the same holds on
the flat torus without perturbation, every flat connection being reducible.  The half-turn manifold
has a flat generator, and the Poincaré sphere has generators with orientation data on sections that
do not all vanish, each of one degree, in a graded complex without trajectories of index one from a
generator to itself; its flat connection `(i, j, k)` is a generator of degree `4`, Floer's `1`.  A
perturbed torus has a moving trajectory of index one between two generators, whose end counts up to
gauge and whose orbit has a sign, by an equation positive on its velocity.  On the flat torus the
complex structure commutes with the Hessians, and the deformed operators follow their ends and gauge
transformations.  On the empty manifold there is one generator, the homology is `ℤ`.

Where the link is empty and the bundle has a section, as on the flat torus, the critical classes are
the critical set of the Chern-Simons functional on singular connections.  In a frame of `-o` the
trajectories are the perturbed anti-self-dual connections on `ℝ × M` for `o`.

In general: the generators are the gauge classes of critical points other than the trivial one, a
trajectory has at most one sign, which is `1` or `-1`, and exactly one where it is regular and its
ends are non-degenerate, a count is the sum of the signs, the trajectories do not see which
representative stands for their end, every class has at most one degree, which the differential
lowers by one, and reversing the orientation of a generator conjugates the differential by a change
of sign and leaves the homology as it is.  The sign of an orbit, for all orientations of its ends,
is the coefficient of one isomorphism of the infinite cyclic groups of their orientation sets.
Where the differential squares to zero, the homology is Mathlib's homology of a short complex, in
each degree as well.
-/

namespace InstantonFloer.Closed

open scoped Manifold ContDiff Quaternion
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff trajectoryOrbits_eq_image)
open SingularInstanton (Border TransportSign)

noncomputable section

section Pointwise

variable {M : Type*}

/-- The complex structure squares to `-1`. -/
theorem pairI_pairI (u : Pair M) : pairI (pairI u) = -u := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · simp [pairI]
  · fin_cases a <;> simp [pairI]

/-- The complex structure is linear. -/
theorem pairI_add_smul (u v : Pair M) (c : ℝ) :
    pairI (u + c • v) = pairI u + c • pairI v := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · simp [pairI]
    module
  · fin_cases a <;> simp [pairI]
    module

/-- At the parameter `0` the deformed operator is minus the Hessian. -/
theorem deformedOperator_zero (L : Pair M → Pair M) (u : Pair M) :
    deformedOperator L 0 u = -L u := by
  simp [deformedOperator]

/-- For the zero operator and the parameter `1` it is the complex structure, with the sign `+`. -/
theorem deformedOperator_zero_left (u : Pair M) : deformedOperator (fun _ => 0) 1 u = pairI u := by
  have h : pairI (0 : Pair M) = 0 := by
    refine Prod.ext (by simp [pairI]) (funext fun a => ?_)
    fin_cases a <;> simp [pairI]
  simp [deformedOperator, h]

/-- At the parameter `1` it commutes with the complex structure. -/
theorem deformedOperator_one (L : Pair M →ₗ[ℝ] Pair M) (u : Pair M) :
    deformedOperator L 1 (pairI u) = pairI (deformedOperator L 1 u) := by
  have h : ∀ v w : Pair M, pairI (v + w) = pairI v + pairI w := fun v w => by
    simpa using pairI_add_smul v w 1
  have hs : ∀ (c : ℝ) (v : Pair M), pairI (c • v) = c • pairI v := fun c v => by
    have := pairI_add_smul 0 v c
    have h0 : pairI (0 : Pair M) = 0 := by
      refine Prod.ext ?_ (funext fun a => ?_)
      · simp [pairI]
      · fin_cases a <;> simp [pairI]
    simpa [h0] using this
  have hn : ∀ v : Pair M, pairI (-v) = -pairI v := fun v => by
    have := hs (-1) v
    rwa [neg_one_smul, neg_one_smul] at this
  simp only [deformedOperator, pairI_pairI, map_neg, sub_eq_add_neg, h, hs, hn]
  module

/-- The velocity of a constant path vanishes. -/
theorem velocity_const (α : Form M) : velocity (fun _ : ℝ => α) = 0 := by
  funext t
  exact Prod.ext rfl (funext fun a => funext fun x => _root_.deriv_const t (α a x))

/-- The translates of a path are one point of the moduli space. -/
theorem translationOrbit_translate (A : ℝ → Form M) (c : ℝ) :
    translationOrbit (fun t => A (t + c)) = translationOrbit A := by
  ext A'
  constructor
  · rintro ⟨c', rfl⟩
    exact ⟨c' + c, funext fun t => by simp [add_assoc]⟩
  · rintro ⟨c', rfl⟩
    exact ⟨c' - c, funext fun t => by simp [add_assoc]⟩

/-- The operator on paths with constant operator and parameter `1` is complex linear. -/
theorem pathOperator_one (L : Pair M →ₗ[ℝ] Pair M) (u : Pair M) (t : ℝ) :
    pathOperator (fun _ => L) (fun _ => 1) (fun _ => pairI u) t =
      pairI (pathOperator (fun _ => L) (fun _ => 1) (fun _ => u) t) := by
  have h : ∀ v : Pair M, timeDeriv (fun _ => v) t = 0 := fun v => by
    simp [timeDeriv]
    exact ⟨rfl, rfl⟩
  simp [pathOperator, h, deformedOperator_one]

end Pointwise

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- After the time `0` the operator of a critical point is the linearised operator of the
constant path. -/
theorem endOperator_apply_of_nonneg (α : Form M) (u : PairPath M) {t : ℝ} (ht : 0 ≤ t) :
    endOperator P π α u t = linearizedOperator P π (fun _ => α) u t := by
  simp [endOperator, pathOperator, linearizedOperator, deformedOperator,
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht), sub_eq_add_neg]

/-- Before the time `-1` it is the complex linear operator. -/
theorem endOperator_apply_of_le (α : Form M) (u : PairPath M) {t : ℝ} (ht : t ≤ -1) :
    endOperator P π α u t = timeDeriv u t + deformedOperator (hessian P π α) 1 (u t) := by
  simp [endOperator, pathOperator,
    Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith)]

/-- Gauge equivalent critical points give one generator. -/
theorem criticalClass_mk_eq (A B : IrreducibleCriticalPoint P π)
    (g : M → ℍ[ℝ]) (hg : g ∈ gaugeGroup M) (h : B.1 = gaugeTransform e g A.1) :
    IrreducibleCriticalClass.mk A = IrreducibleCriticalClass.mk B :=
  Subtype.ext (Quot.sound ⟨g, hg, h⟩)

/-- Different classes have different representatives. -/
theorem OrientationData.rep_injective (d : OrientationData P π) : Function.Injective d.rep := by
  intro a b h
  obtain ⟨A, hA, ha⟩ := (d.representative a).2
  obtain ⟨B, hB, hb⟩ := (d.representative b).2
  rw [← ha, ← hb]
  exact congrArg IrreducibleCriticalClass.mk (Subtype.ext (hA.trans (h.trans hB.symm)))

/-- Two critical classes are equal exactly when their connections are gauge equivalent. -/
theorem CriticalClass.mk_eq_iff (A B : {A : Form M // A ∈ criticalSet P π}) :
    CriticalClass.mk A = CriticalClass.mk B ↔
      ∃ g ∈ gaugeGroup M, B.1 = gaugeTransform e g A.1 := by
  refine ⟨fun h => ?_, fun ⟨g, hg, h⟩ => Quot.sound ⟨g, hg, h⟩⟩
  have heq : Equivalence fun A B : {A : Form M // A ∈ criticalSet P π} =>
      ∃ g ∈ gaugeGroup M, B.1 = gaugeTransform e g A.1 :=
    ⟨fun A => ⟨1, one_mem_gaugeGroup, (gaugeTransform_center e A.1).1.symm⟩,
      fun {A B} ⟨g, hg, h⟩ => ⟨fun x => star (g x), star_mem_gaugeGroup hg, by
        rw [h, ← gaugeTransform_mul e hg (star_mem_gaugeGroup hg),
          funext fun x => mul_star_of_mem_gaugeGroup hg x]
        exact (gaugeTransform_center e A.1).1.symm⟩,
      fun ⟨g, hg, h⟩ ⟨k, hk, h'⟩ => ⟨fun x => g x * k x, mul_mem_gaugeGroup hg hk, by
        rw [h', h, gaugeTransform_mul e hg hk]⟩⟩
  exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- Two generators are equal exactly when their connections are gauge equivalent: they are the
quotient of the irreducible critical points by the gauge group. -/
theorem criticalClass_mk_eq_iff (A B : IrreducibleCriticalPoint P π) :
    IrreducibleCriticalClass.mk A = IrreducibleCriticalClass.mk B ↔
      ∃ g ∈ gaugeGroup M, B.1 = gaugeTransform e g A.1 :=
  Subtype.ext_iff.trans (CriticalClass.mk_eq_iff _ _)

/-- Every generator is the class of an irreducible critical point. -/
theorem IrreducibleCriticalClass.exists_mk_eq (a : IrreducibleCriticalClass P π) :
    ∃ B, IrreducibleCriticalClass.mk B = a :=
  let ⟨_, B, hB⟩ := a
  ⟨B, Subtype.ext hB⟩

/-- The connection of a class is an irreducible critical point and lies in that class. -/
theorem OrientationData.rep_spec (d : OrientationData P π) (a : IrreducibleCriticalClass P π) :
    ∃ h : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a),
      IrreducibleCriticalClass.mk ⟨d.rep a, h⟩ = a := by
  obtain ⟨⟨A, hA⟩, rfl, ha⟩ := (d.representative a).2
  exact ⟨hA, ha⟩

/-- No gauge transformation carries the connection of a class to that of another. -/
theorem OrientationData.rep_gaugeTransform_ne (d : OrientationData P π)
    {a b : IrreducibleCriticalClass P π} (hab : a ≠ b) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    gaugeTransform e g (d.rep a) ≠ d.rep b := fun h => by
  obtain ⟨hA, ha⟩ := d.rep_spec a
  obtain ⟨hB, hb⟩ := d.rep_spec b
  exact hab ((ha.symm.trans
    (criticalClass_mk_eq ⟨d.rep a, hA⟩ ⟨d.rep b, hB⟩ g hg h.symm)).trans hb)

omit [MeasurableSpace M] [BorelSpace M] in
/-- On a non-empty manifold the connections in the class of the trivial one are reducible, so
that class is no generator. -/
theorem not_isIrreducible_gaugeTransform_zero [Nonempty M] {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) : ¬ IsIrreducible e (gaugeTransform e g 0) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  let u : M → ℍ[ℝ] := fun _ => qi
  have hu : u ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => norm_imUnit 0⟩
  let k : M → ℍ[ℝ] := fun y => star (g y) * u y * g y
  have hk : k ∈ gaugeGroup M :=
    mul_mem_gaugeGroup (mul_mem_gaugeGroup (star_mem_gaugeGroup hg) hu) hg
  have hfix : gaugeTransform e k (gaugeTransform e g 0) = gaugeTransform e g 0 := by
    have e1 : (fun y => g y * k y) = fun y => u y * g y := funext fun y => by
      simp only [k]
      rw [← mul_assoc, ← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
    rw [← gaugeTransform_mul e hg hk, e1, gaugeTransform_mul e hu hg]
    refine congrArg _ (funext fun a => funext fun y => ?_)
    simp [gaugeTransform, deriv_const, u]
  have hre : (k x).re = 0 := by
    show (star (g x) * qi * g x).re = 0
    rw [re_star_mul_mul (star_mul_of_mem_gaugeGroup hg x)]
    exact re_imUnit 0
  rcases h _ hk hfix with e2 | e2
  all_goals
    have h3 := congrArg QuaternionAlgebra.re (congrFun e2 x)
    rw [hre] at h3
    simp at h3

/-- The generators are the classes of the critical points other than the trivial one: where that
is the only reducible class, a critical point is a generator exactly when it is no transform of the
trivial connection. -/
theorem isIrreducible_iff_ne_trivial [Nonempty M] (h : HasOnlyTrivialReducible P π) {A : Form M}
    (hA : A ∈ criticalSet P π) :
    IsIrreducible e A ↔ ∀ g ∈ gaugeGroup M, A ≠ gaugeTransform e g 0 := by
  refine ⟨fun hi g hg hAg => not_isIrreducible_gaugeTransform_zero hg (hAg ▸ hi), fun hne => ?_⟩
  by_contra hi
  obtain ⟨g, hg, hAg⟩ := h.2.2 A hA hi
  exact hne g hg hAg

/-- A trajectory of index one has a decaying solution of the linearised equation which is not
zero. -/
theorem HasIndexOne.exists_ne_zero {A : ℝ → Form M} (h : HasIndexOne P π A) :
    ∃ u ∈ sections e, u ≠ 0 ∧ linearizedOperator P π A u = 0 := by
  obtain ⟨m, v, z, hv, hk, -⟩ := h
  exact ⟨v 0, (hk 0).1, hv.ne_zero 0, (hk 0).2⟩

/-- A path whose linearised equation has no decaying solution but zero does not have index one, as
for the constant path at a non-degenerate critical point. -/
theorem not_hasIndexOne_of_injective {A : ℝ → Form M}
    (h : ∀ u ∈ sections e, linearizedOperator P π A u = 0 → u = 0) :
    ¬ HasIndexOne P π A := fun hA =>
  let ⟨u, hu, hne, h0⟩ := hA.exists_ne_zero
  hne (h u hu h0)

/-- A transverse path whose decaying solutions of the linearised equation are the multiples of its
velocity, a line, has index one: the point of a one-dimensional moduli space. -/
theorem hasIndexOne_of_line {A : ℝ → Form M} (hne : velocity A ≠ 0) (hv : velocity A ∈ sections e)
    (h0 : linearizedOperator P π A (velocity A) = 0)
    (hon : ∀ w ∈ sections e, ∃ u ∈ sections e, linearizedOperator P π A u = w)
    (hline : ∀ u ∈ sections e, linearizedOperator P π A u = 0 → ∃ c : ℝ, u = c • velocity A) :
    HasIndexOne P π A := by
  refine ⟨0, fun _ => velocity A, Fin.elim0,
    (linearIndependent_unique_iff (v := fun _ : Fin 1 => velocity A)).2 hne, fun _ => ⟨hv, h0⟩,
    fun u hu hu0 => ?_, fun j => j.elim0, fun w hw => ?_⟩
  · obtain ⟨c, rfl⟩ := hline u hu hu0
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  · obtain ⟨u, hu, hLu⟩ := hon w hw
    exact ⟨Fin.elim0, ⟨u, hu, by simpa using hLu⟩, fun c _ => funext fun j => j.elim0⟩

/-- A transverse path of index one whose velocity is a decaying solution of the linearised equation
has no other solutions but its multiples. -/
theorem HasIndexOne.kernel_eq {A : ℝ → Form M} (h : HasIndexOne P π A) (hne : velocity A ≠ 0)
    (hv : velocity A ∈ sections e) (h0 : linearizedOperator P π A (velocity A) = 0)
    (hzero : (0 : PairPath M) ∈ sections e ∧ linearizedOperator P π A 0 = 0)
    (hon : ∀ w ∈ sections e, ∃ u ∈ sections e, linearizedOperator P π A u = w)
    {u : PairPath M} (hu : u ∈ sections e) (hu0 : linearizedOperator P π A u = 0) :
    ∃ c : ℝ, u = c • velocity A := by
  classical
  obtain ⟨m, v, z, -, -, hspan, hz, huniq⟩ := h
  obtain rfl : m = 0 := by
    by_contra hm
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    obtain ⟨w, hw, hLw⟩ := hon (z j) (hz j)
    have h1 : (0 : Fin m → ℝ) = Pi.single j 1 := (huniq (z j) (hz j)).unique
      ⟨w, hw, by simp [hLw]⟩
      ⟨0, hzero.1, by simp [hzero.2, Pi.single_apply, ite_smul]⟩
    simpa using congrFun h1 j
  have hr : Set.range v = {v 0} := Set.ext fun x =>
    ⟨fun ⟨i, hi⟩ => hi ▸ congrArg v (Subsingleton.elim (α := Fin 1) i 0), fun h => ⟨0, h.symm⟩⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hr ▸ hspan u hu hu0)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hr ▸ hspan _ hv h0)
  have hd0 : d ≠ 0 := fun h => hne (by rw [← hd, h, zero_smul])
  exact ⟨c / d, by rw [← hd, smul_smul, div_mul_cancel₀ c hd0, hc]⟩

/-- A trajectory with a sign moves: an equation is positive on its velocity. -/
theorem IsTrajectorySign.velocity_ne_zero {fα fβ : Border (PairPath M) (PairPath M)}
    {A : ℝ → Form M} {σ : ℤ} (h : IsTrajectorySign P π fα fβ A σ) : velocity A ≠ 0 := by
  obtain ⟨-, ⟨bA, c, ⟨-, hn, hf, hpos, -⟩, -⟩, -⟩ := h
  intro hv
  have h0 : (0 : PairPath M) ∈ orientationSections e := by
    rw [← FarTopology.InstantonClosed.Cylinder.coe_orientationSubmodule]
    exact zero_mem _
  have h1 := hf.2.2.2.1 0 0 h0
  rw [zero_smul, zero_smul] at h1
  have := hpos ⟨0, by omega⟩
  rw [hv, h1] at this
  simp at this

/-- So a constant trajectory has no sign. -/
theorem not_isTrajectorySign_const (fα fβ : Border (PairPath M) (PairPath M)) (α : Form M)
    (σ : ℤ) : ¬ IsTrajectorySign P π fα fβ (fun _ => α) σ := fun h =>
  h.velocity_ne_zero (velocity_const α)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The sections that decay at both ends are sections on which orientations are taken. -/
theorem sections_subset_orientationSections : sections e ⊆ orientationSections e := by
  rintro u ⟨h1, h2, h3, δ, hδ, h4⟩
  refine ⟨h1, h2, h3, ⟨δ, hδ, fun j w => ?_⟩, fun η hη j w => ?_⟩
  · obtain ⟨C, hC⟩ := h4 j w
    exact ⟨C, fun t _ => hC t trivial⟩
  · obtain ⟨C, hC⟩ := h4 j w
    refine ⟨|C|, fun t _ x => ?_⟩
    have hle : C * Real.exp (-δ * |t|) ≤ |C| * Real.exp (η * |t|) :=
      mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg C)
    exact ⟨(hC t trivial x).1.trans hle, fun a => ((hC t trivial x).2 a).trans hle⟩

/-- A trajectory has at most one sign. -/
theorem IsTrajectorySign.unique {fα fβ : Border (PairPath M) (PairPath M)} {A : ℝ → Form M}
    {σ τ : ℤ} (h : IsTrajectorySign P π fα fβ A σ) (h' : IsTrajectorySign P π fα fβ A τ) :
    σ = τ := by
  obtain ⟨hu, ⟨bA, c, hp, hglue⟩, -⟩ := h
  exact h'.2.2 bA c hp σ hu hglue

/-- The sign of a trajectory is `1` or `-1`. -/
theorem IsTrajectorySign.eq_one_or_eq_neg_one {fα fβ : Border (PairPath M) (PairPath M)}
    {A : ℝ → Form M} {σ : ℤ} (h : IsTrajectorySign P π fα fβ A σ) : σ = 1 ∨ σ = -1 :=
  Int.isUnit_iff.1 h.1

/-- For given auxiliary framings the glued sign does not depend on the gluing length. -/
theorem GluesWithSign.unique {bA c fα fβ : Border (PairPath M) (PairPath M)} {A : ℝ → Form M}
    {σ τ : ℤ} (h : GluesWithSign P π bA c fα fβ A σ) (h' : GluesWithSign P π bA c fα fβ A τ) :
    σ = τ := by
  obtain ⟨T₀, hT⟩ := h
  obtain ⟨T₁, hT'⟩ := h'
  exact (hT _ (le_max_left T₀ T₁)).eq_sign (hT' _ (le_max_right T₀ T₁))

/-- An unparametrised trajectory has at most one sign, the same for all its parametrisations and
for all gauge transformations at its end. -/
theorem IsOrbitSign.unique {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    {O : Set (ℝ → Form M)} {σ τ : ℤ} (h : IsOrbitSign d a b O σ) (h' : IsOrbitSign d a b O τ) :
    σ = τ := by
  obtain ⟨⟨p, hp, hO⟩, hall⟩ := h
  exact (hall p hp hO).unique (h'.2 p hp hO)

/-- Its sign is `1` or `-1`. -/
theorem IsOrbitSign.isUnit {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    {O : Set (ℝ → Form M)} {σ : ℤ} (h : IsOrbitSign d a b O σ) : IsUnit σ := by
  obtain ⟨⟨p, hp, hO⟩, hall⟩ := h
  exact (hall p hp hO).1

/-- Where every trajectory has a sign, the count is the sum of the signs. -/
theorem count_eq_finsum (d : OrientationData P π) (a b : IrreducibleCriticalClass P π)
    (σ : Set (ℝ → Form M) → ℤ)
    (h : ∀ O ∈ trajectoryOrbits d a b, IsOrbitSign d a b O (σ O)) :
    count d a b = ∑ᶠ O ∈ trajectoryOrbits d a b, σ O := by
  rw [count, signedSum]
  refine finsum_mem_congr rfl fun O hO => ?_
  have hu : ∃! τ, IsOrbitSign d a b O τ := ⟨σ O, h O hO, fun τ hτ => hτ.unique (h O hO)⟩
  rw [dif_pos hu]
  exact hu.choose_spec.1.unique (h O hO)

/-- A single trajectory with the sign `σ` counts `σ`. -/
theorem count_eq_of_singleton (d : OrientationData P π) (a b : IrreducibleCriticalClass P π)
    (O : Set (ℝ → Form M)) (σ : ℤ) (hO : trajectoryOrbits d a b = {O})
    (hσ : IsOrbitSign d a b O σ) : count d a b = σ := by
  rw [count_eq_finsum d a b (fun _ => σ) (by simp [hO, hσ]), hO, finsum_mem_singleton]

/-- Two trajectories with opposite signs cancel. -/
theorem count_eq_zero_of_pair (d : OrientationData P π) (a b : IrreducibleCriticalClass P π)
    (O O' : Set (ℝ → Form M)) (hne : O ≠ O') (hO : trajectoryOrbits d a b = {O, O'})
    (h : IsOrbitSign d a b O 1) (h' : IsOrbitSign d a b O' (-1)) : count d a b = 0 := by
  classical
  rw [count_eq_finsum d a b (fun Q => if Q = O then 1 else -1), hO, finsum_mem_pair hne]
  · simp [hne.symm]
  · rw [hO]
    rintro Q (rfl | rfl)
    · simpa using h
    · simpa [hne.symm] using h'

/-- The points of the moduli space are the orbits of the trajectories of index one of the perturbed
functional: the perturbed instantons on the cylinder over the manifold with the orientation opposite
to that of the frame are its downward gradient lines. -/
theorem trajectoryOrbits_eq_orbits_of_trajectories (d : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) :
    trajectoryOrbits d a b = (fun p => translationOrbit p.1) '' indexOneTrajectories d a b :=
  trajectoryOrbits_eq_image d a b

/-- The trajectories from `a` to `b` are the same whichever representative stands for `b`. -/
theorem trajectoryOrbits_eq_of_rep_eq (d d' : OrientationData P π)
    (a b : IrreducibleCriticalClass P π)
    (ha : d.rep a = d'.rep a) : trajectoryOrbits d a b = trajectoryOrbits d' a b := by
  suffices key : ∀ d d' : OrientationData P π, d.rep a = d'.rep a →
      trajectoryOrbits d a b ⊆ trajectoryOrbits d' a b from
    (key d d' ha).antisymm (key d' d ha.symm)
  intro d d' ha O hO
  obtain ⟨⟨A, g⟩, ⟨hg, hA, hi⟩, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
  obtain ⟨B, hB, hb⟩ := (d.representative b).2
  obtain ⟨B', hB', hb'⟩ := (d'.representative b).2
  obtain ⟨k, hk, hkB⟩ := (criticalClass_mk_eq_iff B' B).1 (hb'.trans hb.symm)
  refine mem_trajectoryOrbits_iff.2
    ⟨(A, fun x => k x * g x), ⟨mul_mem_gaugeGroup hk hg, ?_, hi⟩, rfl⟩
  rw [← ha, gaugeTransform_mul e hk hg]
  show IsFlowLine P π _ (gaugeTransform e g (gaugeTransform e k (d'.representative b).1)) A
  rw [← hB', ← hkB, hB]
  exact hA

/-- A class has at most one degree. -/
theorem HasDegree.unique {a : IrreducibleCriticalClass P π} {i j : ZMod 8} (h : HasDegree a i)
    (h' : HasDegree a j) : i = j := by
  obtain ⟨B, hB, hi⟩ := h.1
  exact h'.2 B hB i hi

/-- The grading of any connection in a class with a degree is that degree. -/
theorem HasDegree.eq_of_isGrade {a : IrreducibleCriticalClass P π} {i j : ZMod 8}
    (h : HasDegree a i)
    (d : OrientationData P π) (hj : IsGrade P π (d.rep a) j) : j = i := by
  obtain ⟨B, hB, ha⟩ := (d.representative a).2
  have hBd : B.1 = d.rep a := hB
  exact h.2 B ha j (hBd.symm ▸ hj)

/-- The chains of two different degrees meet in zero, whichever the orientation data. -/
theorem disjoint_degreePart (d d' : OrientationData P π) {i j : ZMod 8} (hij : i ≠ j) :
    Disjoint (degreePart d i) (degreePart d' j) :=
  Finsupp.disjoint_supported_supported
    (Set.disjoint_left.2 fun _ hi hj => hij (hi.unique hj))

/-- The coefficient of `b` in the boundary of `a` is `n(a, b)`. -/
theorem differential_single_apply [Finite (IrreducibleCriticalClass P π)] (d : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) :
    differential d (Finsupp.single a 1) b = count d a b := by
  classical
  have := Fintype.ofFinite (IrreducibleCriticalClass P π)
  simp [differential, matrixMap, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

/-- The coefficient of `b` in `∂ a` is the count of the trajectories from `a` to `b`, also where
there are infinitely many classes but trajectories from `a` to finitely many only. -/
theorem differential_single_apply_of_finite (d : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) (h : {c | count d a c ≠ 0}.Finite) :
    differential d (Finsupp.single a 1) b = count d a b := by
  classical
  have hs : (Function.support fun c => Finsupp.single c (count d a c)) ⊆ h.toFinset :=
    fun c hc => by simpa using hc
  rw [differential, matrixMap, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_support_subset _ hs, Finsupp.finsetSum_apply]
  by_cases hb : count d a b = 0
  · simp +contextual [Finsupp.single_apply, hb]
  · simp [Finsupp.single_apply, hb]

/-- Where the differential vanishes the homology is the free group on the generators. -/
theorem nonempty_homology_equiv_of_differential_eq_zero (d : OrientationData P π)
    (h : differential d = 0) : Nonempty (homology d ≃+ (IrreducibleCriticalClass P π →₀ ℤ)) := by
  have hr : ((differential d).range.toAddSubgroup.addSubgroupOf
      (differential d).ker.toAddSubgroup) = ⊥ := by
    rw [h]
    ext x
    simp
  have hk : (differential d).ker.toAddSubgroup = ⊤ := by
    rw [h]
    ext x
    simp
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hr).trans
    (QuotientAddGroup.quotientBot)).trans ((AddEquiv.addSubgroupCongr hk).trans
      AddSubgroup.topEquiv)⟩

/-- A class is oriented by a framing of the operator of its representative, which after the time
`0` is the linearised operator of the constant path there and before the time `-1` is complex
linear. -/
theorem OrientationData.framing_endOperator (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) (u : PairPath M) :
    (d.framing a).IsFraming (endOperator P π (d.rep a)) (orientationSections e)
        (orientationSections e) (evalForms M) ∧
      (∀ t, 0 ≤ t →
        endOperator P π (d.rep a) u t = linearizedOperator P π (fun _ => d.rep a) u t) ∧
      ∀ t ≤ -1, endOperator P π (d.rep a) u t =
        timeDeriv u t + deformedOperator (hessian P π (d.rep a)) 1 (u t) :=
  ⟨(d.orientation a).2, fun _ => endOperator_apply_of_nonneg _ u,
    fun _ => endOperator_apply_of_le _ u⟩

/-- The vectors of an orientation are paths with imaginary values that decay late, with all their
derivatives. -/
theorem OrientationData.framing_vectors (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) (j : Fin (d.framing a).m) :
    (∀ t x, (((d.framing a).ψ j t).1 x).re = 0 ∧ ∀ i, (((d.framing a).ψ j t).2 i x).re = 0) ∧
      IsExpSmall e (Set.Ici 0) ((d.framing a).ψ j) :=
  have h := (d.orientation a).2.1 j
  ⟨h.2.2.1, h.2.2.2.1⟩

/-- Where the differential is injective on the chains of a degree, that degree has no homology:
the classes are those of cycles. -/
theorem subsingleton_gradedHomology_of_injOn (d : OrientationData P π) (j : ZMod 8)
    (h : ∀ x ∈ degreePart d j, differential d x = 0 → x = 0) :
    Subsingleton (gradedHomology d j) := by
  refine ⟨fun v w => Quotient.inductionOn₂ v w fun x y => ?_⟩
  rw [show x = 0 from Subtype.ext (h x.1 x.2.1 x.2.2),
    show y = 0 from Subtype.ext (h y.1 y.2.1 y.2.2)]

/-- Where every cycle of degree `j` bounds a chain of degree `j + 1`, degree `j` has no
homology. -/
theorem subsingleton_gradedHomology_of_exact (d : OrientationData P π) (j : ZMod 8)
    (h : ∀ x ∈ degreePart d j, differential d x = 0 →
      ∃ y ∈ degreePart d (j + 1), differential d y = x) :
    Subsingleton (gradedHomology d j) := by
  refine ⟨fun v w => Quotient.inductionOn₂ v w fun x y => (QuotientAddGroup.eq).2 ?_⟩
  rw [AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup, Submodule.mem_map]
  exact h _ (-x + y).2.1 (-x + y).2.2

/-- An injective differential leaves no homology. -/
theorem subsingleton_homology_of_injective (d : OrientationData P π)
    (h : Function.Injective (differential d)) : Subsingleton (homology d) := by
  have h0 : ∀ x : (differential d).ker.toAddSubgroup, x = 0 := fun x =>
    Subtype.ext (h (x.2.trans (map_zero _).symm))
  exact ⟨fun v w => Quotient.inductionOn₂ v w fun x y => by rw [h0 x, h0 y]⟩

/-- **On a simply connected manifold there is no generator** for the unperturbed functional: every
flat connection is a transform of the trivial one. -/
theorem isEmpty_criticalClass_zero_of_simplyConnected [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] : IsEmpty (IrreducibleCriticalClass P P.zero) := by
  have : Nonempty M := PathConnectedSpace.nonempty
  refine ⟨fun a => ?_⟩
  obtain ⟨A, rfl⟩ := a.exists_mk_eq
  have hA : IsConnection A.1 ∧ starCurvature e A.1 = 0 :=
    (Set.ext_iff.1 (criticalSet_zero_eq_flat P) A.1).1 A.2.1
  obtain ⟨g, hg, hAg⟩ := exists_eq_gaugeTransform_zero_of_simplyConnected hA.1 hA.2
  exact not_isIrreducible_gaugeTransform_zero hg (hAg ▸ A.2.2)

/-- Where there is no generator the homology vanishes, in every degree. -/
theorem subsingleton_homology_of_isEmpty (d : OrientationData P π)
    [IsEmpty (IrreducibleCriticalClass P π)] :
    Subsingleton (homology d) ∧ ∀ j, Subsingleton (gradedHomology d j) := by
  refine ⟨⟨fun a b => ?_⟩, fun j => ⟨fun a b => ?_⟩⟩ <;>
    exact QuotientAddGroup.induction_on a fun x => QuotientAddGroup.induction_on b fun y =>
      congrArg _ (Subtype.ext (Subsingleton.elim _ _))

/-! #### Reversing orientations -/

/-- Carrying a border along and reversing one of its equations commute. -/
theorem transport_negRow {U T : Type*} (f : T → T) (f' : U → U) (b : Border U T) (i : Fin b.n) :
    ∃ k : Fin (b.transport f f').n,
      (b.negRow i).transport f f' = (b.transport f f').negRow k := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact ⟨i, rfl⟩

/-- A border followed by one with a reversed equation is the joined border with that equation
reversed. -/
theorem append_negRow {U T : Type*} (b c : Border U T) (i : Fin c.n) :
    ∃ k : Fin (b.append c).n, b.append (c.negRow i) = (b.append c).negRow k := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := c
  change Fin n' at i
  refine ⟨Fin.natAdd n i, ?_⟩
  have h1 : (fun u => Fin.append (Q u) (Function.update (Q' u) i (-Q' u i))) = fun u =>
      Function.update (Fin.append (Q u) (Q' u)) (Fin.natAdd n i)
        (-Fin.append (Q u) (Q' u) (Fin.natAdd n i)) := by
    funext u k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · have : Fin.castAdd n' k ≠ Fin.natAdd n i := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [Function.update_of_ne this]
    · by_cases hk : k = i
      · subst hk; simp
      · have : Fin.natAdd n k ≠ Fin.natAdd n i := fun h => hk (Fin.natAdd_injective _ _ h)
        simp [Function.update_of_ne this, Function.update_of_ne hk]
  let B : Matrix (Fin (n + n')) (Fin (m + m')) ℝ := Matrix.of fun i j =>
    Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i
  have h2 : (Matrix.of fun (k : Fin (n + n')) j =>
      Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
        (fun i₂ => Fin.addCases 0 ((M'.updateRow i (-M' i)) i₂) j) k) =
      B.updateRow (Fin.natAdd n i) (-B (Fin.natAdd n i)) := by
    ext k l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · have : Fin.castAdd n' k ≠ Fin.natAdd n i := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [B, Matrix.updateRow_ne this]
    · by_cases hk : k = i
      · subst hk
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [B]
      · have : Fin.natAdd n k ≠ Fin.natAdd n i := fun h => hk (Fin.natAdd_injective _ _ h)
        simp [B, Matrix.updateRow_ne this, Matrix.updateRow_ne hk]
  exact congrArg₂ (fun q z => (⟨m + m', n + n', Fin.append ψ ψ', q, z⟩ : Border U T)) h1 h2

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The forms of evaluation are closed under change of sign. -/
theorem neg_mem_evalForms {q : PairPath M → ℝ} (hq : q ∈ evalForms M) :
    (fun u => -q u) ∈ evalForms M := by
  obtain ⟨p, w, rfl⟩ := hq
  exact ⟨p, -w, funext fun u => by simp [Finset.sum_neg_distrib]; ring⟩

/-- Reversing an equation of either end reverses the glued sign. -/
theorem GluesWithSign.negRow {bA c fα fβ : Border (PairPath M) (PairPath M)} {A : ℝ → Form M}
    {σ : ℤ} (h : GluesWithSign P π bA c fα fβ A σ) :
    (∀ i, GluesWithSign P π bA c (fα.negRow i) fβ A (-σ)) ∧
      ∀ i, GluesWithSign P π bA c fα (fβ.negRow i) A (-σ) := by
  obtain ⟨T₀, hT⟩ := h
  refine ⟨fun i => ⟨T₀, fun T hT₀ => ?_⟩, fun i => ⟨T₀, fun T hT₀ => ?_⟩⟩
  all_goals
    have hts := hT T hT₀
    obtain ⟨⟨S, hS, hlin⟩, -⟩ := hts.1 1 ⟨zero_le_one, le_rfl⟩
    rw [← hS] at hts ⊢
  · obtain ⟨j, hj⟩ := transport_negRow (shift (-T)) (shift T) fα i
    obtain ⟨k, hk⟩ := append_negRow (bA.transport (shift T) (shift (-T)))
      (fα.transport (shift (-T)) (shift T)) j
    rw [hj, hk]
    exact hts.negRow_left (fun q hq => neg_mem_evalForms hq) S.zero_mem
      (fun _ hv _ hw => S.sub_mem hv hw) k
  · obtain ⟨j, hj⟩ := transport_negRow (shift T) (shift (-T)) fβ i
    obtain ⟨k, hk⟩ := append_negRow (c.transport (shift (-T)) (shift T))
      (fβ.transport (shift T) (shift (-T))) j
    rw [hj, hk]
    exact hts.negRow_right hlin (fun q hq => neg_mem_evalForms hq) k

/-- Reversing the orientation of either end reverses the sign of a trajectory. -/
theorem isTrajectorySign_negRow_iff (fα fβ : Border (PairPath M) (PairPath M))
    (A : ℝ → Form M) (σ : ℤ) :
    (∀ i, IsTrajectorySign P π (fα.negRow i) fβ A σ ↔ IsTrajectorySign P π fα fβ A (-σ)) ∧
      ∀ i, IsTrajectorySign P π fα (fβ.negRow i) A σ ↔ IsTrajectorySign P π fα fβ A (-σ) := by
  have key : ∀ gα gβ : Border (PairPath M) (PairPath M),
      (∀ bA c τ, GluesWithSign P π bA c gα gβ A τ ↔ GluesWithSign P π bA c fα fβ A (-τ)) →
      (IsTrajectorySign P π gα gβ A σ ↔ IsTrajectorySign P π fα fβ A (-σ)) := by
    intro gα gβ h
    simp only [IsTrajectorySign, h, IsUnit.neg_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₃_congr fun bA c _ => ?_
    refine ⟨fun hall τ hu hτ => ?_, fun hall τ hu hτ => ?_⟩
    · have := hall (-τ) (IsUnit.neg_iff _ |>.2 hu) (by rwa [neg_neg])
      omega
    · have := hall (-τ) (IsUnit.neg_iff _ |>.2 hu) hτ
      omega
  refine ⟨fun i => key _ _ fun bA c τ => ⟨fun h => ?_, fun h => ?_⟩,
    fun i => key _ _ fun bA c τ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa only [Border.negRow_negRow] using h.negRow.1 i
  · simpa using h.negRow.1 i
  · simpa only [Border.negRow_negRow] using h.negRow.2 i
  · simpa using h.negRow.2 i

open Classical in
/-- The data with the orientation of the class `a₀` reversed, by one equation of its framing. -/
def OrientationData.reverseAt (d : OrientationData P π) (a₀ : IrreducibleCriticalClass P π)
    (i : Fin (d.framing a₀).n) : OrientationData P π where
  representative := d.representative
  orientation := Function.update d.orientation a₀
    ⟨(d.framing a₀).negRow i,
      (d.orientation a₀).2.negRow (fun _ hq => neg_mem_evalForms hq) i⟩

open Classical in
/-- The factor of the generator `a` when the orientation of `a₀` is reversed. -/
def reversalSign (a₀ a : IrreducibleCriticalClass P π) : ℤ := if a = a₀ then -1 else 1

theorem reversalSign_mul_self (a₀ a : IrreducibleCriticalClass P π) :
    reversalSign a₀ a * reversalSign a₀ a = 1 := by
  unfold reversalSign; split_ifs <;> rfl

/-- Reversing the orientation of one class multiplies the signs of the trajectories from `a` to
`b` by the factors of `a` and of `b`. -/
theorem isOrbitSign_reverseAt (d : OrientationData P π) (a₀ : IrreducibleCriticalClass P π)
    (i : Fin (d.framing a₀).n) (a b : IrreducibleCriticalClass P π) (O : Set (ℝ → Form M)) (σ : ℤ) :
    IsOrbitSign (d.reverseAt a₀ i) a b O σ ↔
      IsOrbitSign d a b O (reversalSign a₀ a * reversalSign a₀ b * σ) := by
  classical
  have hne : ∀ x, x ≠ a₀ → (d.reverseAt a₀ i).framing x = d.framing x := fun x hx =>
    congrArg Subtype.val (Function.update_of_ne hx _ d.orientation)
  have heq : (d.reverseAt a₀ i).framing a₀ = (d.framing a₀).negRow i :=
    congrArg Subtype.val (Function.update_self a₀ _ d.orientation)
  refine and_congr Iff.rfl (forall₃_congr fun p _ _ => ?_)
  by_cases ha : a = a₀ <;> by_cases hb : b = a₀
  · subst ha hb
    obtain ⟨k, hk⟩ := transport_negRow (gaugeConj p.2) (gaugeConj p.2⁻¹) (d.framing b) i
    rw [heq, hk, (isTrajectorySign_negRow_iff (d.framing b) _ _ _).1 i,
      (isTrajectorySign_negRow_iff _ ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹))
        _ _).2 k]
    simp [reversalSign]
  · subst ha
    rw [heq, hne b hb, (isTrajectorySign_negRow_iff (d.framing a) _ _ _).1 i]
    simp [reversalSign, hb]
  · subst hb
    obtain ⟨k, hk⟩ := transport_negRow (gaugeConj p.2) (gaugeConj p.2⁻¹) (d.framing b) i
    rw [heq, hne a ha, hk, (isTrajectorySign_negRow_iff _
      ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) _ _).2 k]
    simp [reversalSign, ha]
  · rw [hne a ha, hne b hb]
    simp [reversalSign, ha, hb]

/-- Reversing the orientation of one class changes `n(a, b)` by the factors of `a` and `b`. -/
theorem count_reverseAt (d : OrientationData P π) (a₀ : IrreducibleCriticalClass P π)
    (i : Fin (d.framing a₀).n) (a b : IrreducibleCriticalClass P π) :
    count (d.reverseAt a₀ i) a b = reversalSign a₀ a * reversalSign a₀ b * count d a b := by
  classical
  obtain ⟨k, hk, hkk⟩ : ∃ k, (k = 1 ∨ k = -1) ∧ reversalSign a₀ a * reversalSign a₀ b = k :=
    ⟨_, by unfold reversalSign; split_ifs <;> simp, rfl⟩
  have hR := isOrbitSign_reverseAt d a₀ i a b
  simp only [hkk] at hR
  have hS : trajectoryOrbits (d.reverseAt a₀ i) a b = trajectoryOrbits d a b :=
    trajectoryOrbits_eq_of_rep_eq _ _ a b rfl
  rw [hkk, count, signedSum, count, signedSum, hS]
  rcases hk with rfl | rfl
  · simp [hR]
  rw [neg_one_mul, ← finsum_neg_distrib]
  refine finsum_congr fun O => ?_
  by_cases hO : O ∈ trajectoryOrbits d a b
  · simp only [finsum_eq_if, if_pos hO]
    by_cases h : ∃! σ, IsOrbitSign d a b O σ
    · have h' : ∃! σ, IsOrbitSign (d.reverseAt a₀ i) a b O σ :=
        ⟨-h.choose, (hR O _).2 (by simpa using h.choose_spec.1),
          fun τ hτ => by linarith [((hR O τ).1 hτ).unique h.choose_spec.1]⟩
      rw [dif_pos h, dif_pos h']
      linarith [((hR O _).1 h'.choose_spec.1).unique h.choose_spec.1]
    · rw [dif_neg h, dif_neg fun h' => h ?_, neg_zero]
      exact ⟨-h'.choose, by simpa using (hR O _).1 h'.choose_spec.1,
        fun τ hτ => by linarith [h'.choose_spec.2 (-τ) ((hR O _).2 (by simpa using hτ))]⟩
  · simp [hO]

/-- The change of sign of one generator, an automorphism of the chains. -/
def reversalEquiv (a₀ : IrreducibleCriticalClass P π) :
    (IrreducibleCriticalClass P π →₀ ℤ) ≃ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ) :=
  LinearEquiv.ofInvolutive
    (Finsupp.linearCombination ℤ fun a => Finsupp.single a (reversalSign a₀ a))
    (fun x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single a n =>
        rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
          Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_assoc,
          reversalSign_mul_self, mul_one])

theorem reversalEquiv_single (a₀ a : IrreducibleCriticalClass P π) (n : ℤ) :
    reversalEquiv a₀ (Finsupp.single a n) = Finsupp.single a (reversalSign a₀ a * n) := by
  change Finsupp.linearCombination ℤ (fun a => Finsupp.single a (reversalSign a₀ a))
    (Finsupp.single a n) = _
  simp [mul_comm]

/-- **Reversing the orientation of a generator conjugates the differential** by the change of
sign of that generator. -/
theorem differential_reverseAt (d : OrientationData P π) (a₀ : IrreducibleCriticalClass P π)
    (i : Fin (d.framing a₀).n) :
    differential (d.reverseAt a₀ i) =
      (reversalEquiv a₀).toLinearMap ∘ₗ differential d ∘ₗ (reversalEquiv a₀).toLinearMap := by
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  have hmap : ∀ f : IrreducibleCriticalClass P π → (IrreducibleCriticalClass P π →₀ ℤ),
      reversalEquiv a₀ (∑ᶠ b, f b) = ∑ᶠ b, reversalEquiv a₀ (f b) :=
    fun f => AddEquiv.map_finsum (reversalEquiv a₀).toAddEquiv f
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, differential,
    matrixMap]
  rw [reversalEquiv_single, mul_one]
  simp only [Finsupp.linearCombination_single, one_smul, map_smul, hmap, smul_finsum]
  refine finsum_congr fun b => ?_
  rw [count_reverseAt, reversalEquiv_single, Finsupp.smul_single, smul_eq_mul, mul_assoc]

/-- So the homology does not see the reversal. -/
theorem nonempty_homology_reverseAt (d : OrientationData P π) (a₀ : IrreducibleCriticalClass P π)
    (i : Fin (d.framing a₀).n) : Nonempty (homology (d.reverseAt a₀ i) ≃+ homology d) := by
  have hD : ∀ x, differential (d.reverseAt a₀ i) x =
      reversalEquiv a₀ (differential d (reversalEquiv a₀ x)) := fun x => by
    rw [differential_reverseAt]; rfl
  have hE : ∀ x, reversalEquiv a₀ (reversalEquiv a₀ x) = x :=
    fun x => (reversalEquiv a₀).symm_apply_apply x
  set D := differential d
  set D' := differential (d.reverseAt a₀ i)
  let φ : D'.ker.toAddSubgroup ≃+ D.ker.toAddSubgroup :=
    { toFun := fun x => ⟨reversalEquiv a₀ x.1, by
        have h : D' x.1 = 0 := x.2
        rw [hD] at h
        simpa using h⟩
      invFun := fun x => ⟨reversalEquiv a₀ x.1, by
        have h : D x.1 = 0 := x.2
        simp [hD, hE, h]⟩
      left_inv := fun x => Subtype.ext (hE x.1)
      right_inv := fun x => Subtype.ext (hE x.1)
      map_add' := fun x y => Subtype.ext (map_add (reversalEquiv a₀) x.1 y.1) }
  refine ⟨QuotientAddGroup.congr _ _ φ ?_⟩
  ext x
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
    LinearMap.mem_range]
  constructor
  · rintro ⟨y, ⟨z, hz⟩, rfl⟩
    exact ⟨reversalEquiv a₀ z, by
      show _ = reversalEquiv a₀ y.1
      rw [← hz, hD, hE]⟩
  · rintro ⟨z, hz⟩
    exact ⟨φ.symm x, ⟨reversalEquiv a₀ z, by
      show _ = reversalEquiv a₀ x.1
      rw [hD, hE, hz]⟩, φ.apply_symm_apply x⟩

end General

section Homology

open CategoryTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- Where the differential squares to zero, the homology is that of the short complex which the
differential forms with itself. -/
theorem nonempty_homology_iso_shortComplex (d : OrientationData P π)
    (h : ∀ x, differential d (differential d x) = 0) :
    Nonempty (homology d ≅
      (ShortComplex.mk (AddCommGrpCat.ofHom (differential d).toAddMonoidHom)
        (AddCommGrpCat.ofHom (differential d).toAddMonoidHom)
        (AddCommGrpCat.ext h)).homology) := by
  set S := ShortComplex.mk (AddCommGrpCat.ofHom (differential d).toAddMonoidHom)
    (AddCommGrpCat.ofHom (differential d).toAddMonoidHom) (AddCommGrpCat.ext h)
  let e : (differential d).ker.toAddSubgroup ≃+ S.g.hom.ker := AddEquiv.refl _
  refine ⟨(QuotientAddGroup.congr _ _ e ?_).toAddCommGrpIso ≪≫ S.abHomologyIso.symm⟩
  ext x
  exact ⟨fun ⟨_, ⟨y, hy⟩, hx⟩ => ⟨y, hx ▸ Subtype.ext hy⟩,
    fun ⟨y, hy⟩ => ⟨x, ⟨y, congrArg Subtype.val hy⟩, rfl⟩⟩

/-- Where the differential squares to zero and lowers the degree by one, the homology of a degree
is that of the short complex of the chains of three neighbouring degrees. -/
theorem nonempty_gradedHomology_iso_shortComplex (d : OrientationData P π)
    (h : ∀ x, differential d (differential d x) = 0)
    (hdeg : ∀ i, ∀ x ∈ degreePart d (i + 1), differential d x ∈ degreePart d i) (j : ZMod 8) :
    Nonempty (gradedHomology d (j + 1) ≅
      (ShortComplex.mk
        (AddCommGrpCat.ofHom ((differential d).restrict (hdeg (j + 1))).toAddMonoidHom)
        (AddCommGrpCat.ofHom ((differential d).restrict (hdeg j)).toAddMonoidHom)
        (AddCommGrpCat.ext fun x => Subtype.ext (h x))).homology) := by
  set S := ShortComplex.mk
    (AddCommGrpCat.ofHom ((differential d).restrict (hdeg (j + 1))).toAddMonoidHom)
    (AddCommGrpCat.ofHom ((differential d).restrict (hdeg j)).toAddMonoidHom)
    (AddCommGrpCat.ext fun x => Subtype.ext (h x))
  let e : (degreePart d (j + 1) ⊓ (differential d).ker : Submodule ℤ _).toAddSubgroup ≃+
      S.g.hom.ker :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(QuotientAddGroup.congr _ _ e ?_).toAddCommGrpIso ≪≫ S.abHomologyIso.symm⟩
  ext x
  exact ⟨fun ⟨_, ⟨y, hy, hx⟩, he⟩ => ⟨⟨y, hy⟩, he ▸ Subtype.ext (Subtype.ext hx)⟩,
    fun ⟨y, hy⟩ => ⟨e.symm x, ⟨y.1, y.2, congrArg (fun z => z.1.1) hy⟩, rfl⟩⟩

end Homology

/-! ### The algebra -/

/-- As the parameter runs from `0` to `1` the switched time runs from `t - T` to `t + T`. -/
theorem switchTime_ends : ∀ T t : ℝ, switchTime T 0 t = t - T ∧ switchTime T 1 t = t + T :=
  fun T t => ⟨by simp [switchTime], by simp [switchTime]; ring⟩

/-- A border with one function, constantly one, is positive on the zero path. -/
theorem isPositiveOn_one :
    IsPositiveOn (⟨0, 1, Fin.elim0, fun _ _ => 1, 0⟩ :
      Border (PairPath Unit) (PairPath Unit)) 0 :=
  fun _ => one_pos

/-- The signs `1` and `-1` cancel. -/
theorem signedSum_pair : signedSum ({1, -1} : Set ℤ) (fun x σ => σ = x) = 0 := by
  classical
  have h : ∀ x : ℤ, ∃! σ : ℤ, σ = x := fun x => ⟨x, rfl, fun _ h => h⟩
  rw [signedSum, finsum_mem_pair (by decide), dif_pos (h 1), dif_pos (h (-1)),
    (h 1).choose_spec.1, (h (-1)).choose_spec.1]
  norm_num

/-- The matrix `(-1)` reverses the generator. -/
theorem matrixMap_neg_one :
    matrixMap (fun _ _ : Unit => (-1 : ℤ)) (Finsupp.single () 1) () = -1 := by
  simp [matrixMap, finsum_unique]

/-- The endomorphism `(x, y) ↦ (2 y, 0)` has homology of order two. -/
theorem endomorphismHomology_two :
    Nonempty (endomorphismHomology
      ((2 : ℤ) • (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)) ≃+ ZMod 2) := by
  set D : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (2 : ℤ) • (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)
  let f : D.ker.toAddSubgroup →+ ZMod 2 :=
    ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ)).comp (AddSubgroup.subtype _)
  have hf : Function.Surjective f := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨(n, 0), by simp [D]⟩, rfl⟩
  have hk : f.ker = D.range.toAddSubgroup.addSubgroupOf _ := by
    ext ⟨⟨x, y⟩, hy⟩
    have hy0 : y = 0 := by simpa [D] using hy
    subst hy0
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
      LinearMap.mem_range]
    show ((x : ℤ) : ZMod 2) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(0, k), Prod.ext (by simpa [D] using hk.symm) (by simp [D])⟩
    · rintro ⟨⟨u, k⟩, hk⟩
      exact ⟨k, by simpa [D] using (congrArg Prod.fst hk).symm⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩

/-- A path and its translate by one unit of time are one point of the moduli space. -/
theorem translationOrbit_unit :
    translationOrbit (fun (t : ℝ) (_ : Fin 3) (_ : Unit) => (t : ℍ[ℝ])) =
      translationOrbit (fun (t : ℝ) (_ : Fin 3) (_ : Unit) => ((t + 1 : ℝ) : ℍ[ℝ])) :=
  (translationOrbit_translate (fun (t : ℝ) (_ : Fin 3) (_ : Unit) => (t : ℍ[ℝ])) 1).symm

/-- The velocity of a path of constant velocity `i, j, k`, at the time it passes `(i, j, k)`. -/
theorem velocity_line :
    velocity (fun (t : ℝ) a (_ : Manifold.FlatTorus 3) => (t + 1) • SingularInstanton.imUnit a) 0 =
      (0, fun a _ => SingularInstanton.imUnit a) := by
  refine Prod.ext rfl (funext fun a => funext fun x => ?_)
  exact (((hasDerivAt_id (0 : ℝ)).add_const 1).smul_const _).deriv.trans (one_smul ℝ _)

/-- A complex with one generator in degree `1` sent to twice the one in degree `0`: the cycle of
degree `0` is not a boundary but twice it is. -/
theorem degreeHomology_two :
    let D : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (2 : ℤ) • (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)
    let deg : ZMod 8 → Submodule ℤ (ℤ × ℤ) := fun j =>
      if j = 0 then (LinearMap.inl ℤ ℤ ℤ).range
      else if j = 1 then (LinearMap.inr ℤ ℤ ℤ).range else ⊥
    Nonempty (degreeHomology D deg 0 ≃+ ZMod 2) := by
  intro D deg
  let f : (deg 0 ⊓ D.ker : Submodule ℤ (ℤ × ℤ)).toAddSubgroup →+ ZMod 2 :=
    ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ)).comp (AddSubgroup.subtype _)
  have hf : Function.Surjective f := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨(n, 0), ⟨by simp [deg], by simp [D]⟩⟩, rfl⟩
  have hk : f.ker = ((deg (0 + 1)).map D).toAddSubgroup.addSubgroupOf _ := by
    ext ⟨⟨x, y⟩, hx, hy⟩
    obtain ⟨x', hx'⟩ : (x, y) ∈ (LinearMap.inl ℤ ℤ ℤ).range := by simpa [deg] using hx
    have hy0 : y = 0 := (congrArg Prod.snd hx').symm
    subst hy0
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
      Submodule.mem_map]
    have hdeg : deg (0 + 1) = (LinearMap.inr ℤ ℤ ℤ).range := by
      simp [deg, show (1 : ZMod 8) ≠ 0 by decide]
    rw [hdeg]
    show ((x : ℤ) : ZMod 2) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(0, k), ⟨k, rfl⟩, Prod.ext (by simpa [D] using hk.symm) (by simp [D])⟩
    · rintro ⟨v, ⟨k, rfl⟩, hk⟩
      exact ⟨k, by simpa [D] using (congrArg Prod.fst hk).symm⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩

/-- In the same complex the chain of degree `1` is no cycle, so the homology of that degree
vanishes. -/
theorem degreeHomology_one :
    let D : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (2 : ℤ) • (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)
    let deg : ZMod 8 → Submodule ℤ (ℤ × ℤ) := fun j =>
      if j = 0 then (LinearMap.inl ℤ ℤ ℤ).range
      else if j = 1 then (LinearMap.inr ℤ ℤ ℤ).range else ⊥
    Subsingleton (degreeHomology D deg 1) := by
  intro D deg
  have h0 : ∀ v : (deg 1 ⊓ D.ker : Submodule ℤ (ℤ × ℤ)).toAddSubgroup, v = 0 := by
    rintro ⟨v, hv, hk⟩
    obtain ⟨y, rfl⟩ : v ∈ (LinearMap.inr ℤ ℤ ℤ).range := by
      simpa [deg, show (1 : ZMod 8) ≠ 0 by decide] using hv
    have hy : y = 0 := by simpa [D] using hk
    exact Subtype.ext (by simp [hy])
  exact ⟨Quotient.ind₂ fun v w => by rw [h0 v, h0 w]⟩

/-! ### Manifolds with generators -/

/-- Without perturbation the half-turn manifold has a generator: a flat connection that only the
constants `1` and `-1` fix. -/
theorem nonempty_irreducibleCriticalClass_halfTurn :
    Nonempty (IrreducibleCriticalClass (loopFreeFamily halfTurnModel)
      (loopFreeFamily halfTurnModel).zero) :=
  ⟨IrreducibleCriticalClass.mk ⟨GaugeAnalysis.HalfTurnFlat.connection,
    GaugeAnalysis.HalfTurnFlat.mem_criticalSet_zero _,
    GaugeAnalysis.HalfTurnFlat.isIrreducible_connection⟩⟩

/-- On the Poincaré sphere, in some frame, every constant cylinder function has a generator and
orientation data: a framing of the operator of each generator, on sections that do not all
vanish. -/
theorem exists_orientationData_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      (∃ u ∈ orientationSections e, u ≠ 0) ∧
        ∀ π : (loopFreeFamily e).Element,
          Nonempty (IrreducibleCriticalClass (loopFreeFamily e) π) ∧
            Nonempty (OrientationData (loopFreeFamily e) π) := by
  obtain ⟨e, he⟩ := GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_orientationData
  exact ⟨e, GaugeAnalysis.InstantonClosed.exists_ne_zero_mem_orientationSections e,
    fun π => ⟨(he π).2, (he π).1⟩⟩

/-- On the Poincaré sphere the orientation data of some frame choose a connection that is not the
trivial one. -/
theorem exists_rep_ne_zero_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (π : (loopFreeFamily e).Element) (d : OrientationData (loopFreeFamily e) π)
      (a : IrreducibleCriticalClass (loopFreeFamily e) π), d.rep a ≠ 0 := by
  obtain ⟨e, -, he⟩ := exists_orientationData_poincare
  obtain ⟨⟨a⟩, ⟨d⟩⟩ := he (loopFreeFamily e).zero
  obtain ⟨⟨-, hirr⟩, -⟩ := d.rep_spec a
  have : Nonempty (Manifold3.SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  refine ⟨e, _, d, a, fun h => not_isIrreducible_gaugeTransform_zero (e := e)
    one_mem_gaugeGroup ?_⟩
  show IsIrreducible e (gaugeTransform e 1 0)
  rw [(gaugeTransform_center e 0).1, ← h]
  exact hirr

/-- On the Poincaré sphere with constant cylinder functions the chains are graded: there are
generators, and each of them lies in the chain group of one degree and of no other. -/
theorem exists_generator_degreePart_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element,
        Nonempty (IrreducibleCriticalClass (loopFreeFamily e) π) ∧
          ∃ d : OrientationData (loopFreeFamily e) π,
            ∀ a, ∃! j : ZMod 8, Finsupp.single a (1 : ℤ) ∈ degreePart d j := by
  obtain ⟨e, he⟩ := GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_degree
  refine ⟨e, fun π => ?_⟩
  obtain ⟨-, huniq, d, j, hj⟩ := he π
  refine ⟨?_, d, fun a => ?_⟩
  · by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hj (eq_bot_iff.2 fun x _ => by simp [Subsingleton.elim x 0])
  · simpa [degreePart, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero] using huniq a

/-- On the Poincaré sphere, with constant cylinder functions, the differential lowers the degree
by one, the homology is the product of the eight groups, and although the constant path at a
generator is a trajectory from it to itself, no trajectory of index one is. -/
theorem exists_graded_complex_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element, ∃ d : OrientationData (loopFreeFamily e) π,
        (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
          Nonempty (homology d ≃+ ((j : ZMod 8) → gradedHomology d j)) ∧
          ∃ a, IsFlowLine (loopFreeFamily e) π (d.rep a) (d.rep a) (fun _ => d.rep a) ∧
            trajectoryOrbits d a a = ∅ ∧ count d a a = 0 :=
  GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_graded_complex

/-- On a perturbed flat torus a moving trajectory of index one between two different generators is
a point of the moduli space, also for orientation data in whose representative of the second
generator it does not end: the end counts up to gauge. -/
theorem exists_trajectory_moved_end_torus :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d d' : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π)
      (A : ℝ → Form (Manifold.FlatTorus 3)),
      a ≠ b ∧ velocity A ≠ 0 ∧ d'.rep a = d.rep a ∧ d'.rep b ≠ d.rep b ∧
        IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) A ∧
        HasIndexOne P.toPerturbationFamily π A ∧ IsRegular P.toPerturbationFamily π A ∧
        translationOrbit A ∈ trajectoryOrbits d a b ∧
        translationOrbit A ∈ trajectoryOrbits d' a b ∧
        ∀ A' ∈ translationOrbit A,
          ¬ IsFlowLine P.toPerturbationFamily π (d'.rep a) (d'.rep b) A' :=
  GaugeAnalysis.TorusTrajectory.exists_trajectoryOrbits_moved_end

/-- **The trajectories have a direction**: on that torus the point of the moduli space from `a` to
`b` is none from `b` to `a`, nor for any other pair of generators. -/
theorem exists_trajectoryOrbits_directed_torus :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π)
      (A : ℝ → Form (Manifold.FlatTorus 3)),
      a ≠ b ∧ IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) A ∧
        translationOrbit A ∈ trajectoryOrbits d a b ∧
        translationOrbit A ∉ trajectoryOrbits d b a ∧
        ∀ a' b', translationOrbit A ∈ trajectoryOrbits d a' b' → a' = a ∧ b' = b := by
  obtain ⟨P, π, d, a, b, A, hab, hA, -, h⟩ :=
    GaugeAnalysis.TorusTrajectory.exists_trajectoryOrbits_directed
  exact ⟨P, π, d, a, b, A, hab, hA, h⟩

/-- The point of that moduli space has a sign: the moving trajectory of index one, whose velocity
solves the linearised equation, has a sign for the framings of its two ends, and so has its
orbit. -/
theorem exists_orbit_sign_torus :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π)
      (A : ℝ → Form (Manifold.FlatTorus 3)) (σ : ℤ),
      a ≠ b ∧ velocity A ≠ 0 ∧ velocity A ∈ orientationSections torusModel ∧
        linearizedOperator P.toPerturbationFamily π A (velocity A) = 0 ∧ IsUnit σ ∧
        translationOrbit A ∈ trajectoryOrbits d a b ∧
        IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) A σ ∧
        IsOrbitSign d a b (translationOrbit A) σ :=
  GaugeAnalysis.TorusTrajectory.exists_isOrbitSign

/-- That sign is the one of the direction of the flow: the framing of the trajectory by an equation
which is positive on its velocity, not on minus its velocity, glues with it. -/
theorem exists_orbit_sign_torus_velocity :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π)
      (A : ℝ → Form (Manifold.FlatTorus 3)) (σ : ℤ)
      (bA c : Border (PairPath (Manifold.FlatTorus 3)) (PairPath (Manifold.FlatTorus 3))),
      a ≠ b ∧ IsTrajectorySign P.toPerturbationFamily π (d.framing a) (d.framing b) A σ ∧
        bA.m = 0 ∧ bA.n = 1 ∧ (∀ i, 0 < bA.Q (velocity A) i) ∧
        bA.IsFraming (linearizedOperator P.toPerturbationFamily π A)
          (orientationSections torusModel) (orientationSections torusModel)
          (evalForms (Manifold.FlatTorus 3)) ∧
        c.IsComplexFraming
          (pathOperator (fun t => hessian P.toPerturbationFamily π (A t)) fun _ => 1)
          (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections torusModel)
          (orientationSections torusModel) (evalForms (Manifold.FlatTorus 3)) ∧
        GluesWithSign P.toPerturbationFamily π bA c (d.framing a) (d.framing b) A σ := by
  obtain ⟨P, π, d, a, b, A, σ, hab, -, -, -, -, -, hσ, -⟩ := exists_orbit_sign_torus
  obtain ⟨bA, c, ⟨hm, hn, hfr, hpos, hc⟩, hglue⟩ := hσ.2.1
  exact ⟨P, π, d, a, b, A, σ, bA, c, hab, hσ, hm, hn, hpos, hfr, hc, hglue⟩

/-- On the Poincaré sphere the constant path at a generator is a trajectory from it to itself, but
not of index one: there are none. -/
theorem exists_indexOneTrajectories_eq_empty_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (π : (loopFreeFamily e).Element) (d : OrientationData (loopFreeFamily e) π)
      (a : IrreducibleCriticalClass (loopFreeFamily e) π),
      IsFlowLine (loopFreeFamily e) π (d.rep a) (d.rep a) (fun _ => d.rep a) ∧
        indexOneTrajectories d a a = ∅ := by
  obtain ⟨e, he⟩ := exists_graded_complex_poincare
  obtain ⟨d, -, -, a, ha, h, -⟩ := he (loopFreeFamily e).zero
  refine ⟨e, _, d, a, ha, Set.eq_empty_of_forall_notMem fun p hp => ?_⟩
  exact Set.eq_empty_iff_forall_notMem.1 h _ (mem_trajectoryOrbits_iff.2 ⟨p, hp, rfl⟩)

/-- On a perturbed flat torus a trajectory of index one between two different generators ends at a
gauge transform of the second representative and not at the representative. -/
theorem exists_mem_indexOneTrajectories_torus :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π)
      (A : ℝ → Form (Manifold.FlatTorus 3)) (g : Manifold.FlatTorus 3 → ℍ[ℝ]),
      a ≠ b ∧ (A, g) ∈ indexOneTrajectories d a b ∧
        IsFlowLine P.toPerturbationFamily π (d.rep a) (gaugeTransform torusModel g (d.rep b)) A ∧
        ¬ IsFlowLine P.toPerturbationFamily π (d.rep a) (d.rep b) A := by
  obtain ⟨P, π, -, d, a, b, A, hab, -, -, -, -, -, -, -, hA, hno⟩ :=
    exists_trajectory_moved_end_torus
  obtain ⟨⟨B, g⟩, hB, hBA⟩ := mem_trajectoryOrbits_iff.1 hA
  exact ⟨P, π, d, a, b, B, g, hab, hB, hB.2.1, hno B (hBA ▸ ⟨0, by simp⟩)⟩

/-- **Index one on a perturbed flat torus**: a trajectory that moves at all times, whose linearised
operator is onto the decaying sections with the line of the velocity as its kernel, has index
one. -/
theorem exists_hasIndexOne_torus :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (α β : Form (Manifold.FlatTorus 3)) (A : ℝ → Form (Manifold.FlatTorus 3)),
      IsFlowLine P.toPerturbationFamily π α β A ∧ HasIndexOne P.toPerturbationFamily π A ∧
        (∀ t, velocity A t ≠ 0) ∧ velocity A ∈ sections torusModel ∧
        linearizedOperator P.toPerturbationFamily π A (velocity A) = 0 ∧
        (∀ u ∈ sections torusModel, linearizedOperator P.toPerturbationFamily π A u = 0 →
          ∃ c : ℝ, u = c • velocity A) ∧
        ∀ w ∈ sections torusModel, ∃ u ∈ sections torusModel,
          linearizedOperator P.toPerturbationFamily π A u = w := by
  obtain ⟨P, π, h⟩ := GaugeAnalysis.TorusTrajectory.exists_isAxisPerturbation
  refine ⟨P, π, _, _, _, GaugeAnalysis.TorusTrajectory.isFlowLine_diagPath h,
    GaugeAnalysis.TorusTrajectory.hasIndexOne_diagPath h, fun t ht => ?_,
    GaugeAnalysis.TorusTrajectory.velocity_diagPath_mem,
    GaugeAnalysis.TorusTrajectory.linearizedOperator_velocity_diagPath h,
    fun u => GaugeAnalysis.TorusTrajectory.exists_eq_smul_velocity h,
    GaugeAnalysis.TorusTrajectory.exists_linearizedOperator_diagPath_eq h⟩
  have h0 := congrFun (congrFun (congrArg Prod.snd ht) 0) (0 : Manifold.FlatTorus 3)
  rw [GaugeAnalysis.TorusTrajectory.velocity_diagPath] at h0
  simp only [GaugeAnalysis.TorusTrajectory.diagForm, Pi.zero_apply, smul_eq_zero,
    SingularInstanton.imUnit_ne_zero, or_false, Prod.snd_zero] at h0
  obtain ⟨h1, h2⟩ := GaugeAnalysis.TorusTrajectory.diagProfile_mem t
  exact (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)).ne' h0

/-! ### The singular critical set of the empty link -/

/-- **Without a link the critical classes are the critical set of singular connections**: in a gauge
setting of singular bundle data whose connections live on a closed manifold, so with the empty link
and a section of the bundle, the classes of flat connections of Sobolev class are the critical
classes of the unperturbed functional, the class of `A` being the one that contains `A`. -/
theorem exists_equiv_singularCriticalSet {X : ThreeManifoldWithLink}
    {S : SingularBundleData X.Y X.link} (G : SingularGaugeSetting X S) [CompactSpace G.M]
    {o : Manifold.Orientation (𝓡 3) G.M} {e : OrientedFrame o} (he : e.toFun = G.frame)
    (P : PerturbationFamily e) {k : ℕ} (hk : 4 ≤ k) :
    ∃ φ : CriticalClass P P.zero ≃ InstantonFloer.criticalSet G k,
      ∀ A : {A : Form G.M // A ∈ criticalSet P P.zero}, A.1 ∈ (φ (.mk A)).1 := by
  have : T2Space G.M := G.incl_spec.1.1.isEmbedding.t2Space
  obtain ⟨f, hf, ho⟩ := e
  obtain rfl : f = G.frame := he
  exact FurtherTheory.EmptyLink.exists_equiv_criticalClasses P hk
    fun a => ⟨G.contMDiff_base a, G.re_base a⟩

/-- **The same with a perturbation**: if a holonomy perturbation `ρ` of singular connections has the
gradient of `π` at smooth connections, then the critical classes are the perturbed critical set
`C_ρ`. -/
theorem exists_equiv_perturbedCriticalSet {X : ThreeManifoldWithLink}
    {S : SingularBundleData X.Y X.link} (G : SingularGaugeSetting X S) [CompactSpace G.M]
    {o : Manifold.Orientation (𝓡 3) G.M} {e : OrientedFrame o} (he : e.toFun = G.frame)
    (P : PerturbationFamily e) (π : P.Element) {k : ℕ} (hk : 4 ≤ k)
    (d : InstantonFloer.HolonomyPerturbationData G.isFrame G.base k) (ρ : d.PerturbationSpace)
    (h : ∀ A : Form G.M, IsConnection A → ∀ a,
      d.formalGradient ρ A a =ᵐ[Manifold.frameVolume G.frame] P.gradient π A a) :
    ∃ φ : CriticalClass P π ≃ InstantonFloer.perturbedCriticalSet d ρ,
      ∀ A : {A : Form G.M // A ∈ criticalSet P π}, A.1 ∈ (φ (.mk A)).1 := by
  have : T2Space G.M := G.incl_spec.1.1.isEmbedding.t2Space
  obtain ⟨f, hf, ho⟩ := e
  obtain rfl : f = G.frame := he
  exact FurtherTheory.EmptyLink.exists_equiv_perturbedCriticalSet hk
    (fun a => ⟨G.contMDiff_base a, G.re_base a⟩) h

/-- The flat torus with the empty link and the trivial bundle is such a setting. -/
theorem exists_equiv_singularCriticalSet_torus {k : ℕ} (hk : 4 ≤ k) :
    ∃ φ : CriticalClass constantFamily constantFamily.zero ≃
        InstantonFloer.criticalSet torusSetting k,
      ∀ A : {A : Form (Manifold.FlatTorus 3) // A ∈ criticalSet constantFamily constantFamily.zero},
        A.1 ∈ (φ (.mk A)).1 :=
  have : CompactSpace torusSetting.M := inferInstanceAs (CompactSpace (Manifold.FlatTorus 3))
  exists_equiv_singularCriticalSet torusSetting rfl constantFamily hk

/-! ### The torus and the empty manifold -/

/-- On the torus there is no generator. -/
theorem isEmpty_criticalClass_torus (π : constantFamily.Element) :
    IsEmpty (IrreducibleCriticalClass constantFamily π) :=
  ⟨fun a => let ⟨A, _⟩ := a.exists_mk_eq
    not_isIrreducible_of_flat_torus A.2.1.1
      (by simpa [vectorField, gradient_constantFamily] using A.2.1.2) A.2.2⟩

/-- So no trajectory on the torus is a point of a moduli space between two generators. -/
theorem trajectoryOrbits_torus {π : constantFamily.Element} (d : OrientationData constantFamily π)
    (a b : IrreducibleCriticalClass constantFamily π) : trajectoryOrbits d a b = ∅ :=
  (isEmpty_criticalClass_torus π).elim a

/-- The trivial connection of the torus gives a critical class, though no generator. -/
theorem nonempty_criticalClass_torus (π : constantFamily.Element) :
    Nonempty (CriticalClass constantFamily π) :=
  ⟨.mk ⟨0, fun _ => ⟨contMDiff_const, fun _ => rfl⟩, by
    funext a x
    have hd : ∀ c, torusModel.deriv c (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) x = 0 :=
      fun c => torusModel_deriv_const c 0 x
    simp [vectorField, gradient_constantFamily, starCurvature, hd, Ring.lie_def]⟩⟩

/-- On the torus two different flat connections, `i dx₀` and `-i dx₀`, are one critical class: the
constant gauge transformation `j` carries one to the other. -/
theorem exists_ne_mk_eq_torus (π : constantFamily.Element) :
    ∃ A B : {A : Form (Manifold.FlatTorus 3) // A ∈ criticalSet constantFamily π}, A ≠ B ∧
      CriticalClass.mk A = CriticalClass.mk B := by
  let c : ℝ → Form (Manifold.FlatTorus 3) := fun r a _ =>
    if a = 0 then r • SingularInstanton.imUnit 0 else 0
  have hc : ∀ r, c r ∈ criticalSet constantFamily π := fun r => by
    refine ⟨fun a => ⟨contMDiff_const, fun _ => ?_⟩, ?_⟩
    · fin_cases a <;> simp [c, SingularInstanton.re_imUnit]
    · funext a x
      have hd : ∀ k (q : ℍ[ℝ]), torusModel.deriv k (fun _ => q) x = 0 :=
        fun k q => torusModel_deriv_const k q x
      fin_cases a <;>
        simp [c, vectorField, gradient_constantFamily, starCurvature, hd,
          torusModel_structureFunction, Ring.lie_def]
  refine ⟨⟨c 1, hc 1⟩, ⟨c (-1), hc (-1)⟩, fun h => ?_, Quot.sound
    ⟨fun _ => SingularInstanton.imUnit 1,
      ⟨contMDiff_const, fun _ => SingularInstanton.norm_imUnit 1⟩, ?_⟩⟩
  · have h0 := congrArg QuaternionAlgebra.imI
      (congrFun (congrFun (congrArg Subtype.val h) 0) 0)
    change ((1 : ℝ) • SingularInstanton.imUnit 0).imI =
      ((-1 : ℝ) • SingularInstanton.imUnit 0).imI at h0
    rw [Quaternion.imI_smul, Quaternion.imI_smul] at h0
    simp [SingularInstanton.imUnit] at h0
    norm_num at h0
  · funext a x
    have hd : ∀ k, torusModel.deriv k (fun _ => SingularInstanton.imUnit 1) x = 0 :=
      fun k => torusModel_deriv_const k _ x
    have hinv : (SingularInstanton.imUnit 1)⁻¹ = -SingularInstanton.imUnit 1 :=
      inv_eq_of_mul_eq_one_right (by
        ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
          Quaternion.imK_neg] <;> simp [SingularInstanton.imUnit])
    have hu : SingularInstanton.imUnit 1 * SingularInstanton.imUnit 0 * SingularInstanton.imUnit 1 =
        SingularInstanton.imUnit 0 := by
      ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul] <;> simp [SingularInstanton.imUnit]
    fin_cases a <;> simp [c, gaugeTransform, hd, hinv, hu]

/-- Orientation data of the torus: there is nothing to choose. -/
def torusOrientationData (π : constantFamily.Element) : OrientationData constantFamily π where
  representative a := (isEmpty_criticalClass_torus π).elim a
  orientation a := (isEmpty_criticalClass_torus π).elim a

/-- The homology of the torus vanishes, and so it does in every degree. -/
theorem subsingleton_homology_torus (π : constantFamily.Element) :
    Subsingleton (homology (torusOrientationData π)) ∧
      ∀ j, Subsingleton (gradedHomology (torusOrientationData π) j) := by
  have := isEmpty_criticalClass_torus π
  exact subsingleton_homology_of_isEmpty _

/-- A path that decays for large times and grows exponentially as the time tends to `-∞` is no
section on which orientations are taken. -/
theorem exp_neg_notMem_orientationSections :
    ((fun t => ((fun _ => Real.exp (-t) • SingularInstanton.imUnit 0), 0)) :
      PairPath (Manifold.FlatTorus 3)) ∉ orientationSections torusModel := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨C, hC⟩ := h (1 / 2) (by norm_num) 0 []
  have h1 := (hC (-(2 * |C|)) (by simp) (0 : Manifold.FlatTorus 3)).1
  change ‖Real.exp (- -(2 * |C|)) • SingularInstanton.imUnit 0‖ ≤
    C * Real.exp (1 / 2 * |(-(2 * |C|))|) at h1
  rw [norm_smul, SingularInstanton.norm_imUnit, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
    neg_neg, abs_neg, abs_mul, abs_two, abs_abs, two_mul, Real.exp_add,
    show (1 : ℝ) / 2 * (|C| + |C|) = |C| by ring] at h1
  have h2 := le_of_mul_le_mul_right h1 (Real.exp_pos _)
  linarith [Real.add_one_le_exp |C|, le_abs_self C]

/-- A path that is constant for very negative times and zero for positive ones is a section on
which orientations are taken, although it does not decay at `-∞`. -/
theorem switchOff_mem_orientationSections :
    let u : PairPath (Manifold.FlatTorus 3) := fun t =>
      ((fun _ => Real.smoothTransition (-t - 1) • SingularInstanton.imUnit 0), 0)
    u ∈ orientationSections torusModel ∧ u ∉ sections torusModel := by
  intro u
  set f : ℝ → ℝ := fun t => Real.smoothTransition (-t - 1) with hfdef
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)
  have hloc : ∀ (c : ℝ) (S : Set ℝ), IsOpen S → (∀ s ∈ S, f s = c) → ∀ (n : ℕ), ∀ t ∈ S,
      |deriv^[n] f t| ≤ |c| := by
    intro c S hS hc n
    suffices ∃ c', |c'| ≤ |c| ∧ ∀ t ∈ S, deriv^[n] f t = c' by
      obtain ⟨c', hle, h⟩ := this
      exact fun t ht => (h t ht).symm ▸ hle
    induction n with
    | zero => exact ⟨c, le_rfl, hc⟩
    | succ n ih =>
      obtain ⟨c', -, h⟩ := ih
      refine ⟨0, by simp, fun t ht => ?_⟩
      rw [Function.iterate_succ_apply', Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (hS.mem_nhds ht) h : deriv^[n] f =ᶠ[nhds t] fun _ => c'),
        _root_.deriv_const]
  have hzero : ∀ n, ∀ t ∈ Set.Ioi (-1 : ℝ), |deriv^[n] f t| ≤ |(0 : ℝ)| :=
    hloc 0 _ isOpen_Ioi fun s hs => Real.smoothTransition.zero_of_nonpos (by
      rw [Set.mem_Ioi] at hs; linarith)
  have hone : ∀ n, ∀ t ∈ Set.Iio (-2 : ℝ), |deriv^[n] f t| ≤ |(1 : ℝ)| :=
    hloc 1 _ isOpen_Iio fun s hs => Real.smoothTransition.one_of_one_le (by
      rw [Set.mem_Iio] at hs; linarith)
  refine ⟨⟨contMDiff_functionPath hf, fun _ => contMDiff_const,
    fun t x => ⟨by simp [u, SingularInstanton.re_imUnit], fun _ => by simp [u]⟩,
    ⟨1, one_pos, fun j w => ⟨0, fun t ht x => ?_⟩⟩, fun η hη j w => ?_⟩, ?_⟩
  · exact norm_iteratedDeriv_functionPath_le hf j w t x
      ((hzero j t (by rw [Set.mem_Ioi]; linarith [Set.mem_Ici.1 ht])).trans (by simp))
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
      (hf.iterate_deriv j).continuous.continuousOn
    refine ⟨max C 1, fun t ht x => norm_iteratedDeriv_functionPath_le hf j w t x ?_⟩
    refine le_trans ?_ (le_mul_of_one_le_right (le_max_of_le_right zero_le_one)
      (Real.one_le_exp (mul_nonneg hη.le (abs_nonneg t))))
    rcases lt_or_ge t (-2) with h | h
    · exact (hone j t h).trans (by simp)
    · exact (hC t ⟨h, ht⟩).trans (le_max_left _ _)
  · rintro ⟨-, -, -, δ, hδ, h⟩
    obtain ⟨C, hC⟩ := h 0 []
    set s := |C| / δ + 2 with hs
    have hs2 : 2 ≤ s := by rw [hs]; linarith [div_nonneg (abs_nonneg C) hδ.le]
    have h1 := (hC (-s) trivial (0 : Manifold.FlatTorus 3)).1
    change ‖Real.smoothTransition (- -s - 1) • SingularInstanton.imUnit 0‖ ≤
      C * Real.exp (-δ * |(-s)|) at h1
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul,
      SingularInstanton.norm_imUnit, abs_neg, abs_of_nonneg (by linarith), neg_mul, Real.exp_neg,
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at h1
    have h2 : δ * s = |C| + δ * 2 := by rw [hs]; field_simp
    linarith [Real.add_one_le_exp (δ * s), le_abs_self C]

/-! ### The three-sphere -/

/-- On the three-sphere the trivial connection is non-degenerate and the only reducible critical
point up to gauge, as in the theory of integral homology spheres. -/
theorem hasOnlyTrivialReducible_sphere : HasOnlyTrivialReducible sphereFamily sphereFamily.zero :=
  hasOnlyTrivialReducible_zero sphereFamily Manifold3.isIntegralHomologySphere_sphere

/-- The three-sphere has no generator: the trivial connection does not count. -/
theorem isEmpty_criticalClass_sphere :
    IsEmpty (IrreducibleCriticalClass sphereFamily sphereFamily.zero) :=
  haveI : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  isEmpty_criticalClass_zero_of_simplyConnected

/-- The class of the trivial connection is a critical point which is no generator. -/
theorem zero_mem_criticalSet_sphere_not_isIrreducible :
    (0 : Form (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈
        criticalSet sphereFamily sphereFamily.zero ∧
      ¬ IsIrreducible sphereModel (0 : Form (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine ⟨zero_mem_criticalSet_zero _, fun h => ?_⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact not_isIrreducible_gaugeTransform_zero one_mem_gaugeGroup
    (by rwa [show gaugeTransform sphereModel (fun _ => (1 : ℍ[ℝ])) 0 = 0 from
      (gaugeTransform_center sphereModel 0).1])

/-- The sphere has exactly one critical class, that of the trivial connection, though it has no
generator. -/
theorem existsUnique_criticalClass_sphere :
    ∃! _ : CriticalClass sphereFamily sphereFamily.zero, True := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine ⟨.mk ⟨0, zero_mem_criticalSet_sphere_not_isIrreducible.1⟩, trivial, fun c _ => ?_⟩
  refine Quot.inductionOn c fun A => (Quot.sound ?_).symm
  have hA : IsConnection A.1 ∧ starCurvature sphereModel A.1 = 0 :=
    (Set.ext_iff.1 (criticalSet_zero_eq_flat sphereFamily) A.1).1 A.2
  exact exists_eq_gaugeTransform_zero_of_simplyConnected hA.1 hA.2

/-- Orientation data of the three-sphere: there is nothing to choose. -/
def sphereOrientationData : OrientationData sphereFamily sphereFamily.zero where
  representative a := isEmpty_criticalClass_sphere.elim a
  orientation a := isEmpty_criticalClass_sphere.elim a

/-- **The instanton homology of the three-sphere vanishes**, in every degree. -/
theorem subsingleton_homology_sphere :
    Subsingleton (homology sphereOrientationData) ∧
      ∀ j, Subsingleton (gradedHomology sphereOrientationData j) :=
  haveI := isEmpty_criticalClass_sphere
  subsingleton_homology_of_isEmpty _

/-- The empty manifold has one generator. -/
theorem existsUnique_emptyClass (π : emptyFamily.Element) :
    ∃! _ : IrreducibleCriticalClass emptyFamily π, True :=
  ⟨emptyClass π, trivial, fun b _ => eq_emptyClass π b⟩

/-- No path on the empty manifold has index one: there the linearised operator has index zero. -/
theorem not_hasIndexOne_empty (π : emptyFamily.Element) (A : ℝ → Form EmptyThreeManifold) :
    ¬ HasIndexOne emptyFamily π A :=
  not_hasIndexOne_of_injective fun _ _ _ => pairPath_eq _ _

/-- So the moduli space of unparametrised trajectories of index one is empty there. -/
theorem trajectoryOrbits_empty (π : emptyFamily.Element)
    (a b : IrreducibleCriticalClass emptyFamily π) :
    trajectoryOrbits (emptyOrientationData π) a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨A, _, _, _, hi, _⟩ => not_hasIndexOne_empty π A hi

/-- Every point of the moduli space is the orbit of a trajectory and contains it. -/
theorem exists_mem_of_mem_trajectoryOrbits {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
    {P : PerturbationFamily e} {π : P.Element} (d : OrientationData P π)
    {a b : IrreducibleCriticalClass P π} {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b) :
    ∃ g : M → ℍ[ℝ], ∃ A ∈ O, HasIndexOne P π A ∧
      IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep b)) A := by
  obtain ⟨⟨A, g⟩, ⟨-, hA, hi⟩, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
  exact ⟨g, A, ⟨0, funext fun t => by simp⟩, hi, hA⟩

/-- No trajectory of the empty manifold has index one, so the differential is zero. -/
theorem differential_empty (π : emptyFamily.Element) :
    differential (emptyOrientationData π) = 0 := by
  have : Unique (IrreducibleCriticalClass emptyFamily π) :=
    ⟨⟨emptyClass π⟩, fun b => (existsUnique_emptyClass π).unique trivial trivial⟩
  refine Finsupp.lhom_ext fun a n => ?_
  have h : ∀ b, count (emptyOrientationData π) a b = 0 := fun b => by
    have : trajectoryOrbits (emptyOrientationData π) a b = ∅ := trajectoryOrbits_empty π a b
    simp [count, signedSum, this]
  simp [differential, matrixMap, h]

/-- The homology of the empty manifold is infinite cyclic. -/
theorem homology_empty (π : emptyFamily.Element) :
    Nonempty (homology (emptyOrientationData π) ≃+ ℤ) := by
  let : Unique (IrreducibleCriticalClass emptyFamily π) :=
    ⟨⟨emptyClass π⟩, fun b => (existsUnique_emptyClass π).unique trivial trivial⟩
  obtain ⟨e⟩ := nonempty_homology_equiv_of_differential_eq_zero _ (differential_empty π)
  exact ⟨e.trans ((Finsupp.uniqueLinearEquiv ℤ ℤ (emptyClass π)).toAddEquiv)⟩

/-- The generator has degree zero: the chains of degree zero are all chains, and the others are
zero. -/
theorem mem_degreePart_empty (π : emptyFamily.Element) (j : ZMod 8)
    (x : IrreducibleCriticalClass emptyFamily π →₀ ℤ) :
    x ∈ degreePart (emptyOrientationData π) j ↔ j = 0 ∨ x = 0 := by
  have hsub : Subsingleton (Pair EmptyThreeManifold) :=
    ⟨fun u v => Prod.ext (funext fun x => isEmptyElim x) (form_eq _ _)⟩
  have hflow : ∀ (D : ℝ → (Pair EmptyThreeManifold →ₗ.[ℝ] Pair EmptyThreeManifold)) (n : ℤ),
      SpectralFlow.IsSpectralFlow D 0 1 n → n = 0 := by
    rintro D n ⟨k, t, a, -, -, -, rfl⟩
    have h0 : ∀ (T : Pair EmptyThreeManifold →ₗ.[ℝ] Pair EmptyThreeManifold) (s : Set ℝ),
        SpectralFlow.eigenCount T s = 0 := fun T s => Module.finrank_zero_of_subsingleton
    simp [h0]
  have hgrade : ∀ i : ZMod 8, IsGrade emptyFamily π 0 i ↔ i = 0 := by
    refine fun i => ⟨?_, ?_⟩
    · rintro ⟨δ, B, n, -, -, hn, hi⟩
      rw [← hi, hflow _ n hn]
      simp
    rintro rfl
    refine ⟨1, fun _ => 0, 0, ⟨one_pos, fun A μ _ _ ⟨u, _, hne, _⟩ => absurd (hsub.elim u 0) hne⟩,
      ⟨rfl, rfl, fun _ _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
        fun _ p => isEmptyElim p.2⟩,
      ⟨1, fun i => (i : ℝ), fun _ => 1, by simp, by simp, fun i hi => ?_, by simp⟩, by simp⟩
    obtain rfl : i = 0 := by omega
    refine ⟨by simp, one_pos, fun t _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, ?_,
      fun _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => rfl⟩⟩
    exact Module.Finite.of_finite
  have hdeg : ∀ (a : IrreducibleCriticalClass emptyFamily π) (i : ZMod 8),
      HasDegree a i ↔ i = 0 := by
    intro a i
    obtain ⟨B, rfl⟩ := a.exists_mk_eq
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨C, -, hC⟩ := h.1
      exact (hgrade i).1 (form_eq C.1 0 ▸ hC)
    · rintro rfl
      exact ⟨⟨B, rfl, (form_eq B.1 0).symm ▸ (hgrade 0).2 rfl⟩,
        fun C _ k hk => (hgrade k).1 (form_eq C.1 0 ▸ hk)⟩
  rw [degreePart, Finsupp.mem_supported]
  rcases eq_or_ne j 0 with rfl | hj
  · simp [hdeg]
  · have : {a : IrreducibleCriticalClass emptyFamily π | HasDegree a j} = ∅ := by
      simp [hdeg, hj]
    rw [this]
    simp [hj]

/-- The generator has degree zero, so the homology is in degree zero. -/
theorem gradedHomology_empty (π : emptyFamily.Element) :
    Nontrivial (gradedHomology (emptyOrientationData π) 0) ∧
      Subsingleton (gradedHomology (emptyOrientationData π) 1) := by
  have hker : ∀ x, differential (emptyOrientationData π) x = 0 := fun x => by
    rw [differential_empty]; rfl
  have hdeg := mem_degreePart_empty π
  have hmap : ∀ j, ((degreePart (emptyOrientationData π) (j + 1)).map
      (differential (emptyOrientationData π))) = ⊥ := fun j => by
    rw [eq_bot_iff]
    rintro _ ⟨x, -, rfl⟩
    simp [hker x]
  refine ⟨?_, ⟨fun a b => ?_⟩⟩
  · refine ⟨QuotientAddGroup.mk ⟨Finsupp.single (emptyClass π) 1,
      ⟨(hdeg 0 _).2 (Or.inl rfl), hker _⟩⟩, 0, fun h => ?_⟩
    have h' := (QuotientAddGroup.eq_zero_iff _).1 h
    rw [AddSubgroup.mem_addSubgroupOf, hmap] at h'
    simp at h'
  · refine QuotientAddGroup.induction_on a fun x => QuotientAddGroup.induction_on b fun y => ?_
    have hz : ∀ z : ((degreePart (emptyOrientationData π) 1 ⊓
        (differential (emptyOrientationData π)).ker : Submodule ℤ _).toAddSubgroup),
        (z : IrreducibleCriticalClass emptyFamily π →₀ ℤ) = 0 := fun z =>
      ((hdeg 1 z).1 z.2.1).resolve_left (by decide)
    exact congrArg _ (Subtype.ext ((hz x).trans (hz y).symm))

end

noncomputable section

section Grades

open Set FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- The degree of a class is read on its connections: a generator on the class of `B` lies in the
part of degree `j` exactly when `B` has the grading `j` and no connection of the class another. -/
theorem single_mem_degreePart_iff (d : OrientationData P π) (B : IrreducibleCriticalPoint P π)
    (j : ZMod 8) (hex : ∃ i, IsGrade P π B.1 i)
    (huniq : ∀ C : IrreducibleCriticalPoint P π, IrreducibleCriticalClass.mk C =
      IrreducibleCriticalClass.mk B → ∀ i k, IsGrade P π C.1 i → IsGrade P π B.1 k → i = k) :
    Finsupp.single (IrreducibleCriticalClass.mk B) (1 : ℤ) ∈ degreePart d j ↔
      IsGrade P π B.1 j := by
  rw [degreePart, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero]
  simp only [Finset.coe_singleton, singleton_subset_iff, mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h => ⟨⟨B, rfl, h⟩, fun C hC i hi => huniq C hC i j hi h⟩⟩
  obtain ⟨i, hi⟩ := hex
  exact h.2 B rfl i hi ▸ hi

/-- Where every class has a degree the chains are the sum of the eight parts. -/
theorem iSup_degreePart (d : OrientationData P π)
    (h : ∀ a : IrreducibleCriticalClass P π, ∃ j, HasDegree a j) :
    ⨆ j, degreePart d j = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
  | single a n =>
    obtain ⟨j, hj⟩ := h a
    exact Submodule.mem_iSup_of_mem j (Finsupp.single_mem_supported ℤ n hj)

/-- **The homology carries the grading `I_*`**: where every class has a degree and the differential
lowers it by one, it is the product of its parts in the eight degrees. -/
theorem nonempty_homology_equiv_pi_gradedHomology (d : OrientationData P π)
    (h : ∀ a : IrreducibleCriticalClass P π, ∃ j, HasDegree a j)
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) :
    Nonempty (homology d ≃+ ((j : ZMod 8) → gradedHomology d j)) :=
  FarTopology.InstantonClosed.nonempty_homology_equiv_pi d h hd

/-- Where the differential vanishes the group of degree `j` is free on the classes of degree
`j`. -/
theorem nonempty_gradedHomology_equiv_of_differential_eq_zero (d : OrientationData P π)
    (hd : differential d = 0) (j : ZMod 8) :
    Nonempty (gradedHomology d j ≃+ ({a : IrreducibleCriticalClass P π | HasDegree a j} →₀ ℤ)) := by
  obtain ⟨E⟩ := Poincare.nonempty_degreeHomology_equiv_of_eq_zero (deg := degreePart d) (j := j) hd
  exact ⟨E.trans (Finsupp.supportedEquivFinsupp _).toAddEquiv⟩

/-- Passing to Floer's grading, the spectral flow less three, exchanges even and odd degrees. -/
theorem sum_neg_one_pow_shift_three (f : ZMod 8 → ℤ) :
    ∑ j : ZMod 8, (-1) ^ j.val * f (j + 3) = -∑ j : ZMod 8, (-1) ^ j.val * f j := by
  rw [← Equiv.sum_comp (Equiv.subRight (3 : ZMod 8)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have key : ∀ u : ZMod 8, ((-1 : ℤ) ^ (u - 3).val) = -((-1) ^ u.val) := by decide
  simp [Equiv.subRight, key]

/-- **Taubes' sign in Floer's grading**: two generators of spectral flow `0` and `4`, as on the
Poincaré sphere, give Euler characteristic `-2`, twice the Casson invariant `-1`, when degrees are
the spectral flows less three. -/
theorem eulerChar_two_generators {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b) (ha : HasDegree a 0) (hb : HasDegree b 4)
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) :
    ∑ j : ZMod 8, (-1) ^ j.val * (Module.finrank ℤ (gradedHomology d (j + 3)) : ℤ) = -2 := by
  have hv : ∀ j : ZMod 8, (Module.finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
      if j = 1 ∨ j = 5 then 1 else 0 := by
    intro j
    obtain ⟨h1, h0⟩ := Poincare.gradedHomology_floer_degrees hab hall ha hb hd j
    split_ifs with hj
    · obtain ⟨E⟩ := h1 hj
      rw [E.toIntLinearEquiv.finrank_eq, Module.finrank_self]
      rfl
    · have := h0 hj
      rw [Module.finrank_zero_of_subsingleton]
      rfl
  simp only [hv]
  decide

end Grades

/-- **A generator and its degree on the Poincaré sphere.**  In the frame to which the quaternion
frame of the three-sphere descends, the connection `(i, j, k)` is a generator of spectral flow `4`,
and its class lies in the chains of degree `4`, Floer's `1`, and in no other. -/
theorem exists_single_mem_degreePart_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element, ∃ (B : IrreducibleCriticalPoint (loopFreeFamily e) π)
        (d : OrientationData (loopFreeFamily e) π),
        B.1 = (fun a _ => SingularInstanton.imUnit a) ∧ IsGrade (loopFreeFamily e) π B.1 4 ∧
          ∀ j, Finsupp.single (.mk B) 1 ∈ degreePart d j ↔ j = 4 := by
  obtain ⟨e, he⟩ := GaugeAnalysis.exists_orientedFrame_sphereQuotient Quaternion.binaryIcosahedral
  refine ⟨e, fun π => ?_⟩
  have hcrit := GaugeAnalysis.criticalSet_loopFreeFamily π ▸
    GaugeAnalysis.unitForm_mem_criticalSet_zero he (loopFreeFamily e)
  have hirr := (GaugeAnalysis.isIrreducible_unitForm_iff he).2
    GaugeAnalysis.exists_not_commute_binaryIcosahedral
  have hgrade := FurtherNotions.PoincareGrade.isGrade_unitForm_iff he π
  obtain ⟨x₀⟩ : Nonempty (Manifold3.SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  have := Manifold3.SphereQuotient.finite_fundamentalGroup Quaternion.binaryIcosahedral x₀
  have hnd : ∀ A ∈ criticalSet (loopFreeFamily e) π, IsIrreducible e A →
      IsNondegenerate (loopFreeFamily e) π A := fun A hA _ =>
    GaugeAnalysis.isNondegenerate_loopFreeFamily_of_finite (x₀ := x₀) hA
  obtain ⟨d⟩ := FarTopology.InstantonClosed.Cylinder.nonempty_orientationData_of_nondegenerate hnd
  refine ⟨⟨_, hcrit, hirr⟩, d, rfl, (hgrade 4).2 rfl, fun j => ?_⟩
  rw [degreePart, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero]
  simp only [Finset.coe_singleton, Set.singleton_subset_iff, Set.mem_ofPred_eq]
  exact (FarTopology.InstantonClosed.hasDegree_mk_iff _ _ _).trans (hgrade j)

/-- Where all generators have the degree `0` or `4` and the differential lowers degrees by one, it
vanishes. -/
theorem differential_eq_zero_of_degrees {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
    {P : PerturbationFamily e} {π : P.Element} (d : OrientationData P π)
    (h : ∀ a : IrreducibleCriticalClass P π, HasDegree a 0 ∨ HasDegree a 4)
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) :
    differential d = 0 := by
  refine Finsupp.lhom_ext fun a n => ?_
  have key : ∀ j : ZMod 8, HasDegree a j → j - 1 ≠ 0 → j - 1 ≠ 4 →
      differential d (Finsupp.single a n) = 0 := fun j ha h0 h4 => by
    have hmem : differential d (Finsupp.single a n) ∈ degreePart d (j - 1) :=
      hd (j - 1) ⟨_, Finsupp.single_mem_supported ℤ n (by simpa using ha), rfl⟩
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun b hb => ?_)
    have hb' : HasDegree b (j - 1) := (Finsupp.mem_supported ℤ _).1 hmem hb
    exact (h b).elim (fun hb0 => h0 (hb'.unique hb0)) fun hb4 => h4 (hb'.unique hb4)
  rcases h a with ha | ha
  exacts [key 0 ha (by decide) (by decide), key 4 ha (by decide) (by decide)]

/-- **The Floer homology of the Poincaré sphere.**  In the frame to which the quaternion frame of
the three-sphere descends there are two generators, each of the degree `0` or `4`.  So the
differential vanishes and the homology is free of rank two, `0` in the other degrees and not in the
degree `4`, Floer's `1`. -/
theorem exists_homology_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element,
        Nat.card (IrreducibleCriticalClass (loopFreeFamily e) π) = 2 ∧
        Nonempty (OrientationData (loopFreeFamily e) π) ∧
        ∀ d : OrientationData (loopFreeFamily e) π, differential d = 0 ∧
          Nonempty (homology d ≃+ ℤ × ℤ) ∧ Nontrivial (gradedHomology d 4) ∧
          ∀ j, j ≠ 0 → j ≠ 4 → Subsingleton (gradedHomology d j) := by
  obtain ⟨e, hframe⟩ := GaugeAnalysis.exists_orientedFrame_sphereQuotient Quaternion.binaryIcosahedral
  refine ⟨e, fun π => ?_⟩
  have hcrit := GaugeAnalysis.criticalSet_loopFreeFamily π ▸
    GaugeAnalysis.unitForm_mem_criticalSet_zero hframe (loopFreeFamily e)
  have hirr := (GaugeAnalysis.isIrreducible_unitForm_iff hframe).2
    GaugeAnalysis.exists_not_commute_binaryIcosahedral
  have hgrade := FurtherNotions.PoincareGrade.isGrade_unitForm_iff hframe π
  obtain ⟨x₀⟩ : Nonempty (Manifold3.SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  have := Manifold3.SphereQuotient.finite_fundamentalGroup Quaternion.binaryIcosahedral x₀
  have hnd : ∀ A ∈ criticalSet (loopFreeFamily e) π, IsIrreducible e A →
      IsNondegenerate (loopFreeFamily e) π A := fun A hA _ =>
    GaugeAnalysis.isNondegenerate_loopFreeFamily_of_finite (x₀ := x₀) hA
  have hcard : Nat.card (IrreducibleCriticalClass (loopFreeFamily e) π) = 2 :=
    FurtherNotions.PoincareClasses.card_irreducibleCriticalClass fun A => by
      rw [GaugeAnalysis.criticalSet_loopFreeFamily, criticalSet_zero_eq_flat]
      rfl
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne two_ne_zero)
  have hdeg : ∀ a : IrreducibleCriticalClass (loopFreeFamily e) π,
      HasDegree a 0 ∨ HasDegree a 4 := fun a => by
    obtain ⟨j, hj⟩ := FarTopology.InstantonClosed.exists_hasDegree _ _ a
    obtain ⟨B, -, hB⟩ := hj.1
    rcases FurtherNotions.PoincareParity.eq_zero_or_eq_four_of_isGrade hframe B.2.1 hB with rfl | rfl
    exacts [.inl hj, .inr hj]
  refine ⟨hcard, FarTopology.InstantonClosed.Cylinder.nonempty_orientationData_of_nondegenerate hnd,
    fun d => ?_⟩
  have hd := differential_eq_zero_of_degrees d hdeg
    (GaugeAnalysis.InstantonClosed.map_differential_degreePart_le_of_finite hnd d)
  refine ⟨hd, ?_, ?_, fun j h0 h4 => ?_⟩
  · obtain ⟨E⟩ := nonempty_homology_equiv_of_differential_eq_zero d hd
    let F := (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).trans (LinearEquiv.finTwoArrow ℤ ℤ)
    exact ⟨E.trans ((Finsupp.domCongr (Finite.equivFinOfCardEq hcard)).trans F.toAddEquiv)⟩
  · obtain ⟨E⟩ := nonempty_gradedHomology_equiv_of_differential_eq_zero d hd 4
    have h4 := (FarTopology.InstantonClosed.hasDegree_mk_iff _ _ ⟨_, hcrit, hirr⟩).2
      ((hgrade 4).2 rfl)
    have : Nonempty {a : IrreducibleCriticalClass (loopFreeFamily e) π | HasDegree a 4} := ⟨_, h4⟩
    exact E.toEquiv.nontrivial
  · obtain ⟨E⟩ := nonempty_gradedHomology_equiv_of_differential_eq_zero d hd j
    have : IsEmpty {a : IrreducibleCriticalClass (loopFreeFamily e) π | HasDegree a j} :=
      ⟨fun a => (hdeg a.1).elim (fun h => h0 (a.2.unique h)) fun h => h4 (a.2.unique h)⟩
    exact E.toEquiv.subsingleton

/-! ### Change of representatives -/

section Representatives

open Set FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {g : M → ℍ[ℝ]}

omit [T2Space M] in
/-- Index one is a property of the gauge class of a path. -/
theorem HasIndexOne.gaugeTransform (hg : g ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (h : HasIndexOne P π A) :
    HasIndexOne P π fun t => Closed.gaugeTransform e g (A t) :=
  GaugeAnalysis.Closed.hasIndexOne_gaugeTransform hg hA h

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- Gauge transforming every time carries orbits of translations to orbits of translations. -/
theorem image_translationOrbit (A : ℝ → Form M) :
    (fun (L : ℝ → Form M) t => Closed.gaugeTransform e g (L t)) '' translationOrbit A =
      translationOrbit fun t => Closed.gaugeTransform e g (A t) :=
  Set.ext fun _ => ⟨fun ⟨_, ⟨c, hc⟩, hB⟩ => ⟨c, hB.symm.trans (hc ▸ rfl)⟩,
    fun ⟨c, hc⟩ => ⟨_, ⟨c, rfl⟩, hc.symm⟩⟩

omit [T2Space M] [CompactSpace M] in
/-- A trajectory of index one which ends at **any** transform of the representative of `b` gives a
point of the moduli space. -/
theorem translationOrbit_mem_trajectoryOrbits (d : OrientationData P π)
    {a b : IrreducibleCriticalClass P π} {A : ℝ → Form M} (hg : g ∈ gaugeGroup M)
    (h : IsFlowLine P π (d.rep a) (Closed.gaugeTransform e g (d.rep b)) A)
    (hi : HasIndexOne P π A) : translationOrbit A ∈ trajectoryOrbits d a b :=
  mem_trajectoryOrbits_iff.2 ⟨(A, g), ⟨hg, h, hi⟩, rfl⟩

/-- **The moduli space does not depend on the representatives**: for two orientation data a gauge
transformation carries the points of one bijectively to those of the other. -/
theorem exists_equiv_trajectoryOrbits (d d' : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) :
    Nonempty (trajectoryOrbits d a b ≃ trajectoryOrbits d' a b) := by
  have hconn : ∀ (d : OrientationData P π) c, IsConnection (d.rep c) := fun d c => by
    obtain ⟨B, hB, -⟩ := (d.representative c).2
    have hB' : B.1 = d.rep c := hB
    exact hB' ▸ B.2.1.1
  have hrel : ∀ (d d' : OrientationData P π) c, ∃ k ∈ gaugeGroup M,
      d'.rep c = Closed.gaugeTransform e k (d.rep c) := fun d d' c => by
    obtain ⟨B, hB, hb⟩ := (d.representative c).2
    obtain ⟨B', hB', hb'⟩ := (d'.representative c).2
    obtain ⟨k, hk, hkB⟩ := (criticalClass_mk_eq_iff B B').1 (hb.trans hb'.symm)
    refine ⟨k, hk, ?_⟩
    change (d'.representative c).1 = Closed.gaugeTransform e k (d.representative c).1
    rw [← hB, ← hB', hkB]
  obtain ⟨k, hk, hka⟩ := hrel d d' a
  let Φ : (M → ℍ[ℝ]) → Set (ℝ → Form M) → Set (ℝ → Form M) := fun k O =>
    (fun (L : ℝ → Form M) t => Closed.gaugeTransform e k (L t)) '' O
  have hmap : ∀ (d d' : OrientationData P π) (k : M → ℍ[ℝ]), k ∈ gaugeGroup M →
      d'.rep a = Closed.gaugeTransform e k (d.rep a) →
      ∀ O ∈ trajectoryOrbits d a b, Φ k O ∈ trajectoryOrbits d' a b := by
    intro d d' k hk hka O hO
    obtain ⟨⟨A, h⟩, ⟨hh, hA, hi⟩, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
    obtain ⟨l, hl, hlb⟩ := hrel d' d b
    have hline := isFlowLine_gaugeTransform hk (hconn d a)
      (isConnection_gaugeTransform e hh (hconn d b)) hA
    rw [← hka, hlb, ← gaugeTransform_mul e hl hh,
      ← gaugeTransform_mul e (mul_mem_gaugeGroup hl hh) hk] at hline
    show Φ k (translationOrbit A) ∈ _
    rw [show Φ k (translationOrbit A) = _ from image_translationOrbit (e := e) (g := k) A]
    exact translationOrbit_mem_trajectoryOrbits d'
      (mul_mem_gaugeGroup (mul_mem_gaugeGroup hl hh) hk) hline (hi.gaugeTransform hk hA.1)
  have hcancel : ∀ k, k ∈ gaugeGroup M → ∀ O, Φ (fun x => star (k x)) (Φ k O) = O := by
    intro k hk O
    simp only [Φ, image_image]
    refine (image_congr fun L _ => funext fun t => ?_).trans (image_id' O)
    rw [← gaugeTransform_mul e hk (star_mem_gaugeGroup hk),
      funext fun x => mul_star_of_mem_gaugeGroup hk x]
    exact (gaugeTransform_center e (L t)).1
  have hka' : d.rep a = Closed.gaugeTransform e (fun x => star (k x)) (d'.rep a) := by
    rw [hka, ← gaugeTransform_mul e hk (star_mem_gaugeGroup hk),
      funext fun x => mul_star_of_mem_gaugeGroup hk x]
    exact (gaugeTransform_center e _).1.symm
  exact ⟨{ toFun := fun O => ⟨Φ k O.1, hmap d d' k hk hka O.1 O.2⟩
           invFun := fun O => ⟨Φ (fun x => star (k x)) O.1,
             hmap d' d _ (star_mem_gaugeGroup hk) hka' O.1 O.2⟩
           left_inv := fun O => Subtype.ext (hcancel k hk O.1)
           right_inv := fun O => Subtype.ext (by
             simpa using hcancel _ (star_mem_gaugeGroup hk) O.1) }⟩

omit [T2Space M] [CompactSpace M] in
/-- Two trajectories of the sign `σ` count twice `σ`. -/
theorem count_eq_two_mul_of_pair (d : OrientationData P π) (a b : IrreducibleCriticalClass P π)
    (O O' : Set (ℝ → Form M)) (σ : ℤ) (hne : O ≠ O') (hO : trajectoryOrbits d a b = {O, O'})
    (h : IsOrbitSign d a b O σ) (h' : IsOrbitSign d a b O' σ) : count d a b = 2 * σ := by
  rw [count_eq_finsum d a b (fun _ => σ) (by simp [hO, h, h']), hO, finsum_mem_pair hne]
  ring

/-- **The parity of the count is intrinsic**: where all trajectories have signs it is that of the
number of points, the same for all representatives and orientations. -/
theorem count_mod_two_eq (d d' : OrientationData P π) (a b : IrreducibleCriticalClass P π)
    (hfin : (trajectoryOrbits d a b).Finite)
    (h : ∀ O ∈ trajectoryOrbits d a b, ∃ σ, IsOrbitSign d a b O σ)
    (h' : ∀ O ∈ trajectoryOrbits d' a b, ∃ σ, IsOrbitSign d' a b O σ) :
    ((count d a b : ℤ) : ZMod 2) = (count d' a b : ℤ) := by
  classical
  obtain ⟨E⟩ := exists_equiv_trajectoryOrbits d d' a b
  have key : ∀ d : OrientationData P π, (trajectoryOrbits d a b).Finite →
      (∀ O ∈ trajectoryOrbits d a b, ∃ σ, IsOrbitSign d a b O σ) →
      ((count d a b : ℤ) : ZMod 2) = (trajectoryOrbits d a b).ncard := by
    intro d hf hs
    choose σ hσ using hs
    rw [count_eq_finsum d a b (fun O => if hO : O ∈ trajectoryOrbits d a b then σ O hO else 0)
      (fun O hO => by simp [hO, hσ O hO]), finsum_mem_eq_finite_toFinset_sum _ hf,
      Set.ncard_eq_toFinset_card _ hf, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun O hO => ?_
    rw [dif_pos (hf.mem_toFinset.1 hO)]
    rcases Int.isUnit_iff.1 (hσ O (hf.mem_toFinset.1 hO)).isUnit with h1 | h1 <;> rw [h1] <;> decide
  have hfin' : (trajectoryOrbits d' a b).Finite := by
    have := hfin.to_subtype
    have := Finite.of_equiv _ E
    exact Set.toFinite _
  rw [key d hfin h, key d' hfin' h', ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr E]

/-- **The count does not depend on the representatives**: when each representative is moved by
a gauge transformation and its framing is conjugated along, the numbers `n(a, b)` and the
differential stay. -/
theorem count_eq_of_representatives_moved (d d' : OrientationData P π)
    (g : IrreducibleCriticalClass P π → M → ℍ[ℝ]) (hg : ∀ a, g a ∈ gaugeGroup M)
    (hrep : ∀ a, d'.rep a = Closed.gaugeTransform e (g a) (d.rep a))
    (hfr : ∀ a, d'.framing a = (d.framing a).transport (gaugeConj (g a)) (gaugeConj (g a)⁻¹)) :
    (∀ a b, count d' a b = count d a b) ∧ differential d' = differential d :=
  have h : GaugeAnalysis.Closed.IsRegauged d d' g := ⟨hg, hrep, hfr⟩
  ⟨fun _ _ => h.count_eq, h.differential_eq⟩

/-- **The end may be a translate**: a trajectory from a class to itself which ends at the
representative itself is constant, so every other one ends at a gauge transform different from
it. -/
theorem eq_const_of_endpoint_fixed (d : OrientationData P π) {a : IrreducibleCriticalClass P π}
    {A : ℝ → Form M} (h : (A, g) ∈ indexOneTrajectories d a a)
    (hfix : Closed.gaugeTransform e g (d.rep a) = d.rep a) : A = fun _ => d.rep a := by
  obtain ⟨-, hA, -⟩ := h
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hconn : IsConnection (d.rep a) := (show B.1 = d.rep a from hB) ▸ B.2.1.1
  simp only at hA
  rw [hfix] at hA
  exact GaugeAnalysis.Closed.eq_const_of_isFlowLine_self hA hconn

end Representatives

/-! ### Conventions of the operators -/

/-- The complex structure commutes with the Hessians of the flat torus, hence with their symbol. -/
theorem hessian_torus_pairI (A : Form (Manifold.FlatTorus 3)) (u : Pair (Manifold.FlatTorus 3)) :
    hessian constantFamily constantFamily.zero A (pairI u) =
      pairI (hessian constantFamily constantFamily.zero A u) :=
  GaugeAnalysis.hessian_constantFamily_pairI A u

/-- The switch starts at the operator of the point moved early and finishes at that of the point
moved late. -/
theorem pathOperator_switch_ends_torus (u : PairPath (Manifold.FlatTorus 3)) (T : ℝ) :
    pathOperator (fun _ => hessian constantFamily constantFamily.zero 0)
        (fun t => Real.smoothTransition (-switchTime (-T) 0 t)) (shift (-T) u) =
        shift (-T) (endOperator constantFamily constantFamily.zero 0 u) ∧
      pathOperator (fun _ => hessian constantFamily constantFamily.zero 0)
        (fun t => Real.smoothTransition (-switchTime (-T) 1 t)) (shift T u) =
        shift T (endOperator constantFamily constantFamily.zero 0 u) :=
  GaugeAnalysis.ClosedEndOperator.pathOperator_switch_ends constantFamily constantFamily.zero 0 u T

/-- A gauge transformation carries the operator of a critical point to that of the transformed
point by conjugation with it. -/
theorem endOperator_gaugeTransform_torus (g : Manifold.FlatTorus 3 → ℍ[ℝ])
    (hg : g ∈ gaugeGroup (Manifold.FlatTorus 3)) (A : Form (Manifold.FlatTorus 3))
    (hA : IsConnection A) (u : PairPath (Manifold.FlatTorus 3)) (hu : ∀ t, IsSmoothPair (u t))
    (hd : ∀ x, Differentiable ℝ (fun t => (u t).1 x) ∧
      ∀ a, Differentiable ℝ fun t => (u t).2 a x) :
    endOperator constantFamily constantFamily.zero (gaugeTransform torusModel g A)
        (gaugeConj g u) =
      gaugeConj g (endOperator constantFamily constantFamily.zero A u) :=
  GaugeAnalysis.ClosedEndOperator.endOperator_gaugeTransform constantFamily constantFamily.zero hg hA
    u hu hd

/-- An equation which vanishes is positive on no path. -/
theorem not_isPositiveOn_zero (v : PairPath (Manifold.FlatTorus 3)) :
    ¬ IsPositiveOn (⟨0, 1, Fin.elim0, fun _ _ => 0, 0⟩ :
      Border (PairPath (Manifold.FlatTorus 3)) (PairPath (Manifold.FlatTorus 3))) v :=
  fun h => lt_irrefl _ (h (0 : Fin 1))

/-- A matrix with one entry sends the generator of its row to that of its column, not back. -/
theorem matrixMap_one_entry :
    matrixMap (fun a b : Bool => if a && !b then (1 : ℤ) else 0) (Finsupp.single true 1) false
        = 1 ∧
      matrixMap (fun a b : Bool => if a && !b then (1 : ℤ) else 0) (Finsupp.single false 1)
        = 0 := by
  constructor <;> simp [matrixMap, finsum_eq_sum_of_fintype]

/-- A path that runs from a non-zero real constant to zero is no section on which orientations are
taken: their values are imaginary. -/
theorem switchOff_real_notMem_orientationSections :
    ((fun t => ((fun _ => Real.smoothTransition (-t - 1) • (1 : ℍ[ℝ])), 0)) :
      PairPath (Manifold.FlatTorus 3)) ∉ orientationSections torusModel := by
  rintro ⟨-, -, h, -, -⟩
  have h2 := (h (-3) (0 : Manifold.FlatTorus 3)).1
  simp at h2

section OrientedPoints

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

omit [T2Space M] in
/-- The orientation of a class moves with its representative: conjugation by a gauge transformation
carries the operator that is framed to the operator at the transformed connection. -/
theorem OrientationData.endOperator_gaugeTransform (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (u : PairPath M)
    (hu : ∀ t, IsSmoothPair (u t))
    (hd : ∀ x, Differentiable ℝ (fun t => (u t).1 x) ∧
      ∀ i, Differentiable ℝ fun t => (u t).2 i x) :
    endOperator P π (Closed.gaugeTransform e g (d.rep a)) (gaugeConj g u) =
      gaugeConj g (endOperator P π (d.rep a) u) := by
  obtain ⟨hA, -⟩ := d.rep_spec a
  exact GaugeAnalysis.ClosedEndOperator.endOperator_gaugeTransform P π hg hA.1.1 u hu hd

omit [T2Space M] [CompactSpace M] in
/-- A point of the moduli space is the set of translates of each of its parametrisations. -/
theorem eq_translationOrbit_of_mem_trajectoryOrbits {d : OrientationData P π}
    {a b : IrreducibleCriticalClass P π} {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b)
    {A : ℝ → Form M} (hA : A ∈ O) (c : ℝ) :
    O = translationOrbit A ∧ (fun t => A (t + c)) ∈ O := by
  obtain ⟨A', -, -, -, -, rfl⟩ := hO
  obtain ⟨c', rfl⟩ := hA
  exact ⟨(translationOrbit_translate _ c').symm, c + c', funext fun t => by simp [add_assoc]⟩

omit [T2Space M] [CompactSpace M] in
/-- The operators between which orientations are compared begin at the framed operator moved early
and end at it moved late, for the constant path at a representative. -/
theorem OrientationData.switch_ends (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) (u : PairPath M) (T : ℝ) :
    pathOperator (fun _ => hessian P π (d.rep a))
        (fun t => Real.smoothTransition (-switchTime (-T) 0 t)) (shift (-T) u) =
        shift (-T) (endOperator P π (d.rep a) u) ∧
      pathOperator (fun _ => hessian P π (d.rep a))
        (fun t => Real.smoothTransition (-switchTime (-T) 1 t)) (shift T u) =
        shift T (endOperator P π (d.rep a) u) :=
  GaugeAnalysis.ClosedEndOperator.pathOperator_switch_ends P π (d.rep a) u T

/-- **Index one lowers the degree by one**: the class where a trajectory of index one starts has
the degree of the class where it ends plus one. -/
theorem HasIndexOne.grade_eq_add_one [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M}
    (hone : HasIndexOne P π A) {δ : ℝ} (hδ : IsShift P π δ)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    (h : IsFlowLine P π α β A) {i j : ZMod 8} (hi : IsGrade P π α i) (hj : IsGrade P π β j) :
    i = j + 1 :=
  FarTopology.InstantonClosed.grade_eq_add_one_of_hasIndexOne P π hα hβ h hone hδ hi hj

/-- **The index depends on the ends alone**: a trajectory between irreducible critical points,
transverse or not, has index one exactly when the spectral flow between its ends is minus one, and
then so has every trajectory with these ends. -/
theorem hasIndexOne_iff_isSpectralFlow [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M} {δ : ℝ}
    (hδ : IsShift P π δ) (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β) (h : IsFlowLine P π α β A) :
    (HasIndexOne P π A ↔ SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian P π δ ((1 - t) • α + t • β)) 0 1 (-1)) ∧
    ∀ A', IsFlowLine P π α β A' → (HasIndexOne P π A ↔ HasIndexOne P π A') := by
  have key {B : ℝ → Form M} (hB : IsFlowLine P π α β B) :=
    FarTopology.InstantonClosed.hasIndexOne_iff_isSpectralFlow P π hα hβ hB hδ
      (FarTopology.InstantonClosed.isPath_segment hα.1.1 hβ.1.1)
  exact ⟨key h, fun A' h' => (key h).trans (key h').symm⟩

/-- **Every point of the moduli space has a sign of its own**: on a closed connected manifold a
regular trajectory of index one between non-degenerate generators has exactly one sign, whatever
the signs of the other trajectories between them. -/
theorem existsUnique_isOrbitSign [ConnectedSpace M] (d : OrientationData P π)
    {a b : IrreducibleCriticalClass P π} (ha : IsNondegenerate P π (d.rep a))
    (hb : IsNondegenerate P π (d.rep b)) {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b)
    (hreg : ∀ A ∈ O, IsRegular P π A) : ∃! σ, IsOrbitSign d a b O σ := by
  obtain ⟨p, hp, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
  have hfb := GaugeAnalysis.isEndFraming_framing d b
  obtain ⟨σ, hσ⟩ := GaugeAnalysis.exists_forall_isTrajectorySign (GaugeAnalysis.isEndFraming_framing d a)
    (GaugeAnalysis.isEndFraming_gaugeTransform hp.1 hfb) ha
    (FurtherNotions.InstantonFloer.isNondegenerate_gaugeTransform P π hp.1 hfb.1.1 hb) hp.2.1
    (hreg _ ⟨0, by simp⟩) hp.2.2
  exact ⟨σ, GaugeAnalysis.isOrbitSign_of_forall_translate hp hσ,
    fun _ hτ => hτ.unique (GaugeAnalysis.isOrbitSign_of_forall_translate hp hσ)⟩

/-- **The differential lowers the degree by one**: the trajectories that it counts run from a class
to the classes of the next lower degree. -/
theorem map_differential_degreePart_le [ConnectedSpace M] (d : OrientationData P π) {δ : ℝ}
    (hδ : IsShift P π δ) (j : ZMod 8) :
    (degreePart d (j + 1)).map (differential d) ≤ degreePart d j :=
  FarTopology.InstantonClosed.map_differential_degreePart_le_of_grades d
    (FarTopology.InstantonClosed.exists_hasDegree P π)
    (fun _ hα hα' _ hβ hβ' _ h hone _ _ hi hj =>
      FarTopology.InstantonClosed.grade_eq_add_one_of_hasIndexOne P π ⟨hα, hα'⟩ ⟨hβ, hβ'⟩ h hone hδ
        hi hj) j

end OrientedPoints

section OrientationSets

open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- The framings of the operator of a critical point. -/
abbrev EndFraming (P : PerturbationFamily e) (π : P.Element) (α : Form M) : Type _ :=
  {b : Border (PairPath M) (PairPath M) // b.IsFraming (endOperator P π α)
    (orientationSections e) (orientationSections e) (evalForms M)}

/-- The relative sign of two of them. -/
def endSign {α : Form M} (f g : EndFraming P π α) : ℤ :=
  SingularInstanton.relSign (endOperator P π α) (orientationSections e) (orientationSections e)
    (evalForms M) f.1 g.1

/-- The orientation set of a critical point: the framings of its operator, two of which are one
orientation if their relative sign is one. -/
abbrev OrientationSet (P : PerturbationFamily e) (π : P.Element) (α : Form M) : Type _ :=
  Quot fun f g : EndFraming P π α => endSign f g = 1

omit [T2Space M] in
/-- Relative signs are units, they multiply, and both signs occur. -/
theorem endSign_laws {α : Form M} (hα : IsConnection α) (f : EndFraming P π α) :
    (∀ g, IsUnit (endSign f g)) ∧ (∀ g h, endSign f g * endSign g h = endSign f h) ∧
      ∃ g, endSign f g = -1 := by
  have hD : IsLinearMap ℝ fun u : orientationSubmodule e => endOperator P π α u :=
    isLinearMap_pathOperator (fun _ => hα) _ orientationSubmodule_le_smoothPaths
  obtain ⟨f, hf⟩ := f
  simp only [endSign, Subtype.forall, Subtype.exists]
  rw [← coe_orientationSubmodule] at hf ⊢
  refine ⟨fun g hg => SingularInstanton.isUnit_relSign hD hf hg,
    fun g hg h hh => FloerAnalysis.Orientation.relSign_trans hD hf hg hh, ?_⟩
  have hz : (fun _ => (0 : ℝ)) ∈ evalForms M :=
    ⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩
  have hq : ∀ q ∈ evalForms M, (fun u => -q u) ∈ evalForms M := fun _ h => neg_mem_evalForms h
  have hs := FloerAnalysis.Orientation.isFraming_stabilise hz hf 1
  let i : Fin (FloerAnalysis.Orientation.stabilise f 1).n :=
    ⟨f.n, by rw [(FloerAnalysis.Orientation.stabilise_level f 1).2]; omega⟩
  refine ⟨_, hs.negRow hq i, ?_⟩
  rw [SingularInstanton.relSign_comm hD, SingularInstanton.relSign_negRow_left hq
    (orientationSubmodule e).zero_mem fun _ ha _ hb => (orientationSubmodule e).sub_mem ha hb,
    FloerAnalysis.Orientation.relSign_stabilise hD hz hf 1]

omit [T2Space M] in
/-- The orientations are the two signs relative to one of them. -/
theorem exists_orientationSet_equiv_units {α : Form M} (hα : IsConnection α)
    (f : EndFraming P π α) :
    ∃ s : OrientationSet P π α ≃ ℤˣ, ∀ g, (s (Quot.mk _ g) : ℤ) = endSign f g := by
  obtain ⟨hu, hmul, g₀, hg₀⟩ := endSign_laws hα f
  refine ⟨Equiv.ofBijective (Quot.lift (fun g => (hu g).unit) fun g h hgh => Units.ext ?_)
    ⟨?_, fun u => ?_⟩, fun g => rfl⟩
  · simpa [hgh] using hmul g h
  · rintro ⟨g⟩ ⟨h⟩ hgh
    exact Quot.sound ((hu g).mul_left_cancel
      ((hmul g h).trans ((congrArg Units.val hgh).symm.trans (mul_one _).symm)))
  · rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨Quot.mk _ f, Units.ext ((hu f).mul_left_cancel ((hmul f f).trans (mul_one _).symm))⟩
    · exact ⟨Quot.mk _ g₀, Units.ext hg₀⟩

/-- Where two signs label the members of two sets, multiplication by a sign `u` induces the
isomorphism of their groups with the coefficient `u`, up to the signs of the generators. -/
theorem map_mulLeft_of_eq_iff {S T : Type*} (s : S ≃ ℤˣ) (t : T ≃ ℤˣ) (u : ℤˣ) (x : S) (y : T)
    (σ : ℤ) : TwoElementSet.cyclicGroup.map (s.trans ((Equiv.mulLeft u).trans t.symm)) (.of x) =
      σ • .of y ↔ σ = s x * u * t y := by
  have hcard : Nat.card T = 2 := (Nat.card_congr t).trans (Nat.card_eq_fintype_card (α := ℤˣ))
  obtain ⟨z, hz⟩ : ∃ z, z = t.symm (u * s x) := ⟨_, rfl⟩
  have hz' : t z = u * s x := by simp [hz]
  have h : TwoElementSet.cyclicGroup.of z = ((t z * t y : ℤˣ) : ℤ) • .of y := by
    by_cases h : z = y
    · simp [h]
    · have hne := t.injective.ne h
      have : t z * t y = -1 := by
        rcases Int.units_eq_one_or (t z) with h1 | h1 <;>
          rcases Int.units_eq_one_or (t y) with h2 | h2 <;> simp_all
      rw [this, TwoElementSet.cyclicGroup.of_eq_neg_of (Ne.symm h)]
      simp
  have hm : TwoElementSet.cyclicGroup.map (s.trans ((Equiv.mulLeft u).trans t.symm)) (.of x) =
      .of z := by simp [hz]
  rw [hm, h, ← sub_eq_zero, ← sub_smul, TwoElementSet.cyclicGroup.zsmul_of_eq_zero_iff hcard,
    sub_eq_zero, eq_comm, hz']
  push_cast
  rw [mul_comm (u : ℤ)]

/-- **The isomorphism of a trajectory.**  An orbit with a sign gives one bijection of the
orientation sets of its ends: the sign of the orbit, for any orientations of the two classes, is the
coefficient of the isomorphism of the infinite cyclic groups of these sets which it induces. -/
theorem existsUnique_orientationSet_equiv (d : OrientationData P π)
    {a b : IrreducibleCriticalClass P π} (ha : IsNondegenerate P π (d.rep a))
    (hb : IsNondegenerate P π (d.rep b)) {O : Set (ℝ → Form M)} {σ₀ : ℤ}
    (h : IsOrbitSign d a b O σ₀) :
    ∃! β : OrientationSet P π (d.rep a) ≃ OrientationSet P π (d.rep b),
      ∀ (f : ∀ c, EndFraming P π (d.rep c)) (σ : ℤ),
        IsOrbitSign ⟨d.representative, f⟩ a b O σ ↔
          TwoElementSet.cyclicGroup.map β (.of (Quot.mk _ (f a))) = σ • .of (Quot.mk _ (f b)) := by
  classical
  obtain ⟨sa, hsa⟩ := exists_orientationSet_equiv_units (d.rep_spec a).1.1.1 (d.orientation a)
  obtain ⟨sb, hsb⟩ := exists_orientationSet_equiv_units (d.rep_spec b).1.1.1 (d.orientation b)
  have hcard : Nat.card (OrientationSet P π (d.rep b)) = 2 :=
    (Nat.card_congr sb).trans (Nat.card_eq_fintype_card (α := ℤˣ))
  -- the sign for all orientations
  have hsign : ∀ (f : ∀ c, EndFraming P π (d.rep c)) (σ : ℤ),
      IsOrbitSign ⟨d.representative, f⟩ a b O σ ↔
        σ = sa (Quot.mk _ (f a)) * σ₀ * sb (Quot.mk _ (f b)) := fun f σ => by
    have key := GaugeAnalysis.isOrbitSign_mul_relSign d ⟨d.representative, f⟩ rfl ha hb h
    rw [hsa, hsb]
    exact ⟨fun hσ => hσ.unique key, fun hσ => hσ ▸ key⟩
  obtain ⟨u, rfl⟩ := h.isUnit
  have hβ₀ := fun (f : ∀ c, EndFraming P π (d.rep c)) σ => (hsign f σ).trans
    (map_mulLeft_of_eq_iff sa sb u (Quot.mk _ (f a)) (Quot.mk _ (f b)) σ).symm
  refine ⟨_, hβ₀, fun β hβ => Equiv.ext ?_⟩
  rintro ⟨x⟩
  obtain ⟨f, rfl⟩ : ∃ f : ∀ c, EndFraming P π (d.rep c), f a = x :=
    ⟨Function.update d.orientation a x, Function.update_self ..⟩
  have h1 := (hβ f _).1 ((hsign f _).2 rfl)
  have h2 := (hβ₀ f _).1 ((hsign f _).2 rfl)
  rw [← h2] at h1
  simp only [TwoElementSet.cyclicGroup.map_of] at h1
  exact TwoElementSet.cyclicGroup.of_injective hcard h1

/-- The trajectory of index one between two generators of the perturbed flat torus is such an
orbit. -/
theorem exists_orientationSet_equiv_torus :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (a b : IrreducibleCriticalClass P.toPerturbationFamily π), a ≠ b ∧
        ∃ O ∈ trajectoryOrbits d a b,
          ∃! β : OrientationSet P.toPerturbationFamily π (d.rep a) ≃
              OrientationSet P.toPerturbationFamily π (d.rep b),
            ∀ (f : ∀ c, EndFraming P.toPerturbationFamily π (d.rep c)) (σ : ℤ),
              IsOrbitSign ⟨d.representative, f⟩ a b O σ ↔
                TwoElementSet.cyclicGroup.map β (.of (Quot.mk _ (f a))) =
                  σ • .of (Quot.mk _ (f b)) := by
  obtain ⟨P, π, d, a, b, A, σ, hab, ha, hb, -, -, -, -, hO, -, h⟩ :=
    GaugeAnalysis.TorusTrajectory.exists_isOrbitSign_nondegenerate
  exact ⟨P, π, d, a, b, hab, _, hO, existsUnique_orientationSet_equiv d ha hb h⟩

end OrientationSets

/-! ### Trajectories as anti-self-dual connections -/

section AntiSelfDual

open Set Gauge.MatrixBundle
open Quaternion (toMatrix toMatrixCLM)
open scoped Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

variable (M) in
/-- The product `SU(2)`-bundle, with one member in its cover. -/
def productBundle : Gauge.MatrixBundle.{0} (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) where
  ι := PUnit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨PUnit.unit, trivial⟩
  transition _ _ _ := 1
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := Submonoid.one_mem _
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ := one_mul 1

/-- A smooth path of connections as a connection in temporal gauge on the half cylinder. -/
def halfCylinder (e : OrientedFrame o) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) :
    HalfCylinderConnection (productBundle M) where
  spatial t :=
    { form := fun _ => (gaugeConnection e (hA t)).toFun
      smoothOn := fun _ x₀ => ((gaugeConnection e (hA t)).smooth' x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ x _ v => (gaugeConnection e (hA t)).mem_lieAlgebra' x v
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [productBundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  temporal _ _ _ := 0
  smoothOn_spatial _ x₀ :=
    (InstantonClosedPath.contDiffOn_formInChartB_ofFrame e.isFrame
      (a := fun a t x => toMatrix (A t a x))
      (fun a => toMatrixCLM.contDiff.comp_contMDiff (hs a)) x₀).mono
      (prod_mono (subset_univ _) inter_subset_left)
  smoothOn_temporal _ := contMDiffOn_const
  temporal_mem_lieAlgebra _ _ _ _ _ t := by simp
  temporal_compatible _ _ _ _ _ _ := by simp

variable {e : OrientedFrame (-o)} {A : ℝ → Form M}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- The electric field of a path of connections is its velocity. -/
theorem electricField_halfCylinder (e : OrientedFrame o) (hA : ∀ t, IsConnection (A t))
    (hs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2)
    {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace (𝓡 3) x) :
    (halfCylinder e hA hs).electricField PUnit.unit t x v =
      ∑ a, e.isFrame.coeff a x v • toMatrix (deriv (fun s => A s a x) t) := by
  have hd : ∀ a, HasDerivAt (fun s => A s a x) (deriv (fun s => A s a x) t) t := fun a =>
    ((contMDiff_iff_contDiff.1 ((hs a).comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have h : HasDerivWithinAt (fun s => ∑ a, e.isFrame.coeff a x v • toMatrix (A s a x))
      (∑ a, e.isFrame.coeff a x v • toMatrix (deriv (fun s => A s a x) t)) (Ici 0) t :=
    (HasDerivAt.fun_sum fun a _ => (toMatrixCLM.hasFDerivAt.comp_hasDerivAt t (hd a)).const_smul
      (e.isFrame.coeff a x v)).hasDerivWithinAt
  show derivWithin (fun s => ∑ a, e.isFrame.coeff a x v • toMatrix (A s a x)) (Ici 0) t -
    (NormedSpace.fromTangentSpace (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) x v) + (_ * 0 - 0 * _)) = _
  rw [h.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  simp [mfderiv_const]

variable (g) in
/-- The value at a frame vector of `F(∂t, ·) + ⋆F_A`, where the Hodge star is that of the
orientation `o`.  It vanishes when the path `A` is an anti-self-dual connection on `ℝ × M`. -/
def selfDualPart (e : OrientedFrame (-o)) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2)
    (t : ℝ) (a : Fin 3) (x : M) : Matrix (Fin 2) (Fin 2) ℂ :=
  (halfCylinder e hA hs).electricField PUnit.unit t x (e.toFun a x) +
    Manifold.hodgeStar g o 1 (((halfCylinder e hA hs).spatial t).curvature PUnit.unit) x
      ![e.toFun a x]

/-- In a frame of `-o` the sum `F(∂t, ·) + ⋆F_A` for `o` is the matrix of `∂A/∂t - *F_A`. -/
theorem selfDualPart_eq
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (hA : ∀ t, IsConnection (A t))
    (hs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2)
    {t : ℝ} (ht : 0 ≤ t) (a : Fin 3) (x : M) :
    selfDualPart g e hA hs t a x =
      toMatrix (deriv (fun s => A s a x) t - starCurvature e (A t) a x) := by
  rw [selfDualPart, FarTopology.InstantonClosed.hodgeStar_twoForm_opposite hg, map_sub, sub_eq_add_neg]
  exact congrArg₂ (· + ·) ((electricField_halfCylinder e hA hs ht x _).trans
    (Manifold.ofFrame_apply_frame e.isFrame (fun a x => toMatrix (deriv (fun s => A s a x) t)) a x))
      (congrArg Neg.neg (curvature_gaugeConnection (hA t) a x))

/-- **In a frame of `-o` the unperturbed flow is anti-self-duality on `ℝ × M` for `o`.** -/
theorem isAntiSelfDual_halfCylinder_iff
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (hA : ∀ t, IsConnection (A t))
    (hs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) :
    (halfCylinder e hA hs).IsAntiSelfDual g o ↔
      ∀ t ≥ 0, ∀ a x, deriv (fun s => A s a x) t = starCurvature e (A t) a x := by
  refine ⟨fun h t ht a x => sub_eq_zero.1 (Quaternion.toMatrix_injective ?_),
    fun h _ t ht x _ v => ?_⟩
  · rw [← selfDualPart_eq hg hA hs ht, map_zero]
    exact eq_neg_iff_add_eq_zero.1 (h PUnit.unit t ht x trivial _)
  · refine (electricField_halfCylinder e hA hs ht x v).trans (congrArg (· ![v])
      (FarTopology.InstantonClosed.oneForm_eq_of_frame (e := e)
        (Manifold.ofFrame e.isFrame (fun a x => toMatrix (deriv (fun s => A s a x) t)) x)
        (-Manifold.hodgeStar g o 1 (((halfCylinder e hA hs).spatial t).curvature PUnit.unit) x)
        fun a => eq_neg_iff_add_eq_zero.2 ?_))
    have h1 := selfDualPart_eq hg hA hs ht a x
    rw [h t ht, sub_self, map_zero, selfDualPart, electricField_halfCylinder e hA hs ht] at h1
    exact h1

/-- **The trajectories are the perturbed anti-self-dual connections on `ℝ × Y`**, where `Y` is the
manifold with the orientation `o` opposite to that of the frame: for a path in an orbit from `a` to
`b` the sum `F(∂t, ·) + ⋆F_A` is the gradient of the perturbation.  The orbit contains the
translates of the path, so this holds at all times. -/
theorem antiSelfDual_of_mem_trajectoryOrbits [MeasurableSpace M] [BorelSpace M]
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    {P : PerturbationFamily e} {π : P.Element} {d : OrientationData P π}
    {a b : IrreducibleCriticalClass P π} {O : Set (ℝ → Form M)}
    (hO : O ∈ trajectoryOrbits d a b) (hAO : A ∈ O) :
    ∃ hA hs, ∀ t ≥ 0, ∀ i x,
      selfDualPart g e (A := A) hA hs t i x = toMatrix (P.gradient π (A t) i x) := by
  obtain ⟨⟨B, k⟩, ⟨hk, hB, -⟩, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
  obtain ⟨c, rfl⟩ := hAO
  refine ⟨fun t => hB.1 _, fun i => (hB.2.1 i).comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd), fun t ht i x => ?_⟩
  rw [selfDualPart_eq hg _ _ ht, deriv_comp_add_const (fun s => B s i x) c t,
    hB.2.2.1 _ i x]
  simp [vectorField]

end AntiSelfDual

end

end InstantonFloer.Closed
