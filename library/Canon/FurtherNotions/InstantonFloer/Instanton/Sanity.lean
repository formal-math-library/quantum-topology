/-
Tests for perturbed instantons on the cylinder.
-/
import Canon.InstantonFloer.Closed.Complex.Sanity
import Canon.InstantonFloer.Closed.Trajectory.Sanity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionCokernel
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Trajectory
import Canon.Lemmas.Manifold.HodgeStarTopForms
import Canon.Lemmas.FurtherNotions.InstantonFloer.Instanton
import Canon.FurtherNotions.InstantonFloer.Instanton

/-!
# Tests for instantons on a cylinder

Without a perturbation the instantons for an orientation `oY` are the anti-self-dual connections on
`ℝ × Y` which converge at both ends.  For the orientation opposite to that of the frame they are the
trajectories of the perturbed Chern-Simons functional, and reversing the orientation reverses the
time.  The constant instantons are the critical points.  On the round three-sphere there is the
standard instanton.  On a perturbed flat torus an instanton moves from one connection to another, and
for the other orientation it is none.
-/

noncomputable section

namespace FurtherNotions.InstantonFloer

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o oY : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- At each point an orientation is that of the frame or the opposite one. -/
theorem toFun_eq_or_eq_neg (x : M) : oY.toFun x = o.toFun x ∨ oY.toFun x = -o.toFun x :=
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  (oY.toFun x).eq_or_eq_neg (o.toFun x) (Fintype.card_fin _)

/-- Reversing an orientation twice gives it back. -/
theorem neg_neg_orientation : -(-oY) = oY := by
  cases oY with
  | mk f hf => exact (Manifold.Orientation.mk.injEq _ _ _ _).mpr (funext fun x => neg_neg (f x))

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {α β α' β' : Form M} {A : ℝ → Form M}

/-- **For the orientation opposite to that of the frame the instantons are the trajectories** of the
perturbed functional. -/
theorem isInstanton_neg_iff_isFlowLine :
    IsInstanton P π (-o) α β A ↔ IsFlowLine P π α β A :=
  isInstanton_opposite_iff P π

/-- The field changes its sign with the orientation. -/
theorem orientedField_neg (B : Form M) : orientedField P π (-oY) B = -orientedField P π oY B := by
  funext a x
  have hne : -o.toFun x ≠ o.toFun x := (Module.Ray.ne_neg_self (o.toFun x)).symm
  have hneg : (-oY).toFun x = -oY.toFun x := rfl
  have hinv : - -o.toFun x = o.toFun x := neg_neg (o.toFun x)
  rcases toFun_eq_or_eq_neg (oY := oY) (o := o) x with h | h <;>
    simp [orientedField, hneg, h, hne, hinv]

/-- The field vanishes at the critical points, for every orientation. -/
theorem orientedField_eq_zero_iff (B : Form M) :
    orientedField P π oY B = 0 ↔ vectorField P π B = 0 := by
  have key : ∀ a x, orientedField P π oY B a x = 0 ↔ vectorField P π B a x = 0 := fun a x => by
    unfold orientedField
    split_ifs <;> simp
  exact ⟨fun h => funext fun a => funext fun x => (key a x).1 (congrFun (congrFun h a) x),
    fun h => funext fun a => funext fun x => (key a x).2 (congrFun (congrFun h a) x)⟩

/-- **The constant instantons are the critical points**, for every orientation. -/
theorem isInstanton_const_iff :
    IsInstanton P π oY α α (fun _ => α) ↔ α ∈ criticalSet P π := by
  constructor
  · intro h
    refine ⟨h.1 0, (orientedField_eq_zero_iff (oY := oY) α).1 (funext fun a => funext fun x => ?_)⟩
    have h1 := h.2.2.1 0 a x
    rwa [_root_.deriv_const, zero_add] at h1
  · intro h
    have hf := FarTopology.InstantonClosed.isFlowLine_const P π h
    refine ⟨hf.1, hf.2.1, fun t a x => ?_, hf.2.2.2⟩
    rw [_root_.deriv_const, zero_add]
    exact congrFun (congrFun ((orientedField_eq_zero_iff (oY := oY) α).2 h.2) a) x

/-- **An instanton has one pair of ends.** -/
theorem IsInstanton.ends_unique (h : IsInstanton P π oY α β A) (h' : IsInstanton P π oY α' β' A) :
    α = α' ∧ β = β' := by
  have hm : ∀ {γ : Form M}, IsExpSmall e (Iic 0) (fun t => (0, A t - γ)) → ∀ a x,
      Filter.Tendsto (fun t => A t a x) Filter.atBot (nhds (γ a x)) := fun h =>
    FarTopology.InstantonClosed.tendsto_of_isExpSmall (Filter.Iic_mem_atBot 0)
      Filter.tendsto_abs_atBot_atTop h
  have hp : ∀ {γ : Form M}, IsExpSmall e (Ici 0) (fun t => (0, A t - γ)) → ∀ a x,
      Filter.Tendsto (fun t => A t a x) Filter.atTop (nhds (γ a x)) := fun h =>
    FarTopology.InstantonClosed.tendsto_of_isExpSmall (Filter.Ici_mem_atTop 0)
      Filter.tendsto_abs_atTop_atTop h
  exact ⟨funext fun a => funext fun x => tendsto_nhds_unique (hm h.2.2.2.1 a x) (hm h'.2.2.2.1 a x),
    funext fun a => funext fun x => tendsto_nhds_unique (hp h.2.2.2.2 a x) (hp h'.2.2.2.2 a x)⟩

/-- An instanton is continuous in time. -/
theorem IsInstanton.continuous (h : IsInstanton P π oY α β A) (a : Fin 3) (x : M) :
    Continuous fun t => A t a x :=
  (h.2.1 a).continuous.comp (continuous_id.prodMk continuous_const)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives along the frame of the opposite function. -/
theorem iteratedDeriv_neg (w : List (Fin 3)) (f : M → ℍ[ℝ]) :
    e.iteratedDeriv w (-f) = -e.iteratedDeriv w f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show e.deriv a (e.iteratedDeriv w (-f)) = -e.deriv a (e.iteratedDeriv w f)
    rw [ih]
    funext x
    show mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (-e.iteratedDeriv w f) x (e.toFun a x) = _
    rw [mfderiv_neg]
    rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path of pairs which is small early is small late in reversed time, and conversely. -/
theorem isExpSmall_reverse {S : Set ℝ} {u : PairPath M} (h : IsExpSmall e S u) :
    IsExpSmall e (Neg.neg ⁻¹' S) fun t => u (-t) := by
  obtain ⟨δ, hδ, hC⟩ := h
  refine ⟨δ, hδ, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := hC j w
  refine ⟨C, fun t ht x => ?_⟩
  have h1 := hC (-t) ht x
  rw [abs_neg] at h1
  rw [FarTopology.InstantonClosed.Cylinder.iterate_timeDeriv_neg]
  rcases neg_one_pow_eq_or ℝ j with hj | hj
  · simpa [hj] using h1
  · simpa [hj, iteratedDeriv_neg] using h1

/-- **Reversing the orientation reverses the time.** -/
theorem isInstanton_neg_iff_reverse :
    IsInstanton P π (-oY) α β A ↔ IsInstanton P π oY β α fun t => A (-t) := by
  have key : ∀ {oY : Manifold.Orientation (𝓡 3) M} {α β : Form M} {A : ℝ → Form M},
      IsInstanton P π oY α β A → IsInstanton P π (-oY) β α fun t => A (-t) := by
    rintro oY α β A ⟨h, hs, heq, hm, hp⟩
    refine ⟨fun t => h _, fun a => (hs a).comp
      ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), fun t a x => ?_, ?_, ?_⟩
    · rw [deriv_comp_neg (fun s => A s a x) t, orientedField_neg]
      simpa [add_comm] using congrArg Neg.neg (heq (-t) a x)
    · convert isExpSmall_reverse hp using 1
      ext t
      simp
    · convert isExpSmall_reverse hm using 1
      ext t
      simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [neg_neg_orientation] using key h
  · simpa using key h

end General

section AntiSelfDual

open Gauge.MatrixBundle
open Quaternion (toMatrix)
open scoped Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o oY : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

open Classical in
/-- The star of a two-form on an orthonormal frame, for any orientation of the manifold. -/
theorem hodgeStar_twoForm_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V) (x : M) (i : Fin 3) :
    Manifold.hodgeStar g oY 1 a x ![e.toFun i x] =
      if oY.toFun x = o.toFun x then a x ![e.toFun (i + 1) x, e.toFun (i + 2) x]
      else -a x ![e.toFun (i + 1) x, e.toFun (i + 2) x] := by
  have hB : ∀ i j, g.inner x (e.isFrame.toBasisAt (mem_univ x) i)
      (e.isFrame.toBasisAt (mem_univ x) j) = if i = j then 1 else 0 := fun i j => by
    rw [e.isFrame.toBasisAt_coe, e.isFrame.toBasisAt_coe]
    exact hg x i j
  have key : ∀ o' : Manifold.Orientation (𝓡 3) M, o'.toFun x = o.toFun x →
      Manifold.hodgeStar g o' 1 a x ![e.toFun i x] =
        a x ![e.toFun (i + 1) x, e.toFun (i + 2) x] := fun o' ho' => by
    have h := Manifold.hodgeStar_two_form_apply_orthonormal_basis g o' finrank_euclideanSpace_fin
      (e.isFrame.toBasisAt (mem_univ x)) hB ((e.positive x).trans ho'.symm) a i
    simpa only [e.isFrame.toBasisAt_coe] using h
  split_ifs with h
  · exact key oY h
  · rw [FarTopology.InstantonClosed.hodgeStar_eq_neg_star_neg]
    refine congrArg Neg.neg (key (-oY) ?_)
    rw [show (-oY).toFun x = -oY.toFun x from rfl,
      (toFun_eq_or_eq_neg (oY := oY) (o := o) x).resolve_left h]
    exact neg_neg (o.toFun x)

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {α β : Form M}
  {A : ℝ → Form M}

/-- For a path of connections the equation of unperturbed instantons for `oY` is anti-self-duality
on the cylinder over the manifold with the orientation `oY`. -/
theorem isAntiSelfDual_halfCylinder_iff_orientedField
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (hA : ∀ t, IsConnection (A t))
    (hs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) :
    (halfCylinder e hA hs).IsAntiSelfDual g oY ↔
      ∀ t ≥ 0, ∀ a x, deriv (fun s => A s a x) t + orientedField P P.zero oY (A t) a x = 0 := by
  have key : ∀ t ≥ 0, ∀ a x,
      (halfCylinder e hA hs).electricField PUnit.unit t x (e.toFun a x) +
          Manifold.hodgeStar g oY 1 (((halfCylinder e hA hs).spatial t).curvature PUnit.unit) x
            ![e.toFun a x] =
        toMatrix (deriv (fun s => A s a x) t + orientedField P P.zero oY (A t) a x) := by
    intro t ht a x
    rw [hodgeStar_twoForm_frame hg, map_add]
    refine congrArg₂ (· + ·) ((electricField_halfCylinder e hA hs ht x _).trans
      (Manifold.ofFrame_apply_frame e.isFrame (fun a x => toMatrix (deriv (fun s => A s a x) t))
        a x)) ?_
    have hc : (((halfCylinder e hA hs).spatial t).curvature PUnit.unit) x
        ![e.toFun (a + 1) x, e.toFun (a + 2) x] = toMatrix (vectorField P P.zero (A t) a x) := by
      rw [vectorField, P.gradient_zero_eq, add_zero]
      exact curvature_gaugeConnection (hA t) a x
    unfold orientedField
    split_ifs
    · exact hc
    · rw [map_neg]
      exact congrArg Neg.neg hc
  refine ⟨fun h t ht a x => Quaternion.toMatrix_injective ?_, fun h _ t ht x _ v => ?_⟩
  · rw [← key t ht a x, map_zero]
    exact eq_neg_iff_add_eq_zero.1 (h PUnit.unit t ht x trivial _)
  · refine (electricField_halfCylinder e hA hs ht x v).trans (congrArg (· ![v])
      (FarTopology.InstantonClosed.oneForm_eq_of_frame (e := e)
        (Manifold.ofFrame e.isFrame (fun a x => toMatrix (deriv (fun s => A s a x) t)) x)
        (-Manifold.hodgeStar g oY 1 (((halfCylinder e hA hs).spatial t).curvature PUnit.unit) x)
        fun a => eq_neg_iff_add_eq_zero.2 ?_))
    have h1 := key t ht a x
    rw [h t ht, map_zero, electricField_halfCylinder e hA hs ht] at h1
    exact h1

/-- **Without a perturbation the instantons for `oY` are the anti-self-dual connections on `ℝ × Y`**
which converge exponentially at both ends, where `Y` is the manifold with the orientation `oY` and
the metric `g` of the frame: every translate is anti-self-dual at the times after zero. -/
theorem isInstanton_zero_iff_isAntiSelfDual
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (hA : ∀ t, IsConnection (A t))
    (hs : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) :
    IsInstanton P P.zero oY α β A ↔
      (∀ T, (halfCylinder e (fun t => hA (t + T)) fun a => (hs a).comp
          ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)).IsAntiSelfDual g oY) ∧
        IsExpSmall e (Iic 0) (fun t => (0, A t - α)) ∧
          IsExpSmall e (Ici 0) fun t => (0, A t - β) := by
  have key : (∀ T, (halfCylinder e (fun t => hA (t + T)) fun a => (hs a).comp
        ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)).IsAntiSelfDual g oY) ↔
      ∀ t a x, deriv (fun s => A s a x) t + orientedField P P.zero oY (A t) a x = 0 := by
    simp only [isAntiSelfDual_halfCylinder_iff_orientedField (P := P) hg]
    refine ⟨fun h t a x => ?_, fun h T t _ a x => ?_⟩
    · have h1 := h t 0 le_rfl a x
      rwa [deriv_comp_add_const (fun s => A s a x) t 0, zero_add] at h1
    · rw [deriv_comp_add_const (fun s => A s a x) T t]
      exact h (t + T) a x
  rw [key]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hA, hs, h.1, h.2⟩⟩

end AntiSelfDual

/-- **The standard instanton** on `ℝ × S³`: without a perturbation the multiples `f(t) (i, j, k)` of
the Maurer-Cartan form, with `f(t) = 1 / (1 + e^(2t))`, run from the flat connection `(i, j, k)` to
the trivial one, if the sphere has the orientation opposite to that of the frame.  For the
orientation of the frame they run the other way. -/
theorem isInstanton_sphereInstanton :
    IsInstanton sphereFamily sphereFamily.zero (-Manifold.sphereOrientation 3)
        GaugeAnalysis.sphereMaurerCartan 0 GaugeAnalysis.sphereInstanton ∧
      IsInstanton sphereFamily sphereFamily.zero (Manifold.sphereOrientation 3)
        0 GaugeAnalysis.sphereMaurerCartan fun t => GaugeAnalysis.sphereInstanton (-t) :=
  have h := isInstanton_neg_iff_isFlowLine.2 isFlowLine_sphereInstanton
  ⟨h, isInstanton_neg_iff_reverse.1 h⟩

/-- **An instanton which moves**: on a perturbed flat torus there is one from a connection to a
different one, for the orientation opposite to that of the frame, with a perturbation that acts at
all times; for the other orientation the same path is no instanton. -/
theorem exists_isInstanton_torus :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (α β : Form (Manifold.FlatTorus 3)) (A : ℝ → Form (Manifold.FlatTorus 3)),
      α ≠ β ∧ (∀ t, P.toPerturbationFamily.gradient π (A t) ≠ 0) ∧
        IsFlowLine P.toPerturbationFamily π α β A ∧
        IsInstanton P.toPerturbationFamily π (-Manifold.FlatTorus.orientation 3) α β A ∧
        ¬ IsInstanton P.toPerturbationFamily π (Manifold.FlatTorus.orientation 3) α β A := by
  obtain ⟨P, π, h⟩ := GaugeAnalysis.TorusTrajectory.exists_isAxisPerturbation
  have hf := GaugeAnalysis.TorusTrajectory.isFlowLine_diagPath h
  refine ⟨P, π, _, _, _, fun he => ?_, fun t h0 => ?_, hf, (isInstanton_opposite_iff _ π).2 hf,
    fun hi => ?_⟩
  · have h0 := smul_left_injective ℝ (SingularInstanton.imUnit_ne_zero 0)
      (congrFun (congrFun he 0) (0 : Manifold.FlatTorus 3))
    norm_num at h0
  · have hs := GaugeAnalysis.TorusTrajectory.diagProfile_mem t
    have h1 := GaugeAnalysis.TorusTrajectory.vectorField_diagForm h (Ioo_subset_Icc_self hs) 0
      (0 : Manifold.FlatTorus 3)
    rw [vectorField, show P.toPerturbationFamily.gradient π
      (GaugeAnalysis.TorusTrajectory.diagForm (GaugeAnalysis.TorusTrajectory.diagProfile t)) = 0 from h0,
      add_zero, GaugeAnalysis.TorusTrajectory.starCurvature_diagForm] at h1
    have h2 := smul_left_injective ℝ (SingularInstanton.imUnit_ne_zero 0) h1
    have h3 : 2 * GaugeAnalysis.TorusTrajectory.diagProfile t ^ 2 =
      (GaugeAnalysis.TorusTrajectory.diagProfile t - 1 / 16) *
        (1 / 8 - GaugeAnalysis.TorusTrajectory.diagProfile t) := h2
    nlinarith [hs.1, hs.2]
  · refine GaugeAnalysis.TorusTrajectory.velocity_diagPath_ne_zero (funext fun t => Prod.ext rfl
      (funext fun a => funext fun x => ?_))
    have h1 := hi.2.2.1 t a x
    rw [orientedField_self, ← hf.2.2.1 t a x] at h1
    rw [← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

end FurtherNotions.InstantonFloer

end
