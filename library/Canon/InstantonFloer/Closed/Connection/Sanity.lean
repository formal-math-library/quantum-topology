/-
Tests for connections on the trivial SU(2) bundle in an oriented frame.
-/
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.Irreducible
import Canon.InstantonFloer.Closed.Connection
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.InstantonFloer.ClosedConnection
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Manifold.Framing.Sanity

/-!
# Tests for connections in a frame

Models: the coordinate frame of the flat torus, where the fields commute; the twisted frame of the
half-turn manifold, which tests the terms of the brackets; the frame `∂₀, exp x₀ ∂₁, ∂₂` of `ℝ³`,
which tests the divergence term.  The constant connection `(i, j, 0)` of the torus is irreducible,
with curvature `F(e₀, e₁) = 2k`; the connection `(i, 0, 0)` is flat and reducible.
-/

namespace InstantonFloer.Closed

open scoped Manifold ContDiff Quaternion
open Manifold.FlatTorus (proj torusPhase)
open scoped RealInnerProductSpace

noncomputable section

/-- The unit `i`. -/
abbrev qi : ℍ[ℝ] := SingularInstanton.imUnit 0
/-- The unit `j`. -/
abbrev qj : ℍ[ℝ] := SingularInstanton.imUnit 1
/-- The unit `k`. -/
abbrev qk : ℍ[ℝ] := SingularInstanton.imUnit 2

/-- Over a point a form has three quaternion components. -/
theorem finrank_form_point : Module.finrank ℝ (Closed.Form PUnit) = 12 := by
  simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four]

/-- Over a point a pair is four quaternions: one for the function, three for the form. -/
theorem finrank_pair_point : Module.finrank ℝ (Closed.Pair PUnit) = 16 := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Quaternion.finrank_eq_four]

/-- The constant form with the components `v`. -/
def constForm {M : Type*} (v : Fin 3 → ℍ[ℝ]) : Form M := fun a _ => v a

@[simp] theorem qi_re : (qi).re = 0 := rfl
@[simp] theorem qi_imI : (qi).imI = 1 := rfl
@[simp] theorem qi_imJ : (qi).imJ = 0 := rfl
@[simp] theorem qi_imK : (qi).imK = 0 := rfl
@[simp] theorem qj_re : (qj).re = 0 := rfl
@[simp] theorem qj_imI : (qj).imI = 0 := rfl
@[simp] theorem qj_imJ : (qj).imJ = 1 := rfl
@[simp] theorem qj_imK : (qj).imK = 0 := rfl
@[simp] theorem qk_re : (qk).re = 0 := rfl
@[simp] theorem qk_imI : (qk).imI = 0 := rfl
@[simp] theorem qk_imJ : (qk).imJ = 0 := rfl
@[simp] theorem qk_imK : (qk).imK = 1 := rfl

theorem qi_mul_qj : qi * qj = qk := by
  ext <;> simp

theorem qj_mul_qi : qj * qi = -qk := by
  ext <;> simp

@[simp] theorem lie_quaternion (u v : ℍ[ℝ]) : ⁅u, v⁆ = u * v - v * u := Ring.lie_def u v

theorem lie_qi_qj : ⁅qi, qj⁆ = (2 : ℝ) • qk := by
  rw [lie_quaternion, qi_mul_qj, qj_mul_qi, sub_neg_eq_add, two_smul]

@[simp] theorem imUnit_ne_zero (a : Fin 3) : SingularInstanton.imUnit a ≠ 0 := by
  intro h
  fin_cases a
  · simpa using congrArg QuaternionAlgebra.imI h
  · simpa using congrArg QuaternionAlgebra.imJ h
  · simpa using congrArg QuaternionAlgebra.imK h

theorem norm_imUnit (a : Fin 3) : ‖SingularInstanton.imUnit a‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (SingularInstanton.imUnit a)
  rw [Quaternion.normSq_def'] at h
  have h1 : ‖SingularInstanton.imUnit a‖ * ‖SingularInstanton.imUnit a‖ = 1 := by
    rw [← h]
    fin_cases a <;> simp
  nlinarith [norm_nonneg (SingularInstanton.imUnit a)]

theorem re_imUnit (a : Fin 3) : (SingularInstanton.imUnit a).re = 0 := by
  fin_cases a <;> simp [SingularInstanton.imUnit]

/-- The derivatives of a constant form vanish. -/
@[simp] theorem deriv_constForm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) (v : Fin 3 → ℍ[ℝ]) (a b : Fin 3)
    (x : M) : e.deriv a (constForm v b) x = 0 := by
  change Manifold.frameDeriv e.toFun a (fun _ => v b) x = 0
  simp [Manifold.frameDeriv]
  rfl

/-- The derivatives of the zero function vanish. -/
@[simp] theorem deriv_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) (a : Fin 3) (x : M) :
    e.deriv a (0 : M → ℍ[ℝ]) x = 0 := by
  change Manifold.frameDeriv e.toFun a (fun _ => (0 : ℍ[ℝ])) x = 0
  simp [Manifold.frameDeriv]
  rfl

attribute [local simp] torusModel_structureFunction torusModel_frameDivergence
  halfTurnModel_structureFunction Manifold.HalfTurn.structureConst Manifold.HalfTurn.twistDeriv

/-! ### Frames and connections -/

/-- The flat torus has an oriented frame. -/
theorem nonempty_orientedFrame_torus :
    Nonempty (OrientedFrame (Manifold.FlatTorus.orientation 3)) :=
  ⟨torusModel⟩

/-- The coordinate fields in the order `1, 0, 2` are no frame of the standard orientation. -/
theorem not_orientedFrame_swap (f : OrientedFrame (Manifold.FlatTorus.orientation 3)) :
    f.toFun ≠ fun a => Manifold.FlatTorus.torusFrame (Equiv.swap 0 1 a) := by
  intro h
  let x : Manifold.FlatTorus 3 := 0
  have hp := f.positive x
  rw [← torusModel.positive x] at hp
  have hb : f.isFrame.toBasisAt (Set.mem_univ x) =
      (torusModel.isFrame.toBasisAt (Set.mem_univ x)).reindex (Equiv.swap 0 1) := by
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    rw [Module.Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, h,
      Equiv.symm_swap]
    rfl
  rw [hb, Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
    Module.Basis.orientation_reindex] at hp
  have h' := (Orientation.reindex ℝ _ _).injective hp
  have hdet := (Module.Basis.orientation_eq_iff_det_pos _ _).1
    ((Module.Basis.orientation_reindex (torusModel.isFrame.toBasisAt (Set.mem_univ x))
      (Equiv.swap (0 : Fin 3) 1)).trans h')
  have hperm : ⇑(torusModel.isFrame.toBasisAt (Set.mem_univ x)) =
      ⇑((torusModel.isFrame.toBasisAt (Set.mem_univ x)).reindex (Equiv.swap (0 : Fin 3) 1)) ∘
        ⇑(Equiv.swap (0 : Fin 3) 1) := by
    funext j
    simp
  rw [hperm, AlternatingMap.map_perm, Equiv.Perm.sign_swap (by decide), Module.Basis.det_self]
    at hdet
  norm_num at hdet

/-- The standard basis of `ℝ³`, as an oriented frame. -/
def euclideanModel : OrientedFrame (Manifold.Orientation.euclidean 3) where
  toFun i _ := EuclideanSpace.single i (1 : ℝ)
  isFrame :=
    { linearIndependent := fun {x} _ => by
        have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
        rwa [show ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = fun i : Fin 3 =>
          EuclideanSpace.single i (1 : ℝ) from funext fun i => by simp] at h
      generating := fun {x} _ => by
        have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq
        rw [show ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = fun i : Fin 3 =>
          EuclideanSpace.single i (1 : ℝ) from funext fun i => by simp] at h
        exact h.ge
      contMDiffOn := fun i => contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const }
  positive x := by
    rw [Module.Basis.orientation_reindex]
    refine congrArg _ (congrArg Module.Basis.orientation ?_)
    exact Module.Basis.eq_of_apply_eq fun j => (IsLocalFrameOn.toBasisAt_coe _ _ j).trans
      (show EuclideanSpace.single j (1 : ℝ) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j by simp)

/-- Euclidean space has its oriented coordinate frame, the twisted torus bundle its twisted
one. -/
theorem nonempty_orientedFrame_euclidean_halfTurn :
    Nonempty (OrientedFrame (Manifold.Orientation.euclidean 3)) ∧
      Nonempty (OrientedFrame Manifold.HalfTurn.orientation) :=
  ⟨⟨euclideanModel⟩, ⟨halfTurnModel⟩⟩

/-- The quaternion frame `x i, x j, x k` is a positive frame of the 3-sphere with its orientation
as the boundary of the ball: a closed homology sphere has an oriented frame. -/
theorem exists_orientedFrame_sphere :
    ∃ f : OrientedFrame (Manifold.sphereOrientation 3),
      f.toFun = fun i p => Manifold.quatFrame p (EuclideanSpace.single i 1) := by
  refine ⟨⟨_, Manifold.isLocalFrameOn_quatFrame, fun p => ?_⟩, rfl⟩
  rw [← Manifold.quatFrame_orientation p]
  simp only [Manifold.Orientation.euclidean, Manifold.Orientation.ofModel]
  rw [← Module.Basis.orientation_reindex, ← Module.Basis.orientation_map]
  exact congrArg Module.Basis.orientation (Module.Basis.eq_of_apply_eq fun i => by simp)

/-- A frame fixes the orientation: no frame is one for both orientations. -/
theorem orientedFrame_ne_neg {M : Type*} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (f : OrientedFrame o) (f' : OrientedFrame (-o)) :
    f.toFun ≠ f'.toFun := by
  intro h
  obtain ⟨g, hg, hp⟩ := f
  obtain ⟨g', hg', hp'⟩ := f'
  dsimp at h
  subst h
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact Module.Ray.ne_neg_self _ ((hp x).symm.trans (hp' x))

/-- An oriented frame is a smooth framing of the oriented manifold in the sense of
`Manifold.IsFraming`, with the same three fields. -/
theorem exists_isFraming {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (f : OrientedFrame o) :
    ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      Manifold.IsFraming o F ∧ ∀ a p, F p (EuclideanSpace.single a 1) = f.toFun a p := by
  let F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun p =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv
      (f.isFrame.toBasisAt (Set.mem_univ p)) (Equiv.refl _)
  have hF : ∀ a p, F p (EuclideanSpace.single a 1) = f.toFun a p := fun a p => by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv_apply a
      (f.isFrame.toBasisAt (Set.mem_univ p)) (Equiv.refl _)
    rw [Equiv.refl_apply, IsLocalFrameOn.toBasisAt_coe] at h
    simpa [F] using h
  refine ⟨F, Manifold.isFraming_iff_isLocalFrameOn.2 ?_, hF⟩
  have hfun : (fun (i : Fin 3) (p : M) => F p (EuclideanSpace.single i (1 : ℝ))) = f.toFun :=
    funext fun i => funext fun p => hF i p
  have hs : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0
      (fun (i : Fin 3) (p : M) => F p (EuclideanSpace.single i (1 : ℝ))) Set.univ :=
    hfun ▸ { linearIndependent := f.isFrame.linearIndependent
             generating := f.isFrame.generating
             contMDiffOn := fun i => (f.isFrame.contMDiffOn i).of_le bot_le }
  refine ⟨hs, fun p => ?_⟩
  rw [← f.positive p]
  exact congrArg Module.Basis.orientation (congrArg (fun b => Module.Basis.reindex b _)
    (Module.Basis.eq_of_apply_eq fun j => by simp [hF]))

/-- A constant form is a connection exactly when its values are imaginary. -/
theorem isConnection_constForm_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    (v : Fin 3 → ℍ[ℝ]) : IsConnection (constForm (M := M) v) ↔ ∀ a, (v a).re = 0 :=
  ⟨fun h a => (h a).2 (Classical.arbitrary M),
    fun h a => ⟨contMDiff_const, fun _ => h a⟩⟩

/-- The form with one component `1` is no connection: `1` is not in `su(2)`. -/
theorem not_isConnection_one :
    ¬ IsConnection (constForm (M := Manifold.FlatTorus 3) ![1, 0, 0]) := by
  rw [isConnection_constForm_iff]
  intro h
  simpa using h 0

open Classical in
/-- A form that is not smooth is no connection. -/
theorem not_isConnection_jump :
    ¬ IsConnection (fun _ q => if q = (0 : Manifold.FlatTorus 3) then qi else 0 :
      Form (Manifold.FlatTorus 3)) := by
  intro h
  have hc := (h 0).1.continuous
  have hl : Filter.Tendsto (fun t : ℝ => proj (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (0 : Manifold.FlatTorus 3)) := by
    have hcont : Continuous fun t : ℝ => proj (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
      Manifold.FlatTorus.continuous_proj.comp (continuous_id.smul continuous_const)
    have h0 := hcont.tendsto 0
    rw [zero_smul, Manifold.FlatTorus.proj_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim := (hc.tendsto (0 : Manifold.FlatTorus 3)).comp hl
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      proj (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds
      (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))] with t ht hI he
    rw [← Manifold.FlatTorus.proj_zero] at he
    obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 he 0
    have hn' : t = n ∨ -t = n := by
      simp at hn
      first
        | exact Or.inl (by linarith)
        | exact Or.inr (by linarith)
    obtain ⟨h1, h2⟩ := hI
    rcases hn' with e | e
    · have e1 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith
      have e2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      have : n = 0 := by
        have := Int.cast_lt.1 e1
        have := Int.cast_lt.1 e2
        omega
      exact ht (by simp [e, this])
    · have e1 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith
      have e2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      have : n = 0 := by
        have := Int.cast_lt.1 e1
        have := Int.cast_lt.1 e2
        omega
      exact ht (by simp only [Set.mem_singleton_iff]; rw [this] at e; simpa using e)
  have h0 : Filter.Tendsto (fun _ : ℝ => (0 : ℍ[ℝ])) (nhdsWithin 0 {0}ᶜ) (nhds qi) := by
    refine (hlim.congr' ?_).trans ?_
    · filter_upwards [hev] with t ht
      simp [ht]
    · simp
  exact imUnit_ne_zero 0 (tendsto_nhds_unique h0 tendsto_const_nhds)

/-- A continuous form need not be smooth: the form `|sin 2πx₀| i` has a corner and is no
connection. -/
theorem not_isConnection_corner :
    ¬ IsConnection (fun _ q => |(torusPhase ![1, 0, 0] q).im| • qi :
      Form (Manifold.FlatTorus 3)) := by
  intro h
  let f : ℝ → ℝ := fun t => |Real.sin (2 * Real.pi * t)|
  let L : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := QuaternionAlgebra.imI
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      fun t : ℝ => proj (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    (Manifold.FlatTorus.contMDiff_proj ∞).comp (contDiff_id.smul contDiff_const).contMDiff
  have hf : DifferentiableAt ℝ f 0 := by
    have hc := (L.contMDiff.comp ((h 0).1.comp hline)).contDiff.differentiable (by simp) 0
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have him : (torusPhase ![1, 0, 0]
        (proj (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).im = Real.sin (2 * Real.pi * t) := by
      rw [Manifold.FlatTorus.torusPhase_proj, show 2 * (Real.pi : ℂ) * Complex.I * ∑ j,
          ((![1, 0, 0] j : ℤ) : ℂ) * ((t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j : ℝ) =
            ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by simp [Fin.sum_univ_three]; ring,
        Complex.exp_ofReal_mul_I_im]
    change f t = (|(torusPhase ![1, 0, 0] _).im| • qi).imI
    rw [him]
    simp [f]
  have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun t => by simp [f]
  have h0 : HasDerivAt f 0 0 := by simpa only [hmin.deriv_eq_zero] using hf.hasDerivAt
  have hg : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at h0 ⊢
    refine Asymptotics.IsLittleO.of_abs_left ?_
    simpa [f] using h0
  have hg' : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).sin
  exact Real.two_pi_pos.ne (hg.unique hg')

/-- The constant `k` is a gauge transformation, the constant `2` is none. -/
theorem gaugeGroup_values :
    (fun _ => qk) ∈ gaugeGroup (Manifold.FlatTorus 3) ∧
      (fun _ => (2 : ℍ[ℝ])) ∉ gaugeGroup (Manifold.FlatTorus 3) := by
  refine ⟨⟨contMDiff_const, fun _ => norm_imUnit 2⟩, fun h => ?_⟩
  have h2 := h.2 0
  have e : ((2 : ℝ) : ℍ[ℝ]) = 2 := by norm_cast
  rw [← e, Quaternion.norm_coe] at h2
  norm_num at h2

/-! ### Curvature -/

/-- The constant connection `(i, j, 0)` of the torus has curvature `F(e₀, e₁) = 2k` and no
other. -/
theorem starCurvature_constForm_ij :
    starCurvature torusModel (constForm ![qi, qj, 0]) = constForm ![0, 0, (2 : ℝ) • qk] := by
  funext a x
  fin_cases a <;>
    simp [starCurvature, torusModel_structureFunction] <;>
      simp [constForm, qi_mul_qj, qj_mul_qi, two_smul]

/-- The connection `(i, 0, 0)` of the torus is flat. -/
theorem starCurvature_constForm_i :
    starCurvature torusModel (constForm ![qi, 0, 0]) = 0 := by
  funext a x
  fin_cases a <;>
    simp [starCurvature, torusModel_structureFunction] <;> simp [constForm]

/-- On the half-turn manifold the dual of the second field of the twisted frame, times `i`, has
curvature `-2π` times `i` on `(e₂, e₀)`. -/
theorem starCurvature_halfTurn (x : Manifold.HalfTurn) :
    starCurvature halfTurnModel (constForm ![0, qi, 0]) 1 x = -(2 * Real.pi) • qi := by
  simp [starCurvature, halfTurnModel_structureFunction]
  simp [constForm, 
    Fin.sum_univ_three]

/-- The function `exp (2π u q₀)` on the torus, for a unit `u`. -/
def circleLoop (u : ℍ[ℝ]) (q : Manifold.FlatTorus 3) : ℍ[ℝ] :=
  (Complex.reCLM.smulRight (1 : ℍ[ℝ]) + Complex.imCLM.smulRight u) (torusPhase ![1, 0, 0] q)

theorem contDiff_circleLoop (u : ℍ[ℝ]) :
    ContDiff ℝ ∞ (circleLoop u ∘ proj) :=
  (Complex.reCLM.smulRight (1 : ℍ[ℝ]) + Complex.imCLM.smulRight u).contDiff.comp
    (Manifold.FlatTorus.contDiff_torusPhase _)

@[simp] theorem circleLoop_zero (u : ℍ[ℝ]) : circleLoop u 0 = 1 := by
  have h : torusPhase ![1, 0, 0] (0 : Manifold.FlatTorus 3) = 1 := by
    rw [← Manifold.FlatTorus.proj_zero, Manifold.FlatTorus.torusPhase_proj]
    simp
  simp [circleLoop, h]
/-- The fields of the frame `∂₀, exp x₀ ∂₁, ∂₂` of `ℝ³` satisfy `[e₀, e₁] = e₁`. -/
theorem structureFunction_hyperbolic (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Manifold.structureFunction hyperbolicModel.isFrame 0 1 k x = if 1 = k then 1 else 0 := by
  have hd : ∀ k, DifferentiableAt ℝ (hyperbolicFactor k) x := fun k =>
    ((contDiff_hyperbolicFactor k).differentiable (by simp)).differentiableAt
  have h1 : ∀ k, fderiv ℝ (fun y => hyperbolicFactor k y •
      EuclideanSpace.single k (1 : ℝ)) x =
      (fderiv ℝ (hyperbolicFactor k) x).smulRight (EuclideanSpace.single k (1 : ℝ)) := fun k =>
    ((hd k).hasFDerivAt.smul_const (EuclideanSpace.single k (1 : ℝ))).fderiv
  have h0 : fderiv ℝ (hyperbolicFactor 0) x = 0 := by
    have e : hyperbolicFactor 0 = fun _ => (1 : ℝ) := funext fun y => by simp [hyperbolicFactor]
    rw [e]; simp
  have he : fderiv ℝ (hyperbolicFactor 1) x (EuclideanSpace.single 0 1) = Real.exp (x 0) := by
    have e : hyperbolicFactor 1 = fun y : EuclideanSpace ℝ (Fin 3) => Real.exp
        ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y) :=
      funext fun y => by simp [hyperbolicFactor]
    rw [e, ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)).exp.fderiv]
    simp
  have hbr : VectorField.mlieBracket (𝓡 3) (hyperbolicFrame 0) (hyperbolicFrame 1) x =
      hyperbolicFrame 1 x := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ
      (fun y => hyperbolicFactor 0 y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (fun y => hyperbolicFactor 1 y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) Set.univ x = _
    rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
    beta_reduce
    rw [h1, h1, h0]
    simp [he, hyperbolicFrame, hyperbolicFactor]
  change isLocalFrameOn_hyperbolicFrame.coeff k x
    (VectorField.mlieBracket (𝓡 3) (hyperbolicFrame 0) (hyperbolicFrame 1) x) = _
  rw [hbr, coeff_hyperbolicFrame]

/-- In this frame the dual of the second field, times `i`, has curvature `-i` on `(e₀, e₁)`: the
bracket of two fields of a frame can be a multiple of one of them. -/
theorem starCurvature_hyperbolic (x : EuclideanSpace ℝ (Fin 3)) :
    starCurvature hyperbolicModel (constForm ![0, qi, 0]) 2 x = -qi := by
  simp [starCurvature, structureFunction_hyperbolic]
  simp [constForm]


@[simp] theorem deriv_circleLoop_zero (u : ℍ[ℝ]) (a : Fin 3) :
    torusModel.deriv a (circleLoop u) 0 = (2 * Real.pi * (![1, 0, 0] : Fin 3 → ℤ) a) • u := by
  have h : torusPhase ![1, 0, 0] (0 : Manifold.FlatTorus 3) = 1 := by
    rw [← Manifold.FlatTorus.proj_zero, Manifold.FlatTorus.torusPhase_proj]
    simp
  change Manifold.frameDeriv Manifold.FlatTorus.torusFrame a
    (fun q => (Complex.reCLM.smulRight (1 : ℍ[ℝ]) + Complex.imCLM.smulRight u)
      (torusPhase ![1, 0, 0] q)) 0 = _
  rw [Manifold.FlatTorus.frameDeriv_torusFrame_clm_comp _
    ((Manifold.FlatTorus.contDiff_torusPhase _).of_le (by simp)),
    Manifold.FlatTorus.frameDeriv_torusPhase, h]
  simp

/-- The component `exp (2π u q₀)` along `∂₂` has `(*F)₁ = -∂₀` of it: `-2π i` at the origin. -/
theorem starCurvature_deriv :
    starCurvature torusModel (![0, 0, circleLoop qi] : Form _) 1 0 = -(2 * Real.pi) • qi := by
  have h0 : torusModel.deriv 2 (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) 0 = 0 :=
    torusModel_deriv_const 2 0 0
  have h1 := deriv_circleLoop_zero qi 0
  simp [starCurvature, torusModel_structureFunction, h0, h1, Ring.lie_def]

/-- The component `exp (2π u q₀)` along `∂₁` has `(*F)₂ = ∂₀` of it: `2π i` at the origin. -/
theorem starCurvature_deriv_two :
    starCurvature torusModel (![0, circleLoop qi, 0] : Form _) 2 0 = (2 * Real.pi) • qi := by
  have h1 := deriv_circleLoop_zero qi 0
  simp [starCurvature, torusModel_structureFunction, h1]

/-- On the half-turn manifold the dual of the third field of the twisted frame, times `i`, has
curvature `-2π` times `i` on `(e₀, e₁)`. -/
theorem starCurvature_halfTurn_two (x : Manifold.HalfTurn) :
    starCurvature halfTurnModel (constForm ![0, 0, qi]) 2 x = -(2 * Real.pi) • qi := by
  simp [starCurvature, halfTurnModel_structureFunction]
  simp [constForm, 
    Fin.sum_univ_three]

/-! ### Gauge transformations -/

/-- The unit quaternion `(3 + 4i)/5`. -/
def rationalUnit : ℍ[ℝ] := (3 / 5 : ℝ) • 1 + (4 / 5 : ℝ) • qi

/-- The constant `(3 + 4i)/5` turns `j` into `(-7j - 24k)/25`. -/
theorem gaugeTransform_constForm (x : Manifold.FlatTorus 3) :
    gaugeTransform torusModel (fun _ => rationalUnit) (constForm ![qj, 0, 0]) 0 x =
      (-7 / 25 : ℝ) • qj + (-24 / 25 : ℝ) • qk := by
  have hinv : rationalUnit⁻¹ = star rationalUnit :=
    inv_eq_of_mul_eq_one_left (by ext <;> simp [rationalUnit] <;> norm_num)
  simp only [gaugeTransform, torusModel_deriv_const, mul_zero, add_zero]
  rw [hinv]
  simp only [constForm, Matrix.cons_val_zero]
  ext <;> simp [rationalUnit] <;> norm_num

/-- The loop `exp (2π i q₀)` carries the trivial connection to `(2π i, 0, 0)` at the origin. -/
theorem gaugeTransform_circleLoop :
    (fun a => gaugeTransform torusModel (circleLoop qi) 0 a 0) =
      ![(2 * Real.pi) • qi, 0, 0] := by
  funext a
  simp only [gaugeTransform, circleLoop_zero, deriv_circleLoop_zero]
  fin_cases a <;> simp

section Covariance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

theorem deriv_const (a : Fin 3) (p : ℍ[ℝ]) (x : M) : e.deriv a (fun _ => p) x = 0 := by
  simp [OrientedFrame.deriv, Manifold.frameDeriv]
  rfl

theorem deriv_neg_one (a : Fin 3) (x : M) : e.deriv a (-1 : M → ℍ[ℝ]) x = 0 :=
  deriv_const e a (-1) x

/-- The centre fixes every connection. -/
theorem gaugeTransform_center (A : Form M) :
    gaugeTransform e 1 A = A ∧ gaugeTransform e (-1) A = A := by
  refine ⟨funext fun a => funext fun x => ?_, funext fun a => funext fun x => ?_⟩
  · have := deriv_const e a 1 x
    simp only [gaugeTransform, Pi.one_apply]
    rw [show (1 : M → ℍ[ℝ]) = fun _ => 1 from rfl, this]
    simp
  · simp [gaugeTransform, deriv_neg_one]

/-- The curvature is covariant: for a constant `p ≠ 0` one has `F (p · A) = p⁻¹ F A p`. -/
theorem starCurvature_gaugeTransform_const (p : ℍ[ℝ]) (hp : p ≠ 0) (A : Form M)
    (hA : IsConnection A) (a : Fin 3) (x : M) :
    starCurvature e (gaugeTransform e (fun _ => p) A) a x = p⁻¹ * starCurvature e A a x * p := by
  let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p).comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] p⁻¹)
  have hg : ∀ b, gaugeTransform e (fun _ => p) A b = fun y => L (A b y) := fun b => by
    funext y
    simp [gaugeTransform, deriv_const, L]
  have hd : ∀ b c, e.deriv c (fun y => L (A b y)) x = L (e.deriv c (A b) x) := fun b c => by
    have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (A b) x :=
      ((hA b).1 x).mdifferentiableAt (by simp)
    simp only [OrientedFrame.deriv, Manifold.frameDeriv]
    change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (L ∘ A b) x _ = _
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hf, mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  have hl : ∀ u v : ℍ[ℝ], ⁅L u, L v⁆ = L ⁅u, v⁆ := fun u v => by
    simp [L, Ring.lie_def, mul_sub, mul_assoc, hp]
  change starCurvature e (gaugeTransform e (fun _ => p) A) a x = L (starCurvature e A a x)
  simp only [starCurvature, hg, hd, hl, map_add, map_sub, map_sum, map_smul]

/-- The formula of the transformation is that of `Gauge.GaugeTransformation.Carries`. -/
theorem gaugeTransform_eq_of_carries (G : Submonoid ℍ[ℝ])
    (g : Gauge.GaugeTransformation (𝓡 3) M G) (A A' : Gauge.Connection (𝓡 3) M G)
    (h : g.Carries A A') :
    (fun a x => A' x ![e.toFun a x]) = gaugeTransform e g.toFun fun a x => A x ![e.toFun a x] := by
  funext a x
  rw [h x (e.toFun a x)]
  simp only [gaugeTransform, Ring.inverse_eq_inv]
  rfl

end Covariance

/-! ### Irreducibility -/

/-- The connection `(i, 0, 0)` of the torus is reducible: the constant `i` fixes it. -/
theorem not_isIrreducible_constForm_i :
    ¬ IsIrreducible torusModel (constForm ![qi, 0, 0]) := by
  intro h
  have hfix : gaugeTransform torusModel (fun _ => qi) (constForm ![qi, 0, 0]) =
      constForm ![qi, 0, 0] := by
    funext a x
    fin_cases a <;> simp [gaugeTransform, torusModel_deriv_const, constForm, imUnit_ne_zero]
  rcases h _ ⟨contMDiff_const, fun _ => norm_imUnit 0⟩ hfix with e | e
  · simpa using congrArg QuaternionAlgebra.imI (congrFun e 0)
  · simpa using congrArg QuaternionAlgebra.imI (congrFun e 0)

/-- The trivial connection is reducible. -/
theorem not_isIrreducible_zero : ¬ IsIrreducible torusModel 0 := by
  intro h
  have hfix : gaugeTransform torusModel (fun _ => qi) 0 = 0 := by
    funext a x
    simp [gaugeTransform, torusModel_deriv_const]
  rcases h _ ⟨contMDiff_const, fun _ => norm_imUnit 0⟩ hfix with e | e
  · simpa using congrArg QuaternionAlgebra.imI (congrFun e 0)
  · simpa using congrArg QuaternionAlgebra.imI (congrFun e 0)

/-- The connection `(i, j, 0)` of the torus is irreducible. -/
theorem isIrreducible_constForm_ij : IsIrreducible torusModel (constForm ![qi, qj, 0]) := by
  intro g ⟨hg, hn⟩ hfix
  have hne : ∀ x, g x ≠ 0 := fun x e => by simpa [e] using hn x
  -- the equation `dg = g A - A g`
  have heq : ∀ a x, torusModel.deriv a g x =
      g x * (![qi, qj, 0] : Fin 3 → ℍ[ℝ]) a - (![qi, qj, 0] : Fin 3 → ℍ[ℝ]) a * g x := by
    intro a x
    have h := congrArg (g x * ·) (congrFun (congrFun hfix a) x)
    simp only [gaugeTransform, constForm, mul_add, ← mul_assoc, mul_inv_cancel₀ (hne x),
      one_mul] at h
    exact eq_sub_of_add_eq' h
  -- the pull-back to `ℝ³`
  let G : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := g ∘ proj
  have hG : ContDiff ℝ ∞ G := (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj g).1 hg
  let L : Fin 3 → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun a =>
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ((![qi, qj, 0] : Fin 3 → ℍ[ℝ]) a) -
      ContinuousLinearMap.mul ℝ ℍ[ℝ] ((![qi, qj, 0] : Fin 3 → ℍ[ℝ]) a)
  have hL : ∀ a (q : ℍ[ℝ]),
      L a q = q * (![qi, qj, 0] : Fin 3 → ℍ[ℝ]) a - (![qi, qj, 0] : Fin 3 → ℍ[ℝ]) a * q :=
    fun _ _ => rfl
  have hD : ∀ a z, fderiv ℝ G z (EuclideanSpace.single a 1) = L a (G z) := fun a z => by
    rw [← torusModel_deriv_proj, heq]
    simp [L, G]
  have hd : ∀ z, DifferentiableAt ℝ G z := fun z => (hG.differentiable (by simp)) z
  have hcomm : ∀ a b z, L b (L a (G z)) = L a (L b (G z)) := by
    intro a b z
    have hs := hG.contDiffAt.isSymmSndFDerivAt (x := z)
      (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
    have hF : DifferentiableAt ℝ (fderiv ℝ G) z :=
      ((hG.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero) z
    have key : ∀ c d, fderiv ℝ (fderiv ℝ G) z (EuclideanSpace.single c 1)
        (EuclideanSpace.single d 1) = L d (L c (G z)) := by
      intro c d
      have e1 : fderiv ℝ (fun w => fderiv ℝ G w (EuclideanSpace.single d 1)) z
          (EuclideanSpace.single c 1) =
          fderiv ℝ (fderiv ℝ G) z (EuclideanSpace.single c 1) (EuclideanSpace.single d 1) := by
        have := ((ContinuousLinearMap.apply ℝ ℍ[ℝ] (EuclideanSpace.single d (1 : ℝ))).hasFDerivAt.comp
          z hF.hasFDerivAt).fderiv
        exact congrFun (congrArg DFunLike.coe this) _
      rw [← e1, show (fun w => fderiv ℝ G w (EuclideanSpace.single d 1)) = L d ∘ G from
        funext (hD d), ((L d).hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv]
      simp [hD c]
    rw [← key, ← key]
    exact hs.eq _ _
  -- hence the values commute with `k`, so lie in the span of `1` and `k`
  have hk : ∀ z, (G z).imI = 0 ∧ (G z).imJ = 0 := fun z => by
    have h := hcomm 0 1 z
    have h1 := congrArg QuaternionAlgebra.imI h
    have h2 := congrArg QuaternionAlgebra.imJ h
    simp [hL] at h1 h2
    constructor <;> linarith
  -- so the derivative along `∂₀` kills the coefficient of `k`
  have hk' : ∀ z, (G z).imK = 0 := fun z => by
    let P : ℍ[ℝ] →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ (-1 : ℝ) 0 (-1))
    have h0 : P ∘ G = fun _ => (0 : ℝ) := funext fun w => (hk w).2
    have h1 := (P.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
    rw [h0] at h1
    have h2 := congrFun (congrArg DFunLike.coe h1) (EuclideanSpace.single 0 1)
    rw [ContinuousLinearMap.comp_apply, hD, fderiv_const_apply] at h2
    change 0 = (L 0 (G z)).imJ at h2
    simp [hL, (hk z).1, (hk z).2] at h2
    linarith
  have hre : ∀ z, G z = ((G z).re : ℍ[ℝ]) := fun z => by
    ext <;> simp [(hk z).1, (hk z).2, hk' z]
  have hzero : ∀ z, fderiv ℝ G z = 0 := fun z => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
      ext j
      simp [Fin.sum_univ_three]
      fin_cases j <;> simp
    rw [hv, map_sum]
    simp only [map_smul, hD]
    rw [hre z]
    simp [L, Quaternion.mul_coe_eq_smul,
      Quaternion.coe_mul_eq_smul]
  have hconst : ∀ z, G z = G 0 := fun z =>
    is_const_of_fderiv_eq_zero (hG.differentiable (by simp)) hzero z 0
  have hval : (G 0).re = 1 ∨ (G 0).re = -1 := by
    have h := hn (proj (0 : EuclideanSpace ℝ (Fin 3)))
    change ‖G 0‖ = 1 at h
    rw [hre 0, Quaternion.norm_coe, Real.norm_eq_abs] at h
    exact (abs_eq zero_le_one).1 h
  rcases hval with e | e
  · left
    funext x
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    change G z = 1
    rw [hconst z, hre 0, e]
    simp
  · right
    funext x
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    change G z = -1
    rw [hconst z, hre 0, e]
    simp

/-! ### The extended Hessian -/

/-- At the trivial connection of the torus the constant pairs are in the kernel. -/
theorem extendedHessian_zero_const (p : ℍ[ℝ]) (v : Fin 3 → ℍ[ℝ]) :
    extendedHessian torusModel 0 (fun _ => p, constForm v) = 0 := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [extendedHessian, covAdjoint, covDeriv, starCovCurl, constForm, torusModel_deriv_const,
      torusModel_structureFunction, torusModel_frameDivergence]

/-- At `(i, 0, 0)` the function `j` is sent to the 1-form `(2k, 0, 0)`. -/
theorem extendedHessian_function :
    extendedHessian torusModel (constForm ![qi, 0, 0]) (fun _ => qj, 0) =
      (0, constForm ![(2 : ℝ) • qk, 0, 0]) := by
  have h0 : ∀ a x, torusModel.deriv a (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) x = 0 := fun a x =>
    torusModel_deriv_const a 0 x
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [extendedHessian, covAdjoint, constForm, h0]
  · fin_cases a <;>
      simp [extendedHessian, covDeriv, starCovCurl, constForm, torusModel_deriv_const, h0,
        torusModel_structureFunction, qi_mul_qj, qj_mul_qi, two_smul]

/-- At `(i, 0, 0)` the 1-form `(0, j, 0)` is sent to `(0, (0, 0, 2k))`. -/
theorem extendedHessian_curl :
    extendedHessian torusModel (constForm ![qi, 0, 0]) (0, constForm ![0, qj, 0]) =
      (0, constForm ![0, 0, (2 : ℝ) • qk]) := by
  have h0 : ∀ a x, torusModel.deriv a (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) x = 0 := fun a x =>
    torusModel_deriv_const a 0 x
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [extendedHessian, covAdjoint, constForm, Fin.sum_univ_three,
      torusModel_frameDivergence]
  · fin_cases a <;>
      simp [extendedHessian, covDeriv, starCovCurl, constForm, h0,
        torusModel_structureFunction, qi_mul_qj, qj_mul_qi, two_smul]

/-- At `(i, 0, 0)` the 1-form `(j, 0, 0)` has `d_A^* = -2k`. -/
theorem extendedHessian_adjoint (x : Manifold.FlatTorus 3) :
    (extendedHessian torusModel (constForm ![qi, 0, 0]) (0, constForm ![qj, 0, 0])).1 x =
      -((2 : ℝ) • qk) := by
  simp [extendedHessian, covAdjoint, constForm, Fin.sum_univ_three,
    torusModel_frameDivergence, qi_mul_qj, qj_mul_qi, two_smul]

/-- At the trivial connection `d^*` is minus the derivative on the first component. -/
theorem extendedHessian_adjoint_deriv :
    (extendedHessian torusModel 0 (0, ![circleLoop qi, 0, 0])).1 0 = -((2 * Real.pi) • qi) := by
  have h0 : ∀ a x, torusModel.deriv a (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) x = 0 := fun a x =>
    torusModel_deriv_const a 0 x
  simp [extendedHessian, covAdjoint, Fin.sum_univ_three, torusModel_frameDivergence, h0,
    deriv_circleLoop_zero]


/-- The value of a form on the bracket of two fields can come from one of these fields: for the
frame `∂₀, exp x₀ ∂₁, ∂₂` of `ℝ³`, `(* d (0, i, 0))₂ = -i`. -/
theorem extendedHessian_hyperbolic_two (x : EuclideanSpace ℝ (Fin 3)) :
    (extendedHessian hyperbolicModel 0 (0, constForm ![0, qi, 0])).2 2 x = -qi := by
  simp [extendedHessian, covDeriv, starCovCurl, structureFunction_hyperbolic]
  simp [constForm]
/-- The linearised curvature has the sign of the curl: `(* d b)₁ = -∂₀ b₂`. -/
theorem extendedHessian_curl_deriv :
    (extendedHessian torusModel 0 (0, ![0, 0, circleLoop qi])).2 1 0 = -((2 * Real.pi) • qi) := by
  have h0 : ∀ a x, torusModel.deriv a (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) x = 0 := fun a x =>
    torusModel_deriv_const a 0 x
  simp [extendedHessian, covDeriv, starCovCurl, torusModel_structureFunction, h0,
    deriv_circleLoop_zero]

/-- For the frame `∂₀, exp x₀ ∂₁, ∂₂` of `ℝ³` the volume is `exp (-x₀) dx`, so the first field
has divergence `-1`: the dual form `dx₀` of that field, times `i`, has `d^* = i`. -/
theorem extendedHessian_divergence (x : EuclideanSpace ℝ (Fin 3)) :
    (extendedHessian hyperbolicModel 0 (0, constForm ![qi, 0, 0])).1 x = qi := by
  simp [extendedHessian, covAdjoint, constForm, Fin.sum_univ_three,
    hyperbolicModel_frameDivergence_zero]

/-- The bracket terms of `* d`: on the half-turn manifold `(* d (0, i, 0))₁ = -2π i`. -/
theorem extendedHessian_halfTurn (x : Manifold.HalfTurn) :
    (extendedHessian halfTurnModel 0 (0, constForm ![0, qi, 0])).2 1 x =
      -(2 * Real.pi) • qi := by
  simp [extendedHessian, covDeriv, starCovCurl, constForm, 
    halfTurnModel_structureFunction, Manifold.HalfTurn.structureConst,
    Manifold.HalfTurn.twistDeriv, Fin.sum_univ_three]

/-- The linearised curvature has the sign of the curl: `(* d b)₂ = ∂₀ b₁`. -/
theorem extendedHessian_curl_deriv_two :
    (extendedHessian torusModel 0 (0, ![0, circleLoop qi, 0])).2 2 0 = (2 * Real.pi) • qi := by
  simp [extendedHessian, covDeriv, starCovCurl, torusModel_structureFunction,
    deriv_circleLoop_zero]

/-- The bracket terms of `* d`: on the half-turn manifold `(* d (0, 0, i))₂ = -2π i`. -/
theorem extendedHessian_halfTurn_two (x : Manifold.HalfTurn) :
    (extendedHessian halfTurnModel 0 (0, constForm ![0, 0, qi])).2 2 x =
      -(2 * Real.pi) • qi := by
  simp [extendedHessian, covDeriv, starCovCurl, halfTurnModel_structureFunction]
  simp [constForm, 
    Fin.sum_univ_three]

/-! ### The connections of `Gauge` -/

/-- The components in a frame of a connection of `Gauge`. -/
def components {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
    {G : Submonoid ℍ[ℝ]} (A : Gauge.Connection (𝓡 3) M G) : Form M :=
  fun a x => A x ![e.toFun a x]

/-- On the torus the dual of the curvature is the curvature `dA + A ∧ A` of `Gauge` on the pairs
of fields of the frame. -/
theorem starCurvature_eq_curvature (G : Submonoid ℍ[ℝ])
    (A : Gauge.Connection (𝓡 3) (Manifold.FlatTorus 3) G) (z : EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) :
    starCurvature torusModel (components torusModel A) a (proj z) =
      A.curvature (proj z)
        ![torusModel.toFun (a + 1) (proj z), torusModel.toFun (a + 2) (proj z)] := by
  let P := Manifold.FlatTorus.pullback A.toFun
  have hP : ContDiff ℝ ∞ P := (Manifold.FlatTorus.isSmoothForm_iff A.toFun).1 A.smooth'
  have hd : DifferentiableAt ℝ P z := (hP.differentiable (by simp)) z
  have hc : ∀ b c, torusModel.deriv c (components torusModel A b) (proj z) =
      fderiv ℝ P z (EuclideanSpace.single c 1) ![EuclideanSpace.single b 1] := by
    intro b c
    rw [torusModel_deriv_proj]
    exact fderiv_continuousAlternatingMap_apply_const_apply hd
      ![EuclideanSpace.single b (1 : ℝ)] (EuclideanSpace.single c (1 : ℝ))
  have hext := congrFun (Manifold.FlatTorus.pullback_extDeriv A.toFun) z
  have h2 := Manifold.extDerivWithin_apply_two (hd.differentiableWithinAt (s := Set.univ))
    uniqueDiffWithinAt_univ (EuclideanSpace.single (a + 1) (1 : ℝ))
    (EuclideanSpace.single (a + 2) (1 : ℝ))
  rw [extDerivWithin_univ, fderivWithin_univ, ← hext] at h2
  rw [starCurvature, hc, hc]
  simp only [torusModel_structureFunction, zero_smul, Finset.sum_const_zero, sub_zero,
    lie_quaternion]
  rw [← h2]
  exact (congrArg (Manifold.extDeriv (𝓡 3) A.toFun (proj z) ![_, _] + ·)
    (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ ℍ[ℝ]) A.toFun A.toFun _ _ _)).symm

/-- The value of a connection of `Gauge` on a vector, as a linear map of the vector. -/
def valueMap {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {G : Submonoid ℍ[ℝ]} (A : Gauge.Connection (𝓡 3) M G) (x : M) :
    TangentSpace (𝓡 3) x →ₗ[ℝ] ℍ[ℝ] where
  toFun v := A x ![v]
  map_add' v w := (A x).toAlternatingMap.map_vecCons_add ![] v w
  map_smul' c v := (A x).toAlternatingMap.map_vecCons_smul ![] c v

/-- A connection of `Gauge` for the unit quaternions takes imaginary values. -/
theorem re_components {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
    (A : Gauge.Connection (𝓡 3) M (Submonoid.unitSphere ℍ[ℝ])) (a : Fin 3) (x : M) :
    (components e A a x).re = 0 := by
  have h := A.mem_lieAlgebra' x ![e.toFun a x] 1
  rw [one_smul] at h
  change NormedSpace.exp (components e A a x) ∈ Metric.sphere (0 : ℍ[ℝ]) 1 at h
  rw [mem_sphere_zero_iff_norm, Quaternion.norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  exact (Real.exp_eq_one_iff _).1 h

/-- A quaternion which commutes with `i` and with `j` is real. -/
theorem eq_coe_re_of_commute {q : ℍ[ℝ]} (h1 : q * qi = qi * q) (h2 : q * qj = qj * q) :
    q = (q.re : ℍ[ℝ]) := by
  have a := congrArg QuaternionAlgebra.imJ h1
  have b := congrArg QuaternionAlgebra.imK h1
  have c := congrArg QuaternionAlgebra.imK h2
  simp at a b c
  ext <;> simp <;> linarith

/-- For the unit quaternions and a connected manifold, irreducibility is that of `Gauge`. -/
theorem isIrreducible_components_iff {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
    (A : Gauge.Connection (𝓡 3) M (Submonoid.unitSphere ℍ[ℝ])) :
    IsIrreducible e (components e A) ↔ A.IsIrreducible := by
  have hmem : ∀ q : ℍ[ℝ], q ∈ Submonoid.unitSphere ℍ[ℝ] ↔ ‖q‖ = 1 := fun q => by
    change q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 ↔ ‖q‖ = 1
    rw [mem_sphere_zero_iff_norm]
  have hcarry : ∀ g : Gauge.GaugeTransformation (𝓡 3) M (Submonoid.unitSphere ℍ[ℝ]),
      g.Carries A A ↔ gaugeTransform e g.toFun (components e A) = components e A := by
    intro g
    refine ⟨fun h => (gaugeTransform_eq_of_carries e _ g A A h).symm, fun h x v => ?_⟩
    let D : TangentSpace (𝓡 3) x →ₗ[ℝ] ℍ[ℝ] :=
      { toFun := fun v => NormedSpace.fromTangentSpace (g x)
          (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g.toFun x v)
        map_add' := fun v w => by simp
        map_smul' := fun c v => by simp }
    let R : TangentSpace (𝓡 3) x →ₗ[ℝ] ℍ[ℝ] :=
      (LinearMap.mulRight ℝ (g x)).comp
          ((LinearMap.mulLeft ℝ (Ring.inverse (g x))).comp (valueMap A x)) +
        (LinearMap.mulLeft ℝ (Ring.inverse (g x))).comp D
    suffices valueMap A x = R from LinearMap.congr_fun this v
    refine (e.isFrame.toBasisAt (Set.mem_univ x)).ext fun a => ?_
    rw [IsLocalFrameOn.toBasisAt_coe]
    refine (congrFun (congrFun h a) x).symm.trans ?_
    simp only [gaugeTransform, components, R, D, valueMap, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Ring.inverse_eq_inv]
    rfl
  constructor
  · intro h g
    have hg : g.toFun ∈ gaugeGroup M := ⟨g.smooth', fun x => (hmem _).1 (g.mem' x)⟩
    constructor
    · intro hc
      rcases h _ hg ((hcarry g).1 hc) with e' | e' <;> rw [show (⇑g : M → ℍ[ℝ]) = g.toFun from rfl,
        e']
      · exact ⟨IsLocallyConstant.const 1, fun x q _ => by simp⟩
      · exact ⟨IsLocallyConstant.const (-1), fun x q _ => by simp⟩
    · rintro ⟨hl, hz⟩
      rw [hcarry]
      funext a x
      have hreal : g x = ((g x).re : ℍ[ℝ]) := eq_coe_re_of_commute
        (hz x _ ((hmem _).2 (norm_imUnit 0))) (hz x _ ((hmem _).2 (norm_imUnit 1)))
      have hconst : g.toFun = fun _ => g.toFun x := funext fun y => hl.apply_eq_of_preconnectedSpace y x
      have hd : e.deriv a g.toFun x = 0 := by
        rw [hconst]
        exact deriv_const e a _ x
      have hne : g x ≠ 0 := fun h0 => by
        have := (hmem _).1 (g.mem' x)
        rw [show g.toFun x = g x from rfl, h0] at this
        simp at this
      change (g x)⁻¹ * components e A a x * g x + (g x)⁻¹ * e.deriv a g.toFun x = _
      rw [hd, mul_zero, add_zero, mul_assoc, hreal, ← Quaternion.coe_commutes, ← mul_assoc,
        inv_mul_cancel₀ (hreal ▸ hne), one_mul]
  · intro h g hg hfix
    have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg.2 x
    let g' : Gauge.GaugeTransformation (𝓡 3) M (Submonoid.unitSphere ℍ[ℝ]) :=
      { toFun := g
        smooth' := hg.1
        mem' := fun x => (hmem _).2 (hg.2 x)
        isUnit' := fun x => isUnit_iff_ne_zero.2 (hne x)
        inverse_mem' := fun x => (hmem _).2 (by rw [Ring.inverse_eq_inv, norm_inv, hg.2, inv_one]) }
    obtain ⟨hl, hz⟩ := (h g').1 ((hcarry g').2 hfix)
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact Or.inl (funext fun x => (hM.false x).elim)
    have hreal : g x₀ = ((g x₀).re : ℍ[ℝ]) := eq_coe_re_of_commute
      (hz x₀ _ ((hmem _).2 (norm_imUnit 0))) (hz x₀ _ ((hmem _).2 (norm_imUnit 1)))
    have hn := hg.2 x₀
    rw [hreal, Quaternion.norm_coe, Real.norm_eq_abs] at hn
    rcases (abs_eq zero_le_one).1 hn with e' | e'
    · left
      funext x
      refine (hl.apply_eq_of_preconnectedSpace x x₀).trans (?_ : g x₀ = _)
      rw [hreal, e']
      simp
    · right
      funext x
      refine (hl.apply_eq_of_preconnectedSpace x x₀).trans (?_ : g x₀ = _)
      rw [hreal, e']
      simp

/-! ### Holonomy -/

/-- The holonomy of the trivial connection is trivial, witnessed by the constant transport. -/
theorem isTransport_zero (c : ℝ → Manifold.FlatTorus 3) :
    IsTransport torusModel 0 c fun _ => 1 := by
  refine ⟨rfl, fun τ _ => ?_⟩
  simpa [alongCurve] using hasDerivWithinAt_const τ _ (1 : ℍ[ℝ])

/-- If the transports of a connection along a curve all end at `w` and one exists, `w` is the
holonomy. -/
theorem holonomy_eq_of_transport (A : Form (Manifold.FlatTorus 3))
    (c : ℝ → Manifold.FlatTorus 3) (w : ℍ[ℝ]) (u : ℝ → ℍ[ℝ])
    (hu : IsTransport torusModel A c u) (hw : u (2 * Real.pi) = w)
    (huniq : ∀ v, IsTransport torusModel A c v → v (2 * Real.pi) = w) :
    holonomy torusModel A c = w := by
  have h : ∃! y, ∃ v, IsTransport torusModel A c v ∧ v (2 * Real.pi) = y :=
    ⟨w, ⟨u, hu, hw⟩, fun y ⟨v, hv, hy⟩ => hy ▸ huniq v hv⟩
  rw [holonomy, dif_pos h]
  obtain ⟨v, hv, hy⟩ := h.choose_spec.1
  exact hy ▸ huniq v hv

/-- The loop round the first circle of the torus, run once in the time `2π`. -/
def axisLoop (τ : ℝ) : Manifold.FlatTorus 3 :=
  proj ((τ / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

theorem alongCurve_axisLoop (v : Fin 3 → ℍ[ℝ]) (τ : ℝ) :
    alongCurve torusModel (constForm v) axisLoop τ = (1 / (2 * Real.pi)) • v 0 := by
  have hp : MDifferentiableAt (𝓡 3) (𝓡 3) proj
      ((τ / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    ((Manifold.FlatTorus.contMDiff_proj 1) _).mdifferentiableAt one_ne_zero
  have hline : HasDerivAt
      (fun s : ℝ => (s / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((1 / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) τ :=
    ((hasDerivAt_id τ).div_const _).smul_const _
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) axisLoop τ (1 : ℝ) =
      ((1 / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) := by
    have h1 := mfderiv_comp τ hp hline.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
    refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
    change fderiv ℝ _ τ (1 : ℝ) = _
    exact (congrFun (congrArg DFunLike.coe hline.hasFDerivAt.fderiv) (1 : ℝ)).trans
      (one_smul ℝ _)
  have hc : ∀ a, torusModel.isFrame.coeff a (axisLoop τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) axisLoop τ (1 : ℝ)) =
      (1 / (2 * Real.pi)) * if a = 0 then 1 else 0 := by
    intro a
    rw [hm]
    change torusModel.isFrame.coeff a (axisLoop τ)
      ((1 / (2 * Real.pi)) • torusModel.toFun 0 (axisLoop τ)) = _
    rw [map_smul, smul_eq_mul, IsLocalFrameOn.coeff, dif_pos (Set.mem_univ _),
      ← IsLocalFrameOn.toBasisAt_coe torusModel.isFrame (Set.mem_univ _) 0,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    congr 1
    simp [eq_comm]
  simp [alongCurve, hc, constForm]

/-- The holonomy of `(π i, 0, 0)` round the first circle is `exp (-π i) = -1`. -/
theorem holonomy_axisLoop :
    holonomy torusModel (constForm ![Real.pi • qi, 0, 0]) axisLoop = -1 := by
  let u : ℝ → ℍ[ℝ] := fun τ => Real.cos (τ / 2) • (1 : ℍ[ℝ]) - Real.sin (τ / 2) • qi
  have hsq : qi * qi = -1 := by ext <;> simp
  have hd : ∀ τ, HasDerivAt u (-((1 / 2 : ℝ) • qi) * u τ) τ := by
    intro τ
    have h1 := (((Real.hasDerivAt_cos (τ / 2)).comp τ ((hasDerivAt_id τ).div_const 2)).smul_const
      (1 : ℍ[ℝ])).sub (((Real.hasDerivAt_sin (τ / 2)).comp τ
        ((hasDerivAt_id τ).div_const 2)).smul_const qi)
    refine h1.congr_deriv ?_
    simp [u, mul_sub, hsq, smul_smul]
    module
  have hlin : ∀ τ : ℝ, alongCurve torusModel (constForm ![Real.pi • qi, 0, 0]) axisLoop τ =
      (1 / 2 : ℝ) • qi := fun τ => by
    rw [alongCurve_axisLoop]
    simp only [Matrix.cons_val_zero, smul_smul]
    congr 1
    field_simp
  have hu : IsTransport torusModel (constForm ![Real.pi • qi, 0, 0]) axisLoop u :=
    ⟨by simp [u], fun τ _ => by rw [hlin]; exact (hd τ).hasDerivWithinAt⟩
  refine holonomy_eq_of_transport _ _ _ u hu ?_ fun v hv => ?_
  · simp [u]
  · let Q : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ] (-((1 / 2 : ℝ) • qi))
    have heq : Set.EqOn v u (Set.Icc 0 (2 * Real.pi)) := by
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ y => Q y) (K := ‖Q‖₊)
        (s := fun _ => Set.univ) (fun _ _ => Q.lipschitz.lipschitzOnWith) ?_ ?_
        (fun _ _ => Set.mem_univ _) ?_ ?_ (fun _ _ => Set.mem_univ _) ?_
      · exact fun τ hτ => (hv.2 τ hτ).continuousWithinAt
      · intro τ hτ
        have h := hv.2 τ (Set.Ico_subset_Icc_self hτ)
        rw [hlin] at h
        exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ)
      · exact fun τ hτ => (hu.2 τ hτ).continuousWithinAt
      · intro τ hτ
        exact (hd τ).hasDerivWithinAt
      · rw [hv.1, hu.1]
    rw [heq ⟨by positivity, le_rfl⟩]
    simp [u]

/-! ### The source's connections and gauge group -/

section Source

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- An imaginary quaternion lies in the Lie algebra of the unit quaternions. -/
theorem mem_lieAlgebra_unitSphere {p : ℍ[ℝ]} (hp : p.re = 0) :
    p ∈ Gauge.lieAlgebra (Submonoid.unitSphere ℍ[ℝ]) := fun t => by
  change NormedSpace.exp (t • p) ∈ Metric.sphere (0 : ℍ[ℝ]) 1
  rw [mem_sphere_zero_iff_norm, Quaternion.norm_exp]
  simp [hp]

/-- **The connections of the trivial `SU(2)` bundle.**  The forms with `IsConnection` are exactly
the components in the frame of the smooth 1-forms with values in the Lie algebra of the unit
quaternions, and these components determine the form. -/
theorem isConnection_iff_exists_components (A : Form M) :
    IsConnection A ↔
      ∃ A' : Gauge.Connection (𝓡 3) M (Submonoid.unitSphere ℍ[ℝ]), components e A' = A := by
  constructor
  · intro hA
    obtain ⟨η, hη, hval, hv⟩ :=
      Manifold.exists_isSmoothForm_apply_frame e.isFrame fun a => (hA a).1
    refine ⟨⟨η, hη, fun x v => mem_lieAlgebra_unitSphere ?_⟩, funext fun a => funext fun x => hval x a⟩
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, hv]
    simp [Fin.sum_univ_three, (hA _).2 x]
  · rintro ⟨A', rfl⟩ a
    exact ⟨A'.smooth'.contMDiff_apply_vectorField (contMDiffOn_univ.1 (e.isFrame.contMDiffOn a)),
      re_components e A' a⟩

/-- The components in a frame determine a connection. -/
theorem components_injective {G : Submonoid ℍ[ℝ]} :
    Function.Injective (components e (G := G) : Gauge.Connection (𝓡 3) M G → Form M) := by
  intro A A' h
  have hx : A.toFun = A'.toFun := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl]
    have hl : valueMap A x = valueMap A' x :=
      (e.isFrame.toBasisAt (Set.mem_univ x)).ext fun a => by
        rw [IsLocalFrameOn.toBasisAt_coe]
        exact congrFun (congrFun h a) x
    exact LinearMap.congr_fun hl (v 0)
  cases A
  cases A'
  congr

/-- **The gauge group of the trivial bundle.**  It consists of the gauge transformations of
`Gauge` for the unit quaternions. -/
theorem gaugeGroup_eq_range :
    gaugeGroup M =
      Set.range fun g : Gauge.GaugeTransformation (𝓡 3) M (Submonoid.unitSphere ℍ[ℝ]) => g.toFun := by
  have hmem : ∀ q : ℍ[ℝ], q ∈ Submonoid.unitSphere ℍ[ℝ] ↔ ‖q‖ = 1 := fun q => by
    change q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 ↔ ‖q‖ = 1
    rw [mem_sphere_zero_iff_norm]
  ext g
  refine ⟨fun h => ?_, ?_⟩
  · have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using h.2 x
    exact ⟨⟨g, h.1, fun x => (hmem _).2 (h.2 x), fun x => isUnit_iff_ne_zero.2 (hne x),
      fun x => (hmem _).2 (by rw [Ring.inverse_eq_inv, norm_inv, h.2, inv_one])⟩, rfl⟩
  · rintro ⟨g', rfl⟩
    exact ⟨g'.smooth', fun x => (hmem _).1 (g'.mem' x)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The gauge transformations form a group under pointwise multiplication. -/
theorem gaugeGroup_group :
    (1 : M → ℍ[ℝ]) ∈ gaugeGroup M ∧
      (∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, g * h ∈ gaugeGroup M) ∧
      ∀ g ∈ gaugeGroup M, g⁻¹ ∈ gaugeGroup M ∧ g * g⁻¹ = 1 := by
  refine ⟨⟨contMDiff_const, fun _ => norm_one⟩, fun g hg h hh =>
    ⟨Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg.1 hh.1, fun x => by
    simp [hg.2, hh.2]⟩, fun g hg => ?_⟩
  have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg.2 x
  let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun c q => Quaternion.star_smul c q }
  have hstar : g⁻¹ = fun x => L (g x) :=
    funext fun x => by simp [L, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hg.2 x]
  refine ⟨⟨?_, fun x => by simp [hg.2]⟩, funext fun x => by simp [hne x]⟩
  rw [hstar]
  exact L.contMDiff.comp hg.1

/-- The imaginary part, as a linear map. -/
def imMap : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q - q.re • 1
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun c q => by simp [smul_sub, smul_smul] }

theorem imMap_apply (q : ℍ[ℝ]) : imMap q = q - q.re • 1 := rfl

/-- A function with vanishing derivatives along a frame of a connected manifold is constant. -/
theorem eq_of_deriv_eq_zero [PreconnectedSpace M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} (hf : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x)
    (h : ∀ a x, Manifold.frameDeriv e.toFun a f x = 0) (x y : M) : f x = f y := by
  refine Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected (I := 𝓡 3) isOpen_univ
    isPreconnected_univ (fun z _ => hf z) (fun z _ => ?_) (Set.mem_univ x) (Set.mem_univ y)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← (e.isFrame.toBasisAt (Set.mem_univ z)).sum_repr v, map_sum]
  refine (Finset.sum_eq_zero fun a _ => ?_).trans rfl
  rw [map_smul, IsLocalFrameOn.toBasisAt_coe]
  change (_ : ℝ) • (Manifold.frameDeriv e.toFun a f z : V) = (0 : V)
  rw [h a z]
  exact smul_zero _

/-- For connected `M` a connection is irreducible exactly when `H⁰` of `d_A` vanishes: no function
with imaginary values other than zero is covariantly constant. -/
theorem isIrreducible_iff_covDeriv [PreconnectedSpace M] (A : Form M) (hA : IsConnection A) :
    IsIrreducible e A ↔ ∀ γ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ → (∀ x, (γ x).re = 0) →
      covDeriv e A γ = 0 → γ = 0 := by
  constructor
  · intro h γ hγ him hzero
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
    have hd : ∀ a x, e.deriv a γ x = γ x * A a x - A a x * γ x := fun a x => by
      have := congrFun (congrFun hzero a) x
      simp only [covDeriv, Pi.zero_apply, lie_quaternion] at this
      rw [← neg_sub (A a x * γ x)]
      exact eq_neg_of_add_eq_zero_left this
    have hc : ∀ x, ⟪γ x, γ x⟫ = ⟪γ x₀, γ x₀⟫ := fun x => by
      refine eq_of_deriv_eq_zero e (f := fun y => ⟪γ y, γ y⟫) (fun z =>
        ((Manifold.contMDiff_bilin (innerSL ℝ) hγ hγ) z).mdifferentiableAt (by simp))
        (fun a z => ?_) x x₀
      have hb := Manifold.frameDeriv_fun_bilin e.toFun a (innerSL ℝ)
        (hγ.mdifferentiableAt (x := z) (by simp)) (hγ.mdifferentiableAt (x := z) (by simp))
      refine hb.trans ?_
      change ⟪e.deriv a γ z, γ z⟫ + ⟪γ z, e.deriv a γ z⟫ = 0
      rw [hd]
      simp [Quaternion.inner_def, (hA a).2 z]
      ring
    have hn : ∀ x, ‖γ x‖ = ‖γ x₀‖ := fun x => by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hc]
    let g : M → ℍ[ℝ] := fun x => ‖γ x₀‖⁻¹ • γ x
    have hg : g ∈ gaugeGroup M :=
      ⟨(‖γ x₀‖⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hγ, fun x => by
      have : ‖γ x₀‖ ≠ 0 := norm_ne_zero_iff.2 hx₀
      simp [g, norm_smul, hn x, this]⟩
    have hfix : gaugeTransform e g A = A := funext fun a => funext fun x => by
      have hg0 : g x ≠ 0 := fun h0 => by simpa [h0] using hg.2 x
      have hdg : e.deriv a g x = g x * A a x - A a x * g x := by
        refine (Manifold.frameDeriv_clm_apply e.toFun a (‖γ x₀‖⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ])
          (hγ.mdifferentiableAt (x := x) (by simp))).trans ?_
        change ‖γ x₀‖⁻¹ • e.deriv a γ x = _
        rw [hd]
        simp [g, smul_sub]
      rw [gaugeTransform, hdg, mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul]
      abel
    rcases h g hg hfix with h1 | h1 <;>
      simpa [g, him] using congrArg QuaternionAlgebra.re (congrFun h1 x₀)
  · intro h g hg hfix
    have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg.2 x
    have hd : ∀ a x, e.deriv a g x = g x * A a x - A a x * g x := fun a x => by
      have h1 := congrArg (g x * ·) (congrFun (congrFun hfix a) x)
      simp only [gaugeTransform, mul_add, ← mul_assoc, mul_inv_cancel₀ (hne x), one_mul] at h1
      exact eq_sub_of_add_eq' h1
    let γ : M → ℍ[ℝ] := fun x => imMap (g x)
    have hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ := imMap.contMDiff.comp hg.1
    have h0 : γ = 0 := h γ hγ (fun x => by simp [γ, imMap_apply]) <| funext fun a => funext fun x => by
      have hdγ : e.deriv a γ x = imMap (g x * A a x - A a x * g x) := by
        rw [← hd]
        exact Manifold.frameDeriv_clm_apply e.toFun a imMap (hg.1.mdifferentiableAt (by simp))
      rw [covDeriv, hdγ]
      simp only [γ, imMap_apply, lie_quaternion, Pi.zero_apply]
      ext <;> simp [(hA a).2 x] <;> ring
    have hreal : ∀ x, g x = (g x).re • 1 := fun x =>
      sub_eq_zero.1 ((imMap_apply _).symm.trans (congrFun h0 x))
    have hdz : ∀ a x, e.deriv a g x = 0 := fun a x => by
      rw [hd, hreal x]
      simp
    have hconst := eq_of_deriv_eq_zero e (fun x => hg.1.mdifferentiableAt (by simp)) hdz
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact Or.inl (funext fun x => (hM.false x).elim)
    have hn := hg.2 x₀
    rw [hreal x₀, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at hn
    rcases (abs_eq zero_le_one).1 hn with h1 | h1
    · exact Or.inl (funext fun x => by rw [hconst x x₀, hreal x₀, h1, one_smul]; rfl)
    · exact Or.inr (funext fun x => by rw [hconst x x₀, hreal x₀, h1, neg_one_smul]; rfl)

/-- Without connectedness the default applies: on a manifold that is not connected no connection
is irreducible, the locally constant signs fixing every one. -/
theorem not_isIrreducible_of_not_preconnected (hM : ¬ PreconnectedSpace M) (A : Form M) :
    ¬ IsIrreducible e A := by
  classical
  intro h
  have hM' : ¬ ∀ s : Set M, IsClopen s → s = ∅ ∨ s = Set.univ :=
    fun hs => hM (preconnectedSpace_iff_clopen.2 hs)
  push Not at hM'
  obtain ⟨s, hs, ⟨y, hy⟩, hne⟩ := hM'
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem s).1 hne
  let g : M → ℍ[ℝ] := fun x => if x ∈ s then 1 else -1
  have hloc : ∀ x, g =ᶠ[nhds x] fun _ => g x := fun x => by
    by_cases hx : x ∈ s
    · filter_upwards [hs.2.mem_nhds hx] with w hw
      simp [g, hx, hw]
    · filter_upwards [hs.1.isOpen_compl.mem_nhds hx] with w hw
      simp [g, hx, show w ∉ s from hw]
  have hd : ∀ a x, e.deriv a g x = 0 := fun a x => by
    change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x (e.toFun a x) = 0
    rw [(hloc x).mfderiv_eq, mfderiv_const]
    rfl
  have hg : g ∈ gaugeGroup M := by
    refine ⟨fun x => contMDiffAt_const.congr_of_eventuallyEq (hloc x), fun x => ?_⟩
    by_cases hx : x ∈ s <;> simp [g, hx]
  have hfix : gaugeTransform e g A = A := funext fun a => funext fun x => by
    by_cases hx : x ∈ s <;> simp [gaugeTransform, hd, g, hx]
  rcases h g hg hfix with e' | e'
  · have := congrArg QuaternionAlgebra.re (congrFun e' z)
    simp [g, hz] at this
    linarith
  · have := congrArg QuaternionAlgebra.re (congrFun e' y)
    simp [g, hy] at this
    linarith

/-- **Formal self-adjointness.**  On a closed manifold the extended Hessian at a connection is
symmetric on smooth pairs for the volume of the frame; this fixes the divergence term. -/
theorem extendedHessian_selfAdjoint [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (A : Form M) (hA : IsConnection A) (u u' : Pair M)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a))
    (hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u'.1)
    (hb' : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u'.2 a)) :
    ∫ x, (⟪(extendedHessian e A u).1 x, u'.1 x⟫ +
          ∑ a, ⟪(extendedHessian e A u).2 a x, u'.2 a x⟫) ∂Manifold.frameVolume e.toFun =
      ∫ x, (⟪u.1 x, (extendedHessian e A u').1 x⟫ +
          ∑ a, ⟪u.2 a x, (extendedHessian e A u').2 a x⟫) ∂Manifold.frameVolume e.toFun :=
  integral_inner_extendedHessian e A hA u u' hu hb hu' hb'

/-- For a connection and a continuously differentiable curve there is exactly one parallel
transport to the time `2π`, so the default of the holonomy is not taken. -/
theorem holonomy_spec (A : Form M) (hA : IsConnection A) (c : ℝ → M)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) :
    ∃ u, IsTransport e A c u ∧ u (2 * Real.pi) = holonomy e A c := by
  have hA' : ∀ a, Continuous (A a) := fun a => (hA a).1.continuous
  obtain ⟨w, ⟨u, hu, -⟩, -⟩ := existsUnique_holonomy e hA' hc
  exact ⟨u, hu, (holonomy_eq_of_isTransport e hA' hc hu).symm⟩

/-- The holonomy of a connection is a unit quaternion. -/
theorem norm_holonomy (A : Form M) (hA : IsConnection A) (c : ℝ → M)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) : ‖holonomy e A c‖ = 1 := by
  obtain ⟨u, hu, hw⟩ := holonomy_spec e A hA c hc
  rw [← hw]
  have hre : ∀ τ, (alongCurve e A c τ).re = 0 := fun τ => by
    simp [alongCurve, Fin.sum_univ_three, (hA _).2]
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (fun t => ⟪u t, u t⟫) 0 (Set.Icc 0 (2 * Real.pi)) τ := fun τ hτ => by
    refine ((hu.2 τ hτ).inner ℝ (hu.2 τ hτ)).congr_deriv ?_
    simp [Quaternion.inner_def, hre τ]
    ring
  have h := constant_of_has_deriv_right_zero (f := fun t => ⟪u t, u t⟫)
    (fun τ hτ => (hd τ hτ).continuousWithinAt)
    (fun τ hτ => (hd τ (Set.Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) (2 * Real.pi) ⟨by positivity, le_rfl⟩
  simp only [hu.1, real_inner_self_eq_norm_sq, norm_one] at h
  nlinarith [norm_nonneg (u (2 * Real.pi))]

/-- **Gauge covariance.**  Round a closed curve the holonomy of `g · A` is
`g (c 0)⁻¹ hol g (c 0)`, so only the conjugacy class is gauge invariant. -/
theorem holonomy_gauge (A : Form M) (hA : IsConnection A) (c : ℝ → M)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (hclosed : c (2 * Real.pi) = c 0) (g : M → ℍ[ℝ])
    (hg : g ∈ gaugeGroup M) :
    holonomy e (gaugeTransform e g A) c = (g (c 0))⁻¹ * holonomy e A c * g (c 0) :=
  holonomy_gaugeTransform e (fun a => (hA a).1.continuous) hc hclosed hg.1 fun x h0 => by
    simpa [h0] using hg.2 x

end Source

/-- The loop round the first circle is smooth. -/
theorem contMDiff_axisLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 axisLoop := by
  refine (Manifold.FlatTorus.contMDiff_proj 1).comp ?_
  exact ((contDiff_id.div_const (2 * Real.pi)).smul contDiff_const).contMDiff

/-- The holonomy of `(π i / 2, 0, 0)` round the first circle is `exp (-π i / 2) = -i`, not
`i`. -/
theorem holonomy_quarterLoop :
    holonomy torusModel (constForm ![(Real.pi / 2) • qi, 0, 0]) axisLoop = -qi := by
  let u : ℝ → ℍ[ℝ] := fun τ => Real.cos (τ / 4) • (1 : ℍ[ℝ]) - Real.sin (τ / 4) • qi
  have hsq : qi * qi = -1 := by ext <;> simp
  have hlin : ∀ τ : ℝ, alongCurve torusModel (constForm ![(Real.pi / 2) • qi, 0, 0]) axisLoop τ =
      (1 / 4 : ℝ) • qi := fun τ => by
    rw [alongCurve_axisLoop]
    simp only [Matrix.cons_val_zero, smul_smul]
    congr 1
    field_simp
    ring
  have hu : IsTransport torusModel (constForm ![(Real.pi / 2) • qi, 0, 0]) axisLoop u := by
    refine ⟨by simp [u], fun τ _ => ?_⟩
    rw [hlin]
    have h1 := (((Real.hasDerivAt_cos (τ / 4)).comp τ ((hasDerivAt_id τ).div_const 4)).smul_const
      (1 : ℍ[ℝ])).sub (((Real.hasDerivAt_sin (τ / 4)).comp τ
        ((hasDerivAt_id τ).div_const 4)).smul_const qi)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    simp [u, mul_sub, hsq, smul_smul]
    module
  refine (holonomy_eq_of_isTransport torusModel (A := constForm ![(Real.pi / 2) • qi, 0, 0])
    (fun a => continuous_const) contMDiff_axisLoop hu).trans ?_
  simp [u, show 2 * Real.pi / 4 = Real.pi / 2 by ring]

/-- Forms over no points are all equal. -/
theorem subsingleton_form_empty : Subsingleton (Closed.Form PEmpty.{1}) := inferInstance

/-- Pairs over no points are all equal. -/
theorem subsingleton_pair_empty : Subsingleton (Closed.Pair PEmpty.{1}) := inferInstance

end

end InstantonFloer.Closed
