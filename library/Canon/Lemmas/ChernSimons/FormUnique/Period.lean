/-
The periods of the Chern–Weil forms of a bundle twisted by a loop.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.CircleLevel.TorusPeriod
import Canon.Lemmas.ChernSimons.FormUnique.Loop
import Canon.Lemmas.ChernSimons.Universal.Descent

/-!
# Periods over the four-torus

A bundle over the four-torus with a connection that along a section over the covering space is
`-(x₀ dx₁ + x₂ dx₃)` times the velocity `u` of a loop has the Chern–Weil form `2 ⟨u, u⟩` times the
volume form, whose period is not zero.  Hence two forms of one level agree on `(u, u)`.

## Main results

* `ChernSimons.FormUnique.apply_velocity_eq`: two forms of one level agree on the velocity.
-/

open Set Manifold MulOpposite Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.FormUnique

open CircleLevel.TorusBundle (Space twistAngle)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (σ : Loop I G)

/-- The connection of the loop along the section. -/
def lineForm (x : Space) : TangentSpace (𝓡 4) x →L[ℝ] GroupLieAlgebra I G :=
  show Space →L[ℝ] E from -(((x 0 • EuclideanSpace.proj (1 : Fin 4) +
    x 2 • EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ)).smulRight
      (show E from σ.velocity))

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The connection along the section is the twist times the velocity. -/
theorem lineForm_apply (x w : Space) :
    lineForm σ x w = -twistAngle x w • σ.velocity := by
  show (-(((x 0 • EuclideanSpace.proj (1 : Fin 4) +
    x 2 • EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ)).smulRight
      (show E from σ.velocity))) w = (-twistAngle x w) • (show E from σ.velocity)
  rw [neg_apply, ContinuousLinearMap.smulRight_apply, ← neg_smul]
  rfl

/-- The area of two vectors in the two planes of the twist. -/
def twistArea (v w : Space) : ℝ :=
  twistAngle v w - twistAngle w v

/-- The curvature of the connection along the section. -/
theorem curvatureForm_lineForm (x v w : Space) :
    LieGroup.curvatureForm I (𝓡 4) (lineForm σ) x v w = -twistArea v w • σ.velocity := by
  have hc : LieGroup.formInChart I (𝓡 4) (lineForm σ) x = fun y =>
      ContinuousAlternatingMap.ofSubsingleton ℝ Space E (0 : Fin 1)
        (show Space →L[ℝ] E from lineForm σ y) := by
    funext y
    refine ContinuousAlternatingMap.ext fun u => ?_
    simp only [LieGroup.formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    have key : ∀ c : Space → Space, c = id →
        ((lineForm σ (c y) : Space →L[ℝ] E) ∘L
          (mfderiv (𝓡 4) (𝓡 4) c y : Space →L[ℝ] Space)) (u 0) =
          (lineForm σ y : Space →L[ℝ] E) (u 0) := by
      rintro c rfl
      rw [mfderiv_id]
      rfl
    exact key _ (by funext z; simp [chartAt_self_eq])
  let L : Space →L[ℝ] Space [⋀^Fin 1]→L[ℝ] E :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space) (F := E)
      (0 : Fin 1)).toContinuousLinearEquiv : _ →L[ℝ] _).comp
      (-((ContinuousLinearMap.smulRightL ℝ Space E).flip (show E from σ.velocity)).comp
        ((EuclideanSpace.proj (0 : Fin 4) : Space →L[ℝ] ℝ).smulRight
            (EuclideanSpace.proj (1 : Fin 4) : Space →L[ℝ] ℝ) +
          (EuclideanSpace.proj (2 : Fin 4) : Space →L[ℝ] ℝ).smulRight
            (EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ)))
  have hL : LieGroup.formInChart I (𝓡 4) (lineForm σ) x = L := hc.trans (funext fun y => rfl)
  show @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I (𝓡 4) (lineForm σ) x)
    (range (𝓡 4)) (extChartAt (𝓡 4) x x) ![v, w]) + ⁅lineForm σ x v, lineForm σ x w⁆ = _
  rw [lineForm_apply, lineForm_apply, smul_lie, lie_smul, lie_self, smul_zero, smul_zero,
    add_zero, hL]
  simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]
  rw [Manifold.extDerivWithin_apply_pair, fderivWithin_univ, L.fderiv]
  show (show E from lineForm σ v w) - (show E from lineForm σ w v) = _
  rw [lineForm_apply, lineForm_apply, twistArea]
  show -twistAngle v w • (show E from σ.velocity) - -twistAngle w v • (show E from σ.velocity) =
    -(twistAngle v w - twistAngle w v) • (show E from σ.velocity)
  module

/-- The Chern–Weil form of the connection along the section. -/
theorem chernWeilForm_lineForm (pol : LieGroup.InvariantQuadraticForm I G) (x : Space)
    (v : Fin 4 → Space) :
    LieGroup.invariantForms.chernWeilForm I (𝓡 4) pol (lineForm σ) x v =
      pol.1 ![σ.velocity, σ.velocity] * (2 * (Matrix.of fun i j => v j i).det) := by
  have hm : ∀ a b : ℝ, pol.1 ![a • σ.velocity, b • σ.velocity] =
      a * b * pol.1 ![σ.velocity, σ.velocity] := fun a b => by
    rw [show (![a • σ.velocity, b • σ.velocity] : Fin 2 → GroupLieAlgebra I G) =
      fun i => (![a, b] : Fin 2 → ℝ) i • (![σ.velocity, σ.velocity] : Fin 2 → _) i from
        funext fun i => by fin_cases i <;> rfl, MultilinearMap.map_smul_univ, Fin.prod_univ_two]
    simp
  refine (LieGroup.chernWeilForm_apply_four pol (lineForm σ) x v).trans ?_
  simp only [curvatureForm_lineForm, hm, twistArea, twistAngle]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Matrix.det_unique]
  ring

variable {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G (FlatTorus 4)} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 4) I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {s : Space → P.E}

/-- The form on the torus is twice the value at the velocity times the volume form. -/
theorem pullback_velocity_smul (hΘ : P.IsConnection I IP hP Θ)
    (hs : ContMDiff (𝓡 4) IP ∞ s) (hproj : ∀ x, P.proj (s x) = FlatTorus.proj x)
    (hline : ∀ x w, Θ (s x) (mfderiv (𝓡 4) IP s x w) = -twistAngle x w • σ.velocity)
    (pol : LieGroup.InvariantQuadraticForm I G) :
    Manifold.pullback IP (𝓡 4) P.proj
        (pol.1 ![σ.velocity, σ.velocity] • CircleLevel.TorusBundle.squareForm) =
      LieGroup.invariantForms.chernWeilForm I IP pol Θ := by
  obtain ⟨Ω, -, hΩ⟩ := hΘ.exists_baseForm pol
  suffices Ω = pol.1 ![σ.velocity, σ.velocity] • CircleLevel.TorusBundle.squareForm from this ▸ hΩ
  have hline' : (fun x => Θ (s x) ∘L mfderiv (𝓡 4) IP s x) = lineForm σ := funext fun x =>
    ContinuousLinearMap.ext fun w => (hline x w).trans (lineForm_apply σ x w).symm
  funext b
  obtain ⟨x, rfl⟩ : ∃ x, FlatTorus.proj x = b := ⟨FlatTorus.lift b, FlatTorus.proj_lift b⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hn := congrFun (LieGroup.chernWeilForm_comp_mfderiv hs pol (Θ := Θ)
    (fun p => LieGroup.differentiableWithinAt_formInChart hΘ.contMDiff p)) x
  rw [hline'] at hn
  have hv : LieGroup.invariantForms.chernWeilForm I (𝓡 4) pol (lineForm σ) x v =
      Manifold.pullback IP (𝓡 4) P.proj Ω (s x) (fun i => mfderiv (𝓡 4) IP s x (v i)) := by
    rw [hΩ]
    exact congrArg (fun η : Space [⋀^Fin 4]→L[ℝ] ℝ => η v) hn
  have hd : ∀ w, mfderiv IP (𝓡 4) P.proj (s x) (mfderiv (𝓡 4) IP s x w) = w := fun w => by
    refine (mfderiv_comp_apply x (hP.contMDiff_proj.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)) w).symm.trans ?_
    rw [show P.proj ∘ s = FlatTorus.proj from funext hproj, FlatTorus.mfderiv_proj]
    rfl
  have key : ∀ b, b = FlatTorus.proj x → Ω b v = Ω (FlatTorus.proj x) v := by
    rintro b rfl
    rfl
  refine (key _ (hproj x)).symm.trans ?_
  refine ((Manifold.pullback_apply P.proj Ω (s x) _).trans
    (congrArg (Ω (P.proj (s x))) (funext fun i => hd (v i)))).symm.trans ?_
  refine hv.symm.trans ((chernWeilForm_lineForm σ pol x v).trans ?_)
  exact congrArg (pol.1 ![σ.velocity, σ.velocity] * ·)
    (CircleLevel.TorusBundle.squareForm_apply (FlatTorus.proj x) v).symm

variable [IsTopologicalGroup G] {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
  [MulAction G EG] {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  {p q : LieGroup.InvariantQuadraticForm I G}

/-- **Two forms of one level agree on the velocity** of a loop that twists a bundle over the
four-torus. -/
theorem apply_velocity_eq (hp : IsFormOfLevel I G ξ lam p) (hq : IsFormOfLevel I G ξ lam q)
    (hpr : letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle G P.proj)
    (hΘ : P.IsConnection I IP hP Θ) (hs : ContMDiff (𝓡 4) IP ∞ s)
    (hproj : ∀ x, P.proj (s x) = FlatTorus.proj x)
    (hline : ∀ x w, Θ (s x) (mfderiv (𝓡 4) IP s x w) = -twistAngle x w • σ.velocity) :
    p.1 ![σ.velocity, σ.velocity] = q.1 ![σ.velocity, σ.velocity] := by
  let _ : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
  obtain ⟨γ, hγ⟩ := hp.1.exists_isClassifyingMap hpr
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ lam
  have hz : IsFundamentalCycle (FlatTorus.orientation 4)
      (toSingularChain 4 CircleLevel.TorusBundle.cubeChain) := by
    rw [CircleLevel.TorusBundle.toSingularChain_cubeChain]
    exact FlatTorus.isFundamentalCycle_cubeCycle 3
  have h1 := hp.2 (FlatTorus 4) (FlatTorus.orientation 4) IP P hP Θ hΘ _
    (pullback_velocity_smul σ hΘ hs hproj hline p) γ hγ _ hz α hα
  have h2 := hq.2 (FlatTorus 4) (FlatTorus.orientation 4) IP P hP Θ hΘ _
    (pullback_velocity_smul σ hΘ hs hproj hline q) γ hγ _ hz α hα
  have h := h1.trans h2.symm
  rw [chainIntegral_const_smul, chainIntegral_const_smul] at h
  exact mul_right_cancel₀ CircleLevel.TorusBundle.chainIntegral_cubeChain_ne_zero h

end ChernSimons.FormUnique
