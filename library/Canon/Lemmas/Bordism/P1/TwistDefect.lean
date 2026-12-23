/-
The Hirzebruch defect of a twisted framing.
-/
import Canon.Lemmas.Bordism.P1.Framing
import Canon.Lemmas.Bordism.P1.TwistIntegral
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe

/-!
# The Hirzebruch defect of a twisted framing

Let `τ` be a smooth framing of a closed oriented three-manifold `M` and `g` a smooth map from `M` to
the automorphisms of `ℂ³`.  The Hirzebruch defect of the p₁-structure `g τ` is the Pontryagin number
of `τ` plus `1 / 24π²` times the integral of `Re tr (a ∧ a ∧ a)`, `a = g⁻¹ dg`.

## Main results

* `BordismB.isHirzebruchDefect_twist`: the formula.
* `BordismB.isHirzebruchDefect_ofFraming`: the defect of a framing is its Pontryagin number.
* `BordismB.isHirzebruchDefect_twist_ofFraming`: the formula for a family of matrices.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {g : M → ComplexEnd 3}

/-- A smooth coframe is smooth on the tangent bundle. -/
theorem contMDiffAt_coframe_bundle {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] P} {q : TangentBundle (𝓡 3) M}
    (h : IsSmoothCoframeAt (𝓡 3) Φ q.proj) :
    ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, P) ∞
      (fun v : TangentBundle (𝓡 3) M => Φ v.proj v.2) q := by
  have h1 : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun v : TangentBundle (𝓡 3) M => tangentCoordChange (𝓡 3) v.proj q.proj v.proj v.2) q :=
    contMDiffAt_snd.comp q ((trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3))
      q.proj).contMDiffOn.contMDiffAt ((trivializationAt (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3)) q.proj).open_source.mem_nhds
          FiberBundle.mem_trivializationAt_proj_source))
  have h2 := (h.comp q (Bundle.contMDiff_proj (TangentSpace (𝓡 3)) q)).clm_apply h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [((Bundle.contMDiff_proj (n := ∞) (IB := 𝓡 3)
    (TangentSpace (𝓡 3) : M → Type _)).continuous.continuousAt (x := q)).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) q.proj)] with v hv
  refine congrArg (Φ v.proj) (Eq.symm ?_)
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source v.proj, hv⟩,
    mem_extChartAt_source v.proj⟩).trans (tangentCoordChange_self (mem_extChartAt_source v.proj))

/-- The complexification of a vector, as a linear map. -/
def complexIncl : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i)

/-- The p₁-structure of a smooth frame, changed by a smooth map, is smooth. -/
theorem isSmoothP1_twist
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g)
    {β : P1Lift o 0} (hβ : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)),
      β.toFun x (0, τ x v) = g x fun i => (v i : ℂ)) : IsSmoothP1 β := by
  intro q
  have h := ((hg.contMDiffAt (x := q.proj)).comp q
    (Bundle.contMDiff_proj (TangentSpace (𝓡 3)) q)).clm_apply
      (complexIncl.contMDiff.contMDiffAt.comp q
        (contMDiffAt_coframe_bundle (isSmoothCoframeAt_framingCoframe hτ q.proj)))
  refine h.congr_of_eventuallyEq (.of_forall fun v => ?_)
  have e : v.2 = τ v.proj (framingCoframe τ v.proj v.2) := ((τ v.proj).apply_symm_apply v.2).symm
  exact (congrArg (fun w => β.toFun v.proj (0, w)) e).trans (hβ v.proj _)

/-- **The Hirzebruch defect of a twisted framing.** -/
theorem isHirzebruchDefect_twist [T2Space M] [CompactSpace M] {p : ℝ}
    (hp : IsFramingNumber o τ p) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g)
    (hgu : ∀ x, IsUnit (g x)) (hgc : ∀ x, Commute (mulI 3) (g x))
    {β : P1Lift o 0} (hβ : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)),
      β.toFun x (0, τ x v) = g x fun i => (v i : ℂ)) :
    IsHirzebruchDefect β
      (p + 1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeForm g)) := by
  obtain ⟨-, hτ, W, s, cov, hs, hcov, ⟨δ, hδ, hpar⟩, rfl⟩ := hp
  refine ⟨β, W, s, addBilinear cov (twistField W τ g Complex.reCLM δ),
    twistField W τ g Complex.imCLM δ, P1Lift.homotopic_equivalence.refl β,
    isSmoothP1_twist hτ hg hβ, hs, contMDiff_twistConnection hcov hτ hg hgu hδ,
    isSmoothBilinear_twistField W hτ hg hgu _ hδ,
    isParallelP1_twist W hτ hg hgu hgc hδ hpar hβ, ?_⟩
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  refine Eq.trans ?_ (congrArg (· - 3 * (s : ℝ))
    (integral_complexPontryaginForm_twist hcov hτ hg hgu hgc hδ hpar).symm)
  ring

/-- The defect of the p₁-structure of a framing is the Pontryagin number of the framing. -/
theorem isHirzebruchDefect_ofFraming [T2Space M] [CompactSpace M] {p : ℝ}
    (hp : IsFramingNumber o τ p) : IsHirzebruchDefect (P1Lift.ofFraming hp.1) p := by
  have h := isHirzebruchDefect_twist hp (g := fun _ => 1) contMDiff_const (fun _ => isUnit_one)
    (fun _ => Commute.one_right _) (β := P1Lift.ofFraming hp.1) fun x v => funext fun i =>
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w i : ℂ)) ((τ x).symm_apply_apply v)
  have h0 : Manifold.integral (𝓡 3) o (cubeForm fun _ : M => (1 : ComplexEnd 3)) = 0 := by
    rw [show cubeForm (fun _ : M => (1 : ComplexEnd 3)) = fun _ => 0 from
      funext fun x => cubeForm_eventually_const (.of_forall fun _ => rfl), Manifold.integral,
      dif_pos finrank_euclideanSpace_fin.symm]
    exact finsum_eq_zero_of_forall_eq_zero fun c =>
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
  rwa [h0, mul_zero, add_zero] at h

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map to complex matrices is smooth as a map to endomorphisms when its entries are. -/
theorem contMDiff_matrixEnd {G : M → Matrix (Fin 3) (Fin 3) ℂ}
    (hG : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => G x i j) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ fun x => matrixEnd 3 (G x) := by
  let e : Fin 3 → Fin 3 → ℂ →L[ℝ] ComplexEnd 3 := fun i j => LinearMap.toContinuousLinearMap
    ((matrixEnd 3).comp
      ((Matrix.singleLinearMap ℂ i j : ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ).restrictScalars ℝ))
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ fun x => ∑ i, ∑ j, e i j (G x i j) :=
    contMDiff_finsetSum fun i _ => contMDiff_finsetSum fun j _ =>
      (e i j).contMDiff.comp (hG i j)
  refine h.congr fun x => ?_
  conv_lhs => rw [Matrix.matrix_eq_sum_single (G x)]
  simp only [map_sum]
  rfl

/-- **The Hirzebruch defect of a framing turned by a smooth family of matrices.** -/
theorem isHirzebruchDefect_twist_ofFraming [T2Space M] [CompactSpace M] {p : ℝ}
    (hp : IsFramingNumber o τ p) {G : M → Matrix (Fin 3) (Fin 3) ℂ} (hGc : Continuous G)
    (hdet : ∀ x, P1Lift.HasPosDet (G x))
    (hG : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => G x i j) :
    IsHirzebruchDefect ((P1Lift.ofFraming hp.1).twist G hGc hdet)
      (p + 1 / (24 * Real.pi ^ 2) *
        Manifold.integral (𝓡 3) o (cubeForm fun x => matrixEnd 3 (G x))) := by
  refine isHirzebruchDefect_twist hp (contMDiff_matrixEnd hG) (fun x => ?_)
    (fun x => commute_mulI_matrixEnd _) fun x v => ?_
  · obtain ⟨r, hr, h⟩ := hdet x
    have hu : IsUnit (G x) := (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [h]
      exact (Complex.ofReal_ne_zero.2 hr.ne').isUnit)
    obtain ⟨u, hu⟩ := hu
    refine ⟨⟨matrixEnd 3 (G x), matrixEnd 3 (↑u⁻¹), ?_, ?_⟩, rfl⟩
    · rw [← matrixEnd_mul, ← hu, Units.mul_inv]
      exact ContinuousLinearMap.ext fun c => Matrix.one_mulVec c
    · rw [← matrixEnd_mul, ← hu, Units.inv_mul]
      exact ContinuousLinearMap.ext fun c => Matrix.one_mulVec c
  · rw [P1Lift.twist_toFun, matrixEnd_apply]
    congr 1
    funext i
    rw [P1Lift.ofFraming_toFun]
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w i : ℂ)) ((τ x).symm_apply_apply v)

end BordismB

end
