/-
The column of a parameter in moving coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingGradientMaps
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FrameInterior
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SemilinearRegularity

/-!
# The column of a parameter

The gradients of coefficients of compact support along a bounded smooth path of connections, read
in frames at rest outside an interval, are a decaying section: so is the column by which a
parameter in the coefficients enters the linearised equation.

## Main results

* `FarTopology.InstantonClosed.twoGradient_column_mem_sections`: two moving perturbations.
* `FarTopology.InstantonClosed.column_mem_sections`: one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)

include hF

/-- **The column of two moving perturbations decays**: their gradients with coefficients of
compact support along a bounded smooth path of connections, in the moving frame, are a decaying
section. -/
theorem twoGradient_column_mem_sections {a : ℝ} (ha : 0 ≤ a) (hFa : ∀ t, a ≤ |t| → F t = e)
    {η : ℝ → P.Element} {η' : ℝ → P'.Element} (hη : ContDiff ℝ ∞ η) (hη' : ContDiff ℝ ∞ η')
    (hη0 : ∀ t, a ≤ |t| → η t = 0) (hη'0 : ∀ t, a ≤ |t| → η' t = 0) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hp : IsBddPairPath e fun t => (0, A t)) :
    (fun t => ((0, matForm (cofactorField e (F t))
      (P.gradient (η t) (matForm ((F t).transition e) (A t)) + matForm (cofactorField e' e)
        (P'.gradient (η' t) (matForm (e.transition e') (matForm ((F t).transition e) (A t)))))) :
          Pair M)) ∈ sections e := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hl : ∀ t, t ≤ -a → F t = e := fun t ht =>
    hFa t (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hr : ∀ t, a ≤ t → F t = e := fun t ht => hFa t (ht.trans (le_abs_self t))
  have hS := isSmoothFramePath_of_smooth hF
  have hU : IsSmoothFamily fun t x => Cylinder.componentMap 0 ((F t).transition e x) :=
    isSmoothFamily_componentMap (s := fun _ _ => 0) (T := fun t => (F t).transition e)
      contMDiff_const hS.smooth_symm
  have hV : IsSmoothFamily fun t x => Cylinder.componentMap 0 (cofactorField e (F t) x) :=
    isSmoothFamily_componentMap (s := fun _ _ => 0) (T := fun t => cofactorField e (F t))
      contMDiff_const fun i j => contMDiff_cofactorField_family e hF i j
  obtain ⟨_, hUB⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hU (R := a)
    (fun t ht => by rw [hl t ht, hl (-a) le_rfl]) fun t ht => by rw [hr t ht, hr a le_rfl]
  obtain ⟨_, hVB⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hV (R := a)
    (fun t ht => by rw [hl t ht, hl (-a) le_rfl]) fun t ht => by rw [hr t ht, hr a le_rfl]
  have hA₁ : ∀ t, IsConnection (matForm ((F t).transition e) (A t)) := fun t =>
    isConnection_matForm (F t) e (hA t)
  have hf : IsBddFieldPath hT fun t => formField e (A t) (hA t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => toPair_injective (by
      rw [hp.toPair_fieldPath, toPair_formField]))).mp
      (hp.isBddFieldPath_fieldPath isConnection_trivial)
  have hp₁ : IsBddFieldPath hT fun t => formField e _ (hA₁ t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => mulField_componentMap_formField _ _ _)).mp
      (hUB.isBddFieldPath isConnection_trivial hf)
  have hηb : ∀ j, IsBddSmooth j η := fun j => by
    simpa using isBddSmooth_add_of_support (0 : P.Element) hη hη0 j
  have hη'b : ∀ j, IsBddSmooth j η' := fun j => by
    simpa using isBddSmooth_add_of_support (0 : P'.Element) hη' hη'0 j
  set Γ : ℝ → Form M → Form M := fun t X => P.gradient (η t) X + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') X))
  have hg₁ : ∀ t, IsConnection (Γ t (matForm ((F t).transition e) (A t))) := fun t =>
    (P.isConnection_gradient (η t) (hA₁ t)).add (isConnection_matForm_cofactor e' e
      (P'.isConnection_gradient (η' t) (isConnection_matForm e e' (hA₁ t))))
  have hmaps : HasGradientMaps e fun _ : ℝ => Γ :=
    hasGradientMaps_of_moving (P := P) (P' := P') (c := fun z => η z.1) (c' := fun z => η' z.1)
      (IsTimeMap.of_path hηb) (IsTimeMap.of_path hη'b) fun _ _ _ _ => rfl
  have hq : IsBddFieldPath hT fun t => formField e _ (hg₁ t) := fun n j => by
    -- the orders below `2` follow from the order `2`
    obtain ⟨Ψ, hΨ, hΨ0⟩ := hmaps (n + 2) (by omega)
    have hpair : IsBddSmooth j fun t =>
        ((0 : ℝ), hT.embed (n + 2) (formField e _ (hA₁ t))) := by
      simpa using (hp₁ (n + 2) j).map (ContinuousLinearMap.inr ℝ ℝ _)
    have h := (hpair.comp_time hΨ.contDiff hΨ.bound).map (hT.inclusion ^ 2)
    convert h using 1
    funext t
    have hzero : (toPair (formField e _ (hA₁ t))).2 = matForm ((F t).transition e) (A t) := by
      rw [toPair_formField]
    rw [hΨ0 t 0 (formField e _ (hA₁ t)) (by rw [hzero]; exact hg₁ t)]
    simp only [hzero, hT.inclusion_pow_embed n 2]
  have hc₁ : ∀ t, IsConnection (matForm (cofactorField e (F t))
      (Γ t (matForm ((F t).transition e) (A t)))) := fun t =>
    isConnection_matForm_cofactor e _ (hg₁ t)
  have hcol : IsBddFieldPath hT fun t => formField e _ (hc₁ t) :=
    (congrArg (IsBddFieldPath _) (funext fun t => mulField_componentMap_formField _ _ _)).mp
      (hVB.isBddFieldPath isConnection_trivial hq)
  have h := isBddPairPath_toPair isConnection_trivial hcol
  simp only [toPair_formField] at h
  refine mem_sections_of_eq_zero (R := a) (mem_smoothPaths_of_exp_smul (a := 0) (b := 0)
    (by simpa [weightExponent] using h)) fun t ht => ?_
  refine Prod.ext rfl (funext fun i => funext fun x => ?_)
  simp [hη0 t ht.le, hη'0 t ht.le, matForm, PerturbationFamily.gradient,
    show ((0 : P.Element).1 : ℕ → ℝ) = 0 from rfl,
    show ((0 : P'.Element).1 : ℕ → ℝ) = 0 from rfl]

/-- **The column decays**: the gradients of coefficients of compact support along a bounded smooth
path of connections, in the moving frame, are a decaying section. -/
theorem column_mem_sections {a : ℝ} (ha : 0 ≤ a) (hFa : ∀ t, a ≤ |t| → F t = e)
    {η : ℝ → P.Element} (hη : ContDiff ℝ ∞ η) (hη0 : ∀ t, a ≤ |t| → η t = 0) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hp : IsBddPairPath e fun t => (0, A t)) :
    (fun t => ((0, matForm (cofactorField e (F t))
      (P.gradient (η t) (matForm ((F t).transition e) (A t)))) : Pair M)) ∈ sections e := by
  simpa only [← gradient_eq_twoGradient] using
    twoGradient_column_mem_sections hF ha hFa hη (contDiff_const (c := (0 : P.Element))) hη0
      (fun _ _ => rfl) hA hp

end FarTopology.InstantonClosed

end
