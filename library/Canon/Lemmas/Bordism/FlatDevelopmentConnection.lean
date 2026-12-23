/-
The connection carried back from flat space.
-/
import Canon.Lemmas.Bordism.FlatDevelopment
import Canon.Lemmas.Bordism.FlatDifferential

/-!
# The connection carried back from flat space

A smooth map from an `n`-manifold to `ℝⁿ` with injective differentials carries the derivative of
vector fields back to a connection that is compatible with the metric carried back.  For a Lie group
that acts trivially on the frames, the connection of the product is then a differential structure.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle MulOpposite Manifold Set
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FlatFrame.Development

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] (f : Development I X)

omit [IsManifold I ∞ X] in
/-- The derivative of the inner product of two functions. -/
theorem mvfderiv_inner {a b : X → EuclideanSpace ℝ (Fin n)} {x : X}
    (ha : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) a x)
    (hb : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) b x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (a y) (b y)) x v =
      inner ℝ (a x) (mvfderiv I b x v) + inner ℝ (mvfderiv I a x v) (b x) := by
  have h : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y ↦ inner ℝ (a y) (b y)) x _ :=
    ⟨ha.continuousAt.inner hb.continuousAt, ha.hasMFDerivAt.2.inner ℝ hb.hasMFDerivAt.2⟩
  refine (DFunLike.congr_fun h.mfderiv v).trans ?_
  have e (c : X → EuclideanSpace ℝ (Fin n)) :
      writtenInExtChartAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x c (extChartAt I x x) = c x := by
    simp [writtenInExtChartAt]; rfl
  refine (fderivInnerCLM_apply (𝕜 := ℝ) _ _).trans ?_
  exact congrArg₂ (· + ·) (congrArg (inner ℝ · _) (e a)) (congrArg (inner ℝ _ ·) (e b))

/-- The vector field `V`, carried to flat space. -/
def push (V : Π x : f.Space, TangentSpace I x) (x : f.Space) : EuclideanSpace ℝ (Fin n) :=
  f.deriv x (V x)

/-- The field is carried to a differentiable function where it is differentiable. -/
theorem mdifferentiableAt_push {V : Π x : f.Space, TangentSpace I x} {x : f.Space}
    (h : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I f.Space)) x) :
    MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f.push V) x := by
  have h₁ : MDifferentiable I.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent
      (tangentMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f.toFun) :=
    (f.contMDiff.contMDiff_tangentMap (m := 1) (by norm_cast)).mdifferentiable one_ne_zero
  have h₂ := (contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (n := 1)).mdifferentiable one_ne_zero
  exact (h₂ _).comp x ((h₁ _).comp x h)

/-- The covariant derivative carried back from flat space. -/
def leviCivita : CovariantDerivative I (EuclideanSpace ℝ (Fin n))
    (fun x : f.Space ↦ TangentSpace I x) where
  toFun V x := ((f.deriv x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (mvfderiv I (f.push V) x)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦ by
        have h : f.push (σ + σ') = f.push σ + f.push σ' :=
          funext fun y ↦ (f.deriv y).map_add (σ y) (σ' y)
        rw [h, mvfderiv_add (f.mdifferentiableAt_push hσ) (f.mdifferentiableAt_push hσ')]
        exact ContinuousLinearMap.comp_add _ _ _
      leibniz := fun {σ g x} hσ hg _ ↦ by
        have h : f.push (g • σ) = g • f.push σ :=
          funext fun y ↦ (f.deriv y).map_smul (g y) (σ y)
        rw [h, mvfderiv_smul hg (f.mdifferentiableAt_push hσ)]
        refine ContinuousLinearMap.ext fun v ↦ ?_
        refine ((f.deriv x).symm.map_add _ _).trans (congrArg₂ (· + ·)
          ((f.deriv x).symm.map_smul _ _) (((f.deriv x).symm.map_smul _ _).trans ?_))
        exact congrArg _ ((f.deriv x).symm_apply_apply (σ x)) }

/-- The flat derivative of a vector field, carried to flat space, is the derivative there. -/
theorem deriv_leviCivita (V : Π x : f.Space, TangentSpace I x) (x : f.Space)
    (v : EuclideanSpace ℝ (Fin n)) : f.deriv x (f.leviCivita V x v) = mvfderiv I (f.push V) x v :=
  (f.deriv x).apply_symm_apply _

/-- The connection carried back is compatible with the metric. -/
theorem isMetricCompatible_leviCivita :
    CovariantDerivative.IsMetricCompatible (I := I) (F := EuclideanSpace ℝ (Fin n))
      (V := fun x : f.Space ↦ TangentSpace I x) f.leviCivita := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x Y σ τ _ hσ hτ
  refine (mvfderiv_inner (f.mdifferentiableAt_push hσ) (f.mdifferentiableAt_push hτ) (Y x)).trans ?_
  rw [add_comm]
  exact congrArg₂ (· + ·) (congrArg (inner ℝ · _) (f.deriv_leviCivita σ x (Y x)).symm)
    (congrArg (inner ℝ _ ·) (f.deriv_leviCivita τ x (Y x)).symm)

/-- In dimension one the connection carried back has no torsion. -/
theorem torsion_leviCivita {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H}
    [IsManifold I ∞ X] (f : Development I X) : f.leviCivita.torsion = 0 := by
  funext x
  have h : ∀ v : EuclideanSpace ℝ (Fin 1), v = v 0 • EuclideanSpace.single 0 1 := fun v ↦
    PiLp.ext fun i ↦ by simp [Subsingleton.elim i 0]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  let u : TangentSpace I x := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
  have hv : v = (show EuclideanSpace ℝ (Fin 1) from v) 0 • u := h v
  have hw : w = (show EuclideanSpace ℝ (Fin 1) from w) 0 • u := h w
  rw [hv, hw, map_smul, map_smul, smul_apply, f.leviCivita.torsion_self u, smul_zero, smul_zero]
  rfl

end FlatFrame.Development

namespace FlatFrame.Development

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] (f : Development I X) (G : Type) [Group G]
  [TopologicalSpace G] {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] {H_G : Type*}
  [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G) [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [ContinuousMul G]

attribute [local instance] PrincipalBundle.trivialChartedSpace HnManifold.topologicalSpace
  HnManifold.chartedSpace HnManifold.isManifold HnManifold.riemannianBundle
  HnManifold.isContMDiffRiemannianBundle HnManifold.isContinuousRiemannianBundle

omit [LieGroup I_G ∞ G] [ContinuousMul G] in
/-- The entries of the trivial homomorphism are smooth. -/
theorem contMDiff_trivialHom (j i : Fin n) : ContMDiff I_G 𝓘(ℝ, ℝ) ∞ fun g : G ↦
    ((1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) g : Matrix (Fin n) (Fin n) ℝ) j i :=
  contMDiff_const

/-- The charts of the product on the total space of the bundle. -/
@[reducible] def chartedSpaceBundle (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ChartedSpace (ModelProd H H_G) (f.hnManifold ρ).hnStructure.bundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd H H_G) (X × G))

attribute [local instance] chartedSpaceBundle

/-- With these charts the total space is a smooth manifold. -/
theorem isManifold_bundle (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    IsManifold (I.prod I_G) ∞ (f.hnManifold ρ).hnStructure.bundle.E :=
  inferInstanceAs (IsManifold (I.prod I_G) ∞ (X × G))

attribute [local instance] isManifold_bundle

/-- The bundle is smooth. -/
theorem isSmooth_bundle (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    (f.hnManifold ρ).hnStructure.bundle.IsSmooth I I_G (I.prod I_G) :=
  haveI := PrincipalBundle.isManifold_trivial I I_G f.Space G
  PrincipalBundle.isSmooth_trivial I I_G f.Space G

/-- The connection of the product, for a group that acts trivially on the frames. -/
def differential (h : f.leviCivita.torsion = 0) :
    DifferentialHnStructure I_G (I.prod I_G) (contMDiff_trivialHom G I_G)
      (f.hnManifold (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)).hnStructure
      (f.isSmooth_bundle G I_G 1) where
  connectionForm := PrincipalBundle.trivializationForm I_G (I.prod I_G) Prod.snd
  isConnection := PrincipalBundle.isConnection_trivializationForm (f.isSmooth_bundle G I_G 1)
    (contMDiff_snd (M := X) (N := G)) fun _ _ ↦ rfl
  contMDiff_frame i := by
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦
      ((1 * 1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) k i
    have hc : ContMDiff (I.prod I_G) I.tangent ∞ fun q : X × G ↦
        (⟨q.1, (f.deriv q.1).symm c⟩ : TangentBundle I X) :=
      f.contMDiff_symm.comp (contMDiff_fst.prodMk contMDiff_const)
    refine hc.congr fun q ↦ ?_
    exact congrArg (fun v ↦ (⟨q.1, (f.deriv q.1).symm v⟩ : TangentBundle I X))
      (ofMatrix_eq (f.toFun q.1) (1 * 1) i)
  map_leviCivita := by
    refine ⟨f.leviCivita, h, f.isMetricCompatible_leviCivita, fun i (p : X × G)
      (v : TangentSpace (I.prod I_G) p) Y hY ↦ ?_⟩
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦
      ((1 * 1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) k i
    have hc (q : X × G) (w : TangentSpace I q.1) : inner ℝ
        (((f.hnManifold (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)).hnStructure.frame q).frame i)
          w = inner ℝ c (f.deriv q.1 w) := by
      refine congrArg (inner ℝ · (f.deriv q.1 w))
        (Eq.trans ?_ (ofMatrix_eq (f.toFun q.1) (1 * 1) i))
      exact (f.deriv q.1).apply_symm_apply _
    have h₀ (ξ : GroupLieAlgebra I_G G) (j : Fin n) : Matrix.orthogonalGroup.derivHom I_G
        (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) ξ j i = 0 := by
        have e := mfderiv_const (I := I_G) (I' := 𝓘(ℝ, ℝ)) (M := G) (x := 1)
          (c := ((1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j i)
        exact DFunLike.congr_fun e ξ
    have hY' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f.push Y) p.1 :=
      f.mdifferentiableAt_push hY
    have hp : HasMFDerivAt (I.prod I_G) I (Prod.fst : X × G → X) p _ := hasMFDerivAt_fst p
    have hd := (innerSL ℝ c).hasFDerivAt.hasMFDerivAt.comp p (hY'.hasMFDerivAt.comp p hp)
    have hd' := hd.congr_of_eventuallyEq (f₁ := fun q : X × G ↦ inner ℝ
      (((f.hnManifold (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)).hnStructure.frame q).frame i)
        (Y q.1)) (.of_forall fun q ↦ hc q (Y q.1))
    refine (DFunLike.congr_fun hd'.mfderiv v).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) rfl
      (Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (h₀ _ j) _)).symm
    refine Eq.trans ?_ (add_zero _).symm
    refine Eq.trans ?_ (hc p _).symm
    refine congrArg (inner ℝ c) (Eq.trans ?_ (f.deriv_leviCivita Y p.1 _).symm)
    exact congrArg (mvfderiv I (f.push Y) p.1) (DFunLike.congr_fun hp.mfderiv v).symm

end FlatFrame.Development
