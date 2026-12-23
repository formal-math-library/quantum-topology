/-
Structures carried back from flat space by a map that is a local chart.
-/
import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.Bordism.FlatStructure
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Structures carried back from flat space

A smooth map from an `n`-manifold, possibly with boundary, to `ℝⁿ` with injective differentials
identifies the tangent spaces with `ℝⁿ`.  It carries the flat metric back to the manifold, turns the
bundle of orthonormal frames into the product with `O(n)`, and so gives a structure for every group
over `O(n)`.  Intervals, balls and annuli with flat or stretched metrics are examples.

## Main definitions

* `FlatFrame.Development I X`: a smooth map from `X` to `ℝⁿ` with injective differentials.
* `FlatFrame.Development.metric`: the metric carried back.
* `FlatFrame.Development.hnManifold`: the manifold with the structure carried back.
* `FlatFrame.Development.refl`: flat space itself.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle MulOpposite Manifold Set
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FlatFrame

variable {n : ℕ} {H : Type*} [TopologicalSpace H]

/-- A smooth map from a manifold of dimension `n` to `ℝⁿ` with injective differentials. -/
structure Development (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (X : Type*)
    [TopologicalSpace X] [ChartedSpace H X] where
  /-- The map. -/
  toFun : X → EuclideanSpace ℝ (Fin n)
  /-- It is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ toFun
  /-- Its differentials are injective. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) toFun x)

namespace Development

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] (f : Development I X)

/-- The differential at a point, as an isomorphism of the model space. -/
def deriv (x : X) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofInjectiveEndo
    (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f.toFun x).toLinearMap)
    (f.injective_mfderiv x)).toContinuousLinearEquiv

variable [IsManifold I ∞ X]

/-- The differential at `x` in the coordinates of the tangent bundle around `c`. -/
def derivIn (c x : X) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (f.deriv x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) c).symmL ℝ x)

/-- The differential at `x` in the coordinates of the tangent bundle around `c` depends smoothly on
`x`. -/
theorem contMDiffAt_derivIn (c : X) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
      (f.derivIn c) c := by
  refine ((f.contMDiff c).mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  ext v i
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  rfl

/-- The inner products carried back by the differentials. -/
def innerAt (x : X) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (f.deriv x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f.deriv x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- They depend smoothly on the point. -/
theorem contMDiff_innerAt :
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      fun x : X ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (f.innerAt x :) := by
  intro c
  rw [contMDiffAt_section]
  have hflip : ContDiff ℝ ∞ (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
      →L[ℝ] ℝ ↦ B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).contDiff
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  have hB : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞
      (fun _ : X ↦ B) c := contMDiffAt_const
  have hF : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞
      (fun x ↦ ((B.comp (f.derivIn c x)).flip.comp (f.derivIn c x)).flip) c :=
    hflip.contMDiff.contMDiffAt.comp c ((hflip.contMDiff.contMDiffAt.comp c
      (hB.clm_comp (f.contMDiffAt_derivIn c))).clm_comp (f.contMDiffAt_derivIn c))
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H c).open_source.mem_nhds (mem_chart_source H c)] with x hx
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hx, innerAt, derivIn,
    ContinuousLinearMap.bilinearComp_apply, B]
  rfl

/-- The metric carried back from `ℝⁿ`. -/
def metric : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : X ↦ TangentSpace I x) where
  inner x := (f.innerAt x :)
  symm x v w := real_inner_comm (F := EuclideanSpace ℝ (Fin n)) (f.deriv x w) (f.deriv x v)
  pos x v hv := real_inner_self_pos.2 fun h ↦ hv ((f.deriv x).map_eq_zero_iff.1 h)
  isVonNBounded x := by
    refine Bornology.IsVonNBounded.subset ?_ (Bornology.IsVonNBounded.image
      (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin n)) 1)
      (f.deriv x).symm.toContinuousLinearMap)
    intro v hv
    refine ⟨f.deriv x v, ?_, (f.deriv x).symm_apply_apply v⟩
    have hv' : inner ℝ (f.deriv x v) (f.deriv x v) < 1 := hv
    rw [real_inner_self_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)] at hv'
    exact mem_ball_zero_iff.2 hv'
  contMDiff := f.contMDiff_innerAt

/-- The manifold, with the metric carried back from `ℝⁿ`. -/
@[nolint unusedArguments]
def Space (_ : Development I X) : Type _ :=
  X

instance : TopologicalSpace f.Space :=
  inferInstanceAs (TopologicalSpace X)

instance : ChartedSpace H f.Space :=
  inferInstanceAs (ChartedSpace H X)

instance : IsManifold I ∞ f.Space :=
  inferInstanceAs (IsManifold I ∞ X)

instance : RiemannianBundle (fun x : f.Space ↦ TangentSpace I x) :=
  ⟨f.metric.toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : f.Space ↦ TangentSpace I x) :=
  ⟨⟨f.metric.inner, f.metric.contMDiff, fun _ _ _ ↦ rfl⟩⟩

instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : f.Space ↦ TangentSpace I x) :=
  ⟨⟨f.metric.inner, f.metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩

/-- The differential is an isometry. -/
def isometry (x : f.Space) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f.toFun x) :=
  LinearEquiv.isometryOfInner
    (show TangentSpace I x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f.toFun x) from
      (f.deriv x).toLinearEquiv) fun _ _ ↦ rfl

/-- The isometry is the differential. -/
theorem isometry_apply (x : f.Space) (v : TangentSpace I x) :
    f.isometry x v = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f.toFun x v :=
  rfl

/-- Carrying a basis over an isometry commutes with changing its coordinates. -/
theorem map_ofRepr_trans {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (b : OrthonormalBasis (Fin n) ℝ V)
    (S : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (L : V ≃ₗᵢ[ℝ] W) :
    (OrthonormalBasis.ofRepr (b.repr.trans S)).map L =
      OrthonormalBasis.ofRepr ((b.map L).repr.trans S) :=
  rfl

/-- The frame of flat space which corresponds to a frame of the manifold. -/
def frameAt (b : OrthonormalFrameBundle I f.Space) :
    OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ⟨f.toFun b.proj, b.frame.map (f.isometry b.proj)⟩

attribute [local instance] FlatFrame.isContinuousRiemannianBundle

/-- The frame of flat space depends continuously on the frame of the manifold. -/
theorem continuous_frameAt : Continuous f.frameAt := by
  have h : Continuous fun b : OrthonormalFrameBundle I f.Space ↦
      (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I f.Space)) := continuous_induced_dom
  have ht : Continuous (tangentMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (M := f.Space) f.toFun) :=
    ContMDiff.continuous_tangentMap (M := f.Space) (n := ∞) f.contMDiff (by simp)
  exact continuous_induced_rng.2 ((f.contMDiff.continuous.comp (continuous_fst.comp h)).prodMk
    (continuous_pi fun i ↦ ht.comp ((continuous_apply i).comp (continuous_snd.comp h))))

/-- In the coordinates of the tangent bundle around `c` the differential is the composite of
isomorphisms. -/
theorem derivIn_eq {c x : X} (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace I) c).baseSet) :
    f.derivIn c x = ((((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I)
      c).continuousLinearEquivAt ℝ x hx).symm.trans (show TangentSpace I x ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) from f.deriv x) :
          EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  refine ContinuousLinearMap.ext fun v ↦ congrArg (f.deriv x) ?_
  exact (congrFun (Trivialization.symm_continuousLinearEquivAt_eq _ hx) v).symm

/-- The tangent vector with a given differential depends smoothly on the point and the
differential. -/
theorem contMDiff_symm :
    ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
      fun p : X × EuclideanSpace ℝ (Fin n) ↦
        (⟨p.1, (f.deriv p.1).symm p.2⟩ : TangentBundle I X) := by
  rintro ⟨c, u⟩
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_fst, ?_⟩
  have hc : c ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) c).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' c
  have h : ContMDiffAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p : X × EuclideanSpace ℝ (Fin n) ↦ (f.derivIn c p.1).inverse p.2) (c, u) := by
    refine ContMDiffAt.clm_apply ?_ (contMDiffAt_snd (I := I)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := X) (N := EuclideanSpace ℝ (Fin n)))
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (f.derivIn c c) := by
      rw [f.derivIn_eq hc]
      exact contDiffAt_map_inverse _
    have hd : ContMDiffAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
        (fun p : X × EuclideanSpace ℝ (Fin n) ↦ f.derivIn c p.1) (c, u) :=
      ContMDiffAt.comp (g := f.derivIn c) (f := Prod.fst) (c, u) (f.contMDiffAt_derivIn c)
        contMDiffAt_fst
    exact hi.contMDiffAt.comp (c, u) hd
  refine h.congr_of_eventuallyEq ?_
  have hn : ∀ᶠ p : X × EuclideanSpace ℝ (Fin n) in nhds (c, u),
      p.1 ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) c).baseSet :=
    continuous_fst.continuousAt.eventually
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) c).open_baseSet.mem_nhds hc)
  filter_upwards [hn] with p hp
  rw [f.derivIn_eq hp, ContinuousLinearMap.inverse_equiv]
  rfl

/-- Turning a frame turns its image. -/
theorem frameAt_smul (b : OrthonormalFrameBundle I f.Space) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    f.frameAt (b.smul A) = (f.frameAt b).smul A :=
  congrArg (OrthonormalFrameBundle.mk (f.toFun b.proj)) (map_ofRepr_trans b.frame _ _)

/-- The frame at `x` whose image under the differential has the columns of a matrix as vectors. -/
def frameOf (x : f.Space) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
  (ofMatrix (f.toFun x) A).map (f.isometry x).symm

/-- The image of that frame has the matrix. -/
theorem map_frameOf (x : f.Space) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (f.frameOf x A).map (f.isometry x) = ofMatrix (f.toFun x) A :=
  DFunLike.ext _ _ fun j ↦ by
    rw [OrthonormalBasis.map_apply, frameOf, OrthonormalBasis.map_apply,
      LinearIsometryEquiv.apply_symm_apply]

/-- A frame is given by the matrix of its image. -/
theorem frameOf_toMatrix (b : OrthonormalFrameBundle I f.Space) :
    f.frameOf b.proj (toMatrix (f.frameAt b).frame) = b.frame := by
  refine (congrArg (fun B ↦ OrthonormalBasis.map B (f.isometry b.proj).symm)
    (ofMatrix_toMatrix (f.frameAt b).frame)).trans (DFunLike.ext _ _ fun j ↦ ?_)
  exact (f.isometry b.proj).symm_apply_apply (b.frame j)

/-- The frames are the pairs of a point and an orthogonal matrix. -/
def frameHomeomorph :
    OrthonormalFrameBundle I f.Space ≃ₜ f.Space × Matrix.orthogonalGroup (Fin n) ℝ where
  toFun b := (b.proj, toMatrix (f.frameAt b).frame)
  invFun p := ⟨p.1, f.frameOf p.1 p.2⟩
  left_inv b := congrArg (OrthonormalFrameBundle.mk b.proj) (f.frameOf_toMatrix b)
  right_inv p := Prod.ext rfl (by
    change toMatrix ((f.frameOf p.1 p.2).map (f.isometry p.1)) = p.2
    rw [map_frameOf, toMatrix_ofMatrix])
  continuous_toFun := by
    have h : Continuous fun b : OrthonormalFrameBundle I f.Space ↦
        (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I f.Space)) := continuous_induced_dom
    exact (continuous_fst.comp h).prodMk
      (continuous_snd.comp ((FlatFrame.frameHomeomorph n).continuous.comp f.continuous_frameAt))
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_fst.prodMk (continuous_pi fun i ↦ ?_))
    have h : Continuous fun p : f.Space × Matrix.orthogonalGroup (Fin n) ℝ ↦
        ((p.1, WithLp.toLp 2 fun k ↦ (p.2 : Matrix (Fin n) (Fin n) ℝ) k i) :
          X × EuclideanSpace ℝ (Fin n)) :=
      continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ (continuous_subtype_val.comp continuous_snd).matrix_elem k i))
    refine (f.contMDiff_symm.continuous.comp h).congr fun p ↦ ?_
    exact congrArg (fun v ↦ (⟨p.1, (f.deriv p.1).symm v⟩ : TangentBundle I X))
      (ofMatrix_eq (f.toFun p.1) p.2 i).symm

end Development

end FlatFrame

namespace HnManifold

universe u

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type u} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- The structure for `ρ` on a manifold whose frames are the pairs of a point and an orthogonal
matrix: its bundle is the product with the group. -/
def ofFrames (Θ : OrthonormalFrameBundle I X ≃ₜ X × Matrix.orthogonalGroup (Fin n) ℝ)
    (h₁ : ∀ b, (Θ b).1 = b.proj) (h₂ : ∀ b A, (Θ (b.smul A)).2 = (Θ b).2 * A)
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) : HnManifold.{u} I ρ where
  carrier := X
  hnStructure :=
    { bundle := PrincipalBundle.trivial X G
      θ := Θ.trans (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm
      proj_θ := h₁
      θ_smul b A := congrArg (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm
        (show Θ (b.smul A) = ((Θ b).1, (Θ b).2 * A) from
          Prod.ext ((h₁ (b.smul A)).trans (h₁ b).symm) (h₂ b A)) }

end HnManifold

namespace FlatFrame.Development

universe u

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type u} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] (f : Development I X) {G : Type u} [Group G]
  [TopologicalSpace G] [ContinuousMul G] (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The manifold with the structure for `ρ` carried back from flat space. -/
def hnManifold : HnManifold.{u} I ρ :=
  .ofFrames f.frameHomeomorph (fun _ ↦ rfl) (fun b A ↦ by
    change toMatrix (f.frameAt (b.smul A)).frame = toMatrix (f.frameAt b).frame * A
    rw [frameAt_smul, toMatrix_smul]) ρ

/-- Flat space, placed in itself. -/
def refl (n : ℕ) : Development (𝓡 n) (EuclideanSpace ℝ (Fin n)) where
  toFun := id
  contMDiff := contMDiff_id
  injective_mfderiv x := by
    rw [mfderiv_id]
    exact Function.injective_id

/-- The differential of this placement is the identity. -/
theorem refl_deriv (x v : EuclideanSpace ℝ (Fin n)) : (refl n).deriv x v = v :=
  DFunLike.congr_fun (mfderiv_id (I := 𝓡 n) (x := x)) v

end FlatFrame.Development
