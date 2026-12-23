import Canon.Topology.FiberBundle.Principal
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

def formInChart (Θ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (x : X) (y : E') :
    E' [⋀^Fin 1]→L[ℝ] E :=
  .ofSubsingleton ℝ E' E 0 ((Θ ((extChartAt I' x).symm y) : E' →L[ℝ] E) ∘L
    (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y : E' →L[ℝ] E'))

/-- A smooth real Lie group is of class `C³`, which is what Mathlib asks for the Lie algebra of
left invariant vector fields. -/
instance instMinSmoothnessThreeOfInfty [LieGroup I ∞ G] : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)

/-- The **curvature form** `Ω = dΘ + ½ [Θ ∧ Θ]` of a one-form `Θ` with values in the Lie algebra
`𝔤` of the Lie group `G`.  On tangent vectors `v` and `w` at a point `x` its value is
`dΘ (v, w) + [Θ v, Θ w]`, the exterior derivative being taken in the preferred chart at `x` and
the bracket being that of `𝔤`; this is the source's formula, since half of the bracketed wedge of
`Θ` with itself is `(v, w) ↦ [Θ v, Θ w]`.

See more: freed-remarks-chern-simons p.28

Convention: `G` is a `C³` Lie group (Mathlib's requirement; the source's are among these), `X` a smooth manifold and `Θ` any family of continuous linear maps `T_x X → 𝔤`, a principal connection being the source's case; where it is not differentiable in the preferred chart the `dΘ` term is `0`. -/
def curvatureForm [LieGroup I (minSmoothness ℝ 3) G] [IsManifold I' ∞ X]
    (Θ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v w : TangentSpace I' x) : GroupLieAlgebra I G :=
  @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' Θ x) (range I') (extChartAt I' x x)
    ![v, w]) + ⁅Θ x v, Θ x w⁆

end LieGroup

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] (P : PrincipalBundle.{u} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

structure IsSmooth [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] : Prop where
  contMDiff_proj : ContMDiff I' IM ∞ P.proj
  exists_trivialization : ∀ b : M, ∃ e : Trivialization G P.proj, b ∈ e.baseSet ∧
    (∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) ∧
    ContMDiffOn I' (IM.prod I) ∞ e e.source ∧
    ContMDiffOn (IM.prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target
  contMDiff_smul : ContMDiff (I'.prod I) I' ∞ fun x : P.E × G ↦ op x.2 • x.1

variable {IM}

structure IsConnection (_hP : P.IsSmooth IM I I')
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) : Prop where
  contMDiff : ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle I' P.E ↦ @id E (Θ v.1 v.2)
  equivariant (g : G) (p : P.E) (v : TangentSpace I' p) :
    Θ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) = LieGroup.adjoint I G g⁻¹ (Θ p v)
  vertical (p : P.E) (ξ : GroupLieAlgebra I G) :
    Θ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ

def connections (hP : P.IsSmooth IM I I') :
    AffineSubspace ℝ (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) where
  carrier := {Θ | P.IsConnection I I' hP Θ}
  smul_vsub_vadd_mem' c {Θ₁ Θ₂ Θ₃} (h₁ : P.IsConnection I I' hP Θ₁)
      (h₂ : P.IsConnection I I' hP Θ₂) (h₃ : P.IsConnection I I' hP Θ₃) := by
    show P.IsConnection I I' hP _
    refine ⟨((contDiff_const_smul c).contMDiff.comp (h₁.contMDiff.sub h₂.contMDiff)).add
      h₃.contMDiff, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
    · simp only [vsub_eq_sub, Pi.vadd_apply', Pi.smul_apply, Pi.sub_apply, vadd_eq_add,
        add_apply, smul_apply, sub_apply, h₁.equivariant, h₂.equivariant, h₃.equivariant, map_add,
        map_smul, map_sub]
    · show c • (Θ₁ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) -
        Θ₂ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ)) +
          Θ₃ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ
      rw [h₁.vertical, h₂.vertical, h₃.vertical, sub_self, smul_zero, zero_add]

structure GaugeTransformation where
  toDiffeomorph : P.E ≃ₘ⟮I', I'⟯ P.E
  proj_apply (p : P.E) : P.proj (toDiffeomorph p) = P.proj p
  map_smul (g : G) (p : P.E) : toDiffeomorph (op g • p) = op g • toDiffeomorph p

variable {I' P} in
def GaugeTransformation.pullback (φ : P.GaugeTransformation I')
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (p : P.E) :
    TangentSpace I' p →L[ℝ] GroupLieAlgebra I G :=
  Θ (φ.toDiffeomorph p) ∘L mfderiv I' I' φ.toDiffeomorph p

def gaugeClasses (hP : P.IsSmooth IM I I') : Type _ :=
  Quot fun Θ Θ' : P.connections I I' hP ↦ ∃ φ : P.GaugeTransformation I',
    (Θ' : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) = φ.pullback I Θ

variable {I I' P} in
def gaugeClasses.mk {hP : P.IsSmooth IM I I'}
    (Θ : P.connections I I' hP) : P.gaugeClasses I I' hP :=
  Quot.mk _ Θ

end PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

structure CoorientedCurve where
  finrank_eq_two : Module.finrank ℝ E = 2
  toFun : ℝ → M
  period : ℝ
  period_pos : 0 < period
  periodic : Function.Periodic toFun period
  injOn : InjOn toFun (Ico 0 period)
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ toFun
  mfderiv_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) I toFun t (1 : ℝ) ≠ 0
  tangent : Π x : M, TangentSpace I x
  normal : Π x : M, TangentSpace I x
  mdifferentiableAt_tangent (t : ℝ) :
    MDifferentiableAt I I.tangent (fun x ↦ (⟨x, tangent x⟩ : TangentBundle I M)) (toFun t)
  mfderiv_eq (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I toFun t (1 : ℝ) = ‖mfderiv 𝓘(ℝ, ℝ) I toFun t (1 : ℝ)‖ • tangent (toFun t)
  norm_tangent (t : ℝ) : ‖tangent (toFun t)‖ = 1
  norm_normal (t : ℝ) : ‖normal (toFun t)‖ = 1
  inner_normal_tangent (t : ℝ) : inner ℝ (normal (toFun t)) (tangent (toFun t)) = 0
  continuous_normal : Continuous fun t : ℝ ↦ (⟨toFun t, normal (toFun t)⟩ : TangentBundle I M)

namespace CoorientedCurve

variable {I M}

def geodesicCurvature (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (_hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov ∧
      cov.torsion = 0) (C : CoorientedCurve I M)
    (x : range C.toFun) : ℝ :=
  inner ℝ (cov C.tangent x (C.tangent x)) (C.normal x)

def totalGeodesicCurvature (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov ∧
      cov.torsion = 0) (C : CoorientedCurve I M) : ℝ :=
  ∫ t in (0 : ℝ)..C.period, C.geodesicCurvature cov hcov ⟨C.toFun t, mem_range_self t⟩ *
    ‖mfderiv 𝓘(ℝ, ℝ) I C.toFun t (1 : ℝ)‖

end CoorientedCurve

structure CoorientedMultiCurve where
  ι : Type
  [fintype : Fintype ι]
  curve : ι → CoorientedCurve I M
  disjoint : Pairwise fun i j ↦ Disjoint (range (curve i).toFun) (range (curve j).toFun)

attribute [instance] CoorientedMultiCurve.fintype

namespace CoorientedMultiCurve

variable {I M}

def carrier (C : CoorientedMultiCurve I M) : Set M :=
  ⋃ i, range (C.curve i).toFun

open scoped Classical in
def geodesicCurvatureOn (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov ∧
      cov.torsion = 0) (C : CoorientedMultiCurve I M) (x : C.carrier) : ℝ :=
  ∑ i, if h : (x : M) ∈ range (C.curve i).toFun then
    (C.curve i).geodesicCurvature cov hcov ⟨x, h⟩ else 0

def totalGeodesicCurvatureSum (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov ∧
      cov.torsion = 0) (C : CoorientedMultiCurve I M) : ℝ :=
  ∑ i, (C.curve i).totalGeodesicCurvature cov hcov

end CoorientedMultiCurve
