/-
The gauge group of a surface bundle acts on the connections.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Lemmas.Gauge.ConnectionPullback

/-!
# The gauge action on connections of a surface bundle

The gauge transformations compose and are inverted, and pullback of connections along them is an
action: every connection has a pullback, the identity fixes it, and pullbacks compose and invert.

## Main results

* `ChernSimons.SurfaceBundle.exists_isPullback`, `IsPullback.trans`, `IsPullback.symm`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

variable (P) in
/-- The identity gauge transformation. -/
def gaugeRefl : P.Gauge where
  toDiffeomorph := Diffeomorph.refl P.IQ P.bundle.E ∞
  proj_apply _ := rfl
  map_smul _ _ := rfl

/-- The inverse of a gauge transformation. -/
def gaugeSymm (φ : P.Gauge) : P.Gauge where
  toDiffeomorph := φ.toDiffeomorph.symm
  proj_apply p := by
    conv_rhs => rw [← φ.toDiffeomorph.apply_symm_apply p]
    exact (φ.proj_apply _).symm
  map_smul g p := φ.toDiffeomorph.injective <| by
    show φ.toDiffeomorph _ = φ.toDiffeomorph _
    rw [φ.map_smul, φ.toDiffeomorph.apply_symm_apply, φ.toDiffeomorph.apply_symm_apply]

/-- The composite `φ ∘ ψ` of two gauge transformations. -/
def gaugeTrans (ψ φ : P.Gauge) : P.Gauge where
  toDiffeomorph := ψ.toDiffeomorph.trans φ.toDiffeomorph
  proj_apply p := (φ.proj_apply _).trans (ψ.proj_apply p)
  map_smul g p :=
    (congrArg φ.toDiffeomorph (ψ.map_smul g p)).trans (φ.map_smul g (ψ.toDiffeomorph p))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Every gauge transformation has a pullback of every connection. -/
theorem exists_isPullback (φ : P.Gauge) (A : P.Connection) :
    ∃ A', P.IsPullback φ A' A :=
  ⟨⟨φ.pullback I A.1, PrincipalBundle.isConnection_comp_mfderiv P.isSmooth
    φ.toDiffeomorph.contMDiff φ.map_smul A.2⟩, rfl⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A gauge transformation is a bundle map that pulls `A` back to `φ^*A`. -/
theorem IsPullback.mem_connectionMaps {φ : P.Gauge} {A' A : P.Connection}
    (h : P.IsPullback φ A' A) :
    (φ.toDiffeomorph : P.bundle.E → P.bundle.E) ∈
      PrincipalBundle.connectionMaps (Q := P.bundle) (P := P.bundle) A.1 A'.1 :=
  ⟨φ.toDiffeomorph.contMDiff, φ.map_smul, fun q => (congrFun h q).symm⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The identity fixes every connection. -/
theorem IsPullback.refl (A : P.Connection) : P.IsPullback (gaugeRefl P) A A := by
  refine funext fun q => ?_
  show A.1 q = A.1 q ∘L mfderiv P.IQ P.IQ id q
  rw [mfderiv_id, ContinuousLinearMap.comp_id]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Pullbacks compose. -/
theorem IsPullback.trans {φ ψ χ : P.Gauge} {A'' A' A : P.Connection}
    (hχ : ∀ q, χ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q))
    (h : P.IsPullback φ A' A) (h' : P.IsPullback ψ A'' A') : P.IsPullback χ A'' A := by
  refine funext fun q => ?_
  show A''.1 q = A.1 (χ.toDiffeomorph q) ∘L mfderiv P.IQ P.IQ χ.toDiffeomorph q
  rw [show (χ.toDiffeomorph : P.bundle.E → P.bundle.E) = φ.toDiffeomorph ∘ ψ.toDiffeomorph from
      funext hχ, comp_mfderiv_comp (φ.toDiffeomorph.mdifferentiable (by simp))
      (ψ.toDiffeomorph.mdifferentiable (by simp)) A.1 q, congrFun h' q]
  exact congrArg (fun l : TangentSpace P.IQ (ψ.toDiffeomorph q) →L[ℝ] GroupLieAlgebra I G =>
    l ∘L mfderiv P.IQ P.IQ ψ.toDiffeomorph q) (congrFun h (ψ.toDiffeomorph q))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The inverse gauge transformation pulls back in the other direction. -/
theorem IsPullback.symm {φ : P.Gauge} {A' A : P.Connection} (h : P.IsPullback φ A' A) :
    P.IsPullback (gaugeSymm φ) A A' := by
  obtain ⟨B, hB⟩ := exists_isPullback (gaugeSymm φ) A'
  have hBA : P.IsPullback (gaugeRefl P) B A :=
    IsPullback.trans (φ := φ) (ψ := gaugeSymm φ)
      (fun q => (φ.toDiffeomorph.apply_symm_apply q).symm) h hB
  rwa [show B = A from Subtype.ext (Eq.trans hBA (Eq.symm (IsPullback.refl A)))] at hB

end SurfaceBundle

end ChernSimons
