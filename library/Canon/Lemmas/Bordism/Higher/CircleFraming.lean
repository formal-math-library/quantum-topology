import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The tangent framing of the abstract circle

The unit circle of the complex plane, charted over the half-line, is framed by the velocity of
its counterclockwise rotation: the number `v` goes to `v` times that velocity.  The embedding
`z ↦ (re z / 8, 1/2 + im z / 8)` onto the circle of radius `1/8` carries this framing to the
framing of the framed circle `HigherBord.PBordStrGamma.circle`, which is by the counterclockwise
unit tangent vector.  This file also reads off the two equations that a triple of the graph of
the framed circle satisfies.

## Main definitions

* `HigherBord.circleTangentFraming`: the framing of the abstract circle.
-/

open scoped ContDiff Manifold Simplicial
open CategoryTheory Opposite Bundle Module

namespace HigherBord

section Diffeo

variable {E₁ E₂ H₁ H₂ N₁ N₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [TopologicalSpace N₂] [ChartedSpace H₂ N₂]

/-- The differential of the inverse of a diffeomorphism inverts its differential. -/
theorem mfderiv_symm_mfderiv (Φ : N₁ ≃ₘ^∞⟮I₁, I₂⟯ N₂) (x : N₁) (v : TangentSpace I₁ x) :
    (mfderiv I₂ I₁ Φ.symm (Φ x) (mfderiv I₁ I₂ Φ x v) : E₁) = v := by
  have h1 : MDifferentiableAt I₁ I₂ Φ x := Φ.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I₂ I₁ Φ.symm (Φ x) :=
    Φ.symm.contMDiff.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp x h2 h1
  have h4 : (Φ.symm ∘ Φ) = id := funext Φ.symm_apply_apply
  rw [h4, mfderiv_id] at h3
  exact (congrArg (fun L : E₁ →L[ℝ] E₁ => L v) h3).symm

/-- The inverse of the differential of a diffeomorphism is the differential of its inverse. -/
theorem mfderivToContinuousLinearEquiv_symm_apply (Φ : N₁ ≃ₘ^∞⟮I₁, I₂⟯ N₂) (x : N₁)
    (w : TangentSpace I₂ (Φ x)) :
    ((Φ.mfderivToContinuousLinearEquiv (by simp) x).symm w : E₁) =
      mfderiv I₂ I₁ Φ.symm (Φ x) w := by
  have h1 := mfderiv_symm_mfderiv Φ x ((Φ.mfderivToContinuousLinearEquiv (by simp) x).symm w)
  have h2 : mfderiv I₁ I₂ Φ x ((Φ.mfderivToContinuousLinearEquiv (by simp) x).symm w) = w :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply w
  rw [h2] at h1
  exact h1.symm

end Diffeo

/-! ### The framing -/

/-- The counterclockwise framing of the unit circle, charted over the half-line: the number
`v` goes to `v` times the velocity of the counterclockwise rotation. -/
noncomputable def circleTangentFraming (y : Manifold.OverHalfSpace 1 Circle) :
    EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) y :=
  ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.equiv
      (Surface.circleFrame ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y))
      (Equiv.refl _)).trans
    ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.mfderivToContinuousLinearEquiv
      (by simp) y).symm.toLinearEquiv

/-- The differential of the identity map to the circle carries the framing to the multiples of
the velocity of the rotation. -/
theorem mfderiv_symm_circleTangentFraming (y : Manifold.OverHalfSpace 1 Circle)
    (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) (𝓡 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y
        (circleTangentFraming y v) =
      v 0 • Surface.circleTangent ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y) := by
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp
  have h1 : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.equiv
      (Surface.circleFrame ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y))
      (Equiv.refl _) v =
      v 0 • Surface.circleTangent ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y) := by
    conv_lhs => rw [hv]
    rw [map_smul]
    have h2 := Basis.equiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0
      (Surface.circleFrame ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y))
      (Equiv.refl _)
    rw [OrthonormalBasis.coe_toBasis] at h2
    rw [h2, Surface.circleFrame_apply]
  rw [← h1]
  exact ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.mfderivToContinuousLinearEquiv
      (by simp) y).apply_symm_apply _

/-- The framing, in terms of the differential of the identity map from the circle. -/
theorem circleTangentFraming_apply (y : Manifold.OverHalfSpace 1 Circle)
    (v : EuclideanSpace ℝ (Fin 1)) :
    (circleTangentFraming y v : EuclideanSpace ℝ (Fin 1)) =
      v 0 • mfderiv (𝓡 1) (𝓡∂ 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞)
        ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)
        (Surface.circleTangent ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)) := by
  have h1 := mfderiv_symm_mfderiv (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y
    (circleTangentFraming y v)
  rw [mfderiv_symm_circleTangentFraming] at h1
  rw [← h1]
  exact map_smul _ _ _

/-- The framing of the circle is continuous, also after multiplication by a number `c`. -/
theorem continuous_circleTangentFraming_smul (c : ℝ) :
    Continuous fun q : Manifold.OverHalfSpace 1 Circle × EuclideanSpace ℝ (Fin 1) =>
      (⟨q.1, circleTangentFraming q.1 (c • q.2)⟩ :
        TangentBundle (𝓡∂ 1) (Manifold.OverHalfSpace 1 Circle)) := by
  have h1 : Continuous fun y : Manifold.OverHalfSpace 1 Circle =>
      tangentMap (𝓡 1) (𝓡∂ 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞)
        (⟨(Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y,
          Surface.circleTangent ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)⟩ :
          TangentBundle (𝓡 1) Circle) :=
    ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.continuous_tangentMap
      (by simp)).comp (Surface.continuous_circleTangent.comp
        (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.continuous)
  have h2 : Continuous fun y : Manifold.OverHalfSpace 1 Circle =>
      (⟨y, circleTangentFraming y (EuclideanSpace.single 0 1)⟩ :
        TangentBundle (𝓡∂ 1) (Manifold.OverHalfSpace 1 Circle)) := by
    refine h1.congr fun y => ?_
    refine Manifold.tangentBundle_mk_eq (𝓡∂ 1)
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).apply_symm_apply y) ?_
    have h3 := circleTangentFraming_apply y (EuclideanSpace.single 0 1)
    rw [show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 by simp, one_smul] at h3
    exact h3.symm
  have h4 : Continuous fun q : Manifold.OverHalfSpace 1 Circle × EuclideanSpace ℝ (Fin 1) =>
      (⟨q.1, (c * q.2 0) • circleTangentFraming q.1 (EuclideanSpace.single 0 1)⟩ :
        TangentBundle (𝓡∂ 1) (Manifold.OverHalfSpace 1 Circle)) := by
    rw [← continuousOn_univ]
    exact Manifold.continuousOn_tangent_smul (I := 𝓡∂ 1) (p := Prod.fst)
      (σ := fun q : Manifold.OverHalfSpace 1 Circle × EuclideanSpace ℝ (Fin 1) =>
        circleTangentFraming q.1 (EuclideanSpace.single 0 1))
      (h2.comp continuous_fst).continuousOn
      (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        continuous_snd)).continuousOn
  refine h4.congr fun q => ?_
  rw [← map_smul]
  congr 2
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp

/-- The framing of the circle is continuous. -/
theorem continuous_circleTangentFraming :
    Continuous fun q : Manifold.OverHalfSpace 1 Circle × EuclideanSpace ℝ (Fin 1) =>
      (⟨q.1, circleTangentFraming q.1 q.2⟩ :
        TangentBundle (𝓡∂ 1) (Manifold.OverHalfSpace 1 Circle)) := by
  have h := continuous_circleTangentFraming_smul 1
  simpa using h

/-- The differential of the embedding of the circle carries the framing to the multiples of
the position vector turned counterclockwise by a right angle. -/
theorem mfderiv_circleEmbedding_circleTangentFraming (y : Manifold.OverHalfSpace 1 Circle)
    (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y
        (circleTangentFraming y v) =
      (fun _ =>
        -(v 0 * (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).im / 8),
        fun _ =>
          v 0 * (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).re /
            8) := by
  rw [mfderiv_circleEmbedding, mfderiv_symm_circleTangentFraming, map_smul,
    Surface.mfderiv_coe_circleTangent]
  refine (circleScaleLinear_apply _).trans ?_
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
  · show (v 0 • (Complex.I *
      (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ))).re / 8 = _
    simp
    ring
  · show (v 0 • (Complex.I *
      (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ))).im / 8 = _
    simp

/-! ### The graph of the framed circle -/

/-- A point of the circle, a vector orthogonal to the radius through it, and the value of the
framing form on the vector form a triple of the graph of the framed circle. -/
theorem mem_graph_circle_of_eq {x : Total 1 1 0} (hx : x ∈ circleSet)
    {u : (Fin 1 → ℝ) × (Fin 1 → ℝ)}
    (hu : x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0 = 0) {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v 0 = 64 * (x.1 0 * u.2 0 - (x.2.1 0 - 1 / 2) * u.1 0)) :
    ((x.toInf, (extendZero 1 u.1, u.2)),
      (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ PBordStrGamma.circle.1.2 0 := by
  refine ⟨⟨(x, u), hx, (mem_verticalSpace_circleSet hx u).2 hu⟩, Prod.ext rfl ?_⟩
  show StrSimplex.circle.total _ = _
  rw [StrSimplex.circle_total]
  congr 1
  ext j
  rw [circleFraming_apply, Fin.fin_one_eq_zero j]
  exact hv.symm

/-- The abstract circle, its embedding and its framing give triples of the graph of the framed
circle: the framing of the bordism sends the image of `circleTangentFraming y v` under the
differential of the embedding to `v`. -/
theorem mem_graph_circle_circleTangentFraming (y : Manifold.OverHalfSpace 1 Circle)
    (v : EuclideanSpace ℝ (Fin 1)) :
    ((Total.toInf ((circleEmbedding y).1, (circleEmbedding y).2, ExtSimplex.vertex 0),
        (extendZero 1 (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y
            (circleTangentFraming y v)).1,
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y
            (circleTangentFraming y v)).2)),
      (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ PBordStrGamma.circle.1.2 0 := by
  rw [mfderiv_circleEmbedding_circleTangentFraming]
  set z : ℂ := (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ)
  have hz : z.re * z.re + z.im * z.im = 1 := by
    have h := Circle.normSq_coe ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)
    rwa [Complex.normSq_apply] at h
  refine mem_graph_circle_of_eq (circleEmbedding_mem y) ?_ ?_
  · show z.re / 8 * -(v 0 * z.im / 8) + (1 / 2 + z.im / 8 - 1 / 2) * (v 0 * z.re / 8) = 0
    ring
  · show v 0 = 64 * (z.re / 8 * (v 0 * z.re / 8) - (1 / 2 + z.im / 8 - 1 / 2) *
      -(v 0 * z.im / 8))
    linear_combination (-v 0) * hz

/-- A triple of the graph of the framed circle consists of a point of the circle, a vector, and
the value of the framing form on the vector. -/
theorem eq_of_mem_graph_circle {r : ℕ} {c D : (Fin r → ℝ) × (Fin 1 → ℝ)} {s : PUnit}
    {v : EuclideanSpace ℝ (Fin 1)}
    (h : ((Total.toInf ((c.1, c.2, ExtSimplex.vertex 0) : Total r 1 0), (extendZero r D.1, D.2)),
      (⟨s, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ PBordStrGamma.circle.1.2 0) :
    extendZero r c.1 0 ^ 2 + (c.2 0 - 1 / 2) ^ 2 = 1 / 64 ∧
      v 0 = 64 * (extendZero r c.1 0 * D.2 0 - (c.2 0 - 1 / 2) * extendZero r D.1 0) := by
  obtain ⟨q, hq⟩ := h
  have hY : q.1.1.toInf = Total.toInf ((c.1, c.2, ExtSimplex.vertex 0) : Total r 1 0) :=
    congrArg (fun z => z.1.1) hq
  have hw : ((extendZero 1 q.1.2.1, q.1.2.2) : (ℕ → ℝ) × (Fin 1 → ℝ)) = (extendZero r D.1, D.2) :=
    congrArg (fun z => z.1.2) hq
  have hv : StrSimplex.circle.total q = ⟨s, v⟩ := congrArg (fun z => z.2) hq
  rw [StrSimplex.circle_total] at hv
  have hv' : circleFraming q.1.1 q.1.2 = v := by
    cases s
    exact eq_of_heq (TotalSpace.mk.inj hv).2
  have e1 : q.1.1.1 0 = extendZero r c.1 0 := congrFun (congrArg Prod.fst hY) 0
  have e2 : q.1.1.2.1 0 = c.2 0 := congrFun (congrArg (fun z => z.2.1) hY) 0
  have e3 : q.1.2.1 0 = extendZero r D.1 0 := congrFun (congrArg Prod.fst hw) 0
  have e4 : q.1.2.2 0 = D.2 0 := congrFun (congrArg Prod.snd hw) 0
  have hx : q.1.1.1 0 ^ 2 + (q.1.1.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := q.2.1
  rw [e1, e2] at hx
  refine ⟨hx, ?_⟩
  rw [← hv', circleFraming_apply, e1, e2, e3, e4]

end HigherBord
