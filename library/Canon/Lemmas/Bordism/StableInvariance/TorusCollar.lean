/-
The collar of the boundary of `D³ × S¹`.
-/
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Bordism.ThickenedCircle

/-!
# The collar of the boundary of `D³ × S¹`

## Main results

* `BordismB.torusCollar`: `(s, (u, θ)) ↦ ((1 + s) u, θ)`, a local diffeomorphism preserving
  orientation.
-/

open Set Function Filter Topology Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The reassociation `ℝ × (S² × S¹) ≅ (ℝ × S²) × S¹`. -/
def lineSphereCircleAssoc : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1)),
    (𝓘(ℝ, ℝ).prod (𝓡 2)).prod (𝓡 1)⟯ (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Circle
        where
  toEquiv := (Equiv.prodAssoc ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Circle).symm
  contMDiff_toFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The collar `(s, (u, θ)) ↦ ((1 + s) u, θ)` of the boundary of `D³ × S¹`. -/
def torusCollar (q : ℝ × SphereCircle.manifold.carrier) : EuclideanSpace ℝ (Fin 3) × Circle :=
  (Manifold.radial (q.1, (SphereCircle.prod q.2).1), (SphereCircle.prod q.2).2)

/-- The collar of the torus as a composite. -/
theorem torusCollar_eq : torusCollar = Prod.map Manifold.radial id ∘
    lineSphereCircleAssoc ∘
      Prod.map id SphereCircle.prod :=
  rfl

/-- The collar of the torus is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_torusCollar {q : ℝ × SphereCircle.manifold.carrier} (hq : -1 < q.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 1)) ∞ torusCollar q := by
  rw [torusCollar_eq]
  refine IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.1)
      (SphereCircle.prod.isLocalDiffeomorph q.2))
    (lineSphereCircleAssoc.isLocalDiffeomorph _)) ?_
  exact IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorphAt_radial hq)
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)

/-- The collar of the torus preserves orientation. -/
theorem preservesAt_torusCollar {q : ℝ × SphereCircle.manifold.carrier} (hq : -1 < q.1) :
    (Manifold.lineOrientation.prod SphereCircle.manifold.orientation).PreservesAt
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) torusCollar q := by
  rw [torusCollar_eq]
  let A := lineSphereCircleAssoc.symm
  let o₂ := Manifold.sphereOrientation 2
  have hA : (Manifold.lineOrientation.prod (o₂.prod Surface.circleOrientation)).Preserves
      ((Manifold.lineOrientation.prod o₂).prod Surface.circleOrientation)
      lineSphereCircleAssoc := by
    have h0 : ((Manifold.lineOrientation.prod o₂).prod Surface.circleOrientation).Preserves
        (Manifold.lineOrientation.prod (o₂.prod Surface.circleOrientation)) A :=
      Manifold.Orientation.preserves_prodAssoc _ _ _
    exact fun x => Manifold.Orientation.PreservesAt.of_comp_left (h0 _)
      ((Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (A.apply_symm_apply y).symm))
      (A.contMDiff.mdifferentiableAt (by simp))
      (lineSphereCircleAssoc.contMDiff.mdifferentiableAt (by simp))
  have h1 := Manifold.Orientation.PreservesAt.prodMap (p := q)
    (Manifold.Orientation.preservesAt_id Manifold.lineOrientation q.1)
    (SphereCircle.preserves_prod q.2) mdifferentiableAt_id
    (SphereCircle.prod.contMDiff.mdifferentiableAt (by simp))
  have hd1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1)))
      (Prod.map id SphereCircle.prod) q :=
    mdifferentiableAt_id.prodMap (SphereCircle.prod.contMDiff.mdifferentiableAt (by simp))
  refine Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.PreservesAt.prodMap (Manifold.preservesAt_radial two_pos hq)
      (Manifold.Orientation.preservesAt_id _ _) (Manifold.contMDiff_radial.mdifferentiableAt
        (by simp)) mdifferentiableAt_id)
    (Manifold.Orientation.PreservesAt.comp (hA _) h1
      (lineSphereCircleAssoc.contMDiff.mdifferentiableAt (by simp)) hd1)
    ((Manifold.contMDiff_radial.mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id) ?_
  exact (lineSphereCircleAssoc.contMDiff.mdifferentiableAt (by simp)).comp q hd1

/-- The collar of the torus is injective. -/
theorem injOn_torusCollar : InjOn torusCollar {q | -1 < q.1} := fun p hp q hq e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  dsimp only [torusCollar] at e1 e2
  have hs : p.1 = q.1 := by
    have hn := congrArg norm e1
    rw [Manifold.norm_radial (show -1 < p.1 from hp),
      Manifold.norm_radial (show -1 < q.1 from hq)] at hn
    linarith
  refine Prod.ext hs (SphereCircle.prod.injective (Prod.ext (Subtype.ext ?_) e2))
  rw [Manifold.radial, Manifold.radial] at e1
  simp only [hs] at e1
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (by linarith [show -1 < q.1 from hq]) e1

/-- The collar of the torus covers the complement of the core. -/
theorem exists_torusCollar_eq {p : EuclideanSpace ℝ (Fin 3) × Circle} (hp : p.1 ≠ 0) :
    ∃ y, torusCollar (‖p.1‖ - 1, y) = p :=
  ⟨SphereCircle.prod.symm (Schoenflies.sphereRetraction 2 p.1, p.2), by
    simp only [torusCollar, Diffeomorph.apply_symm_apply]
    exact Prod.ext (Manifold.radial_sub_one_retraction hp) rfl⟩

/-- The collar of the torus at parameter zero. -/
theorem torusCollar_zero (y : SphereCircle.manifold.carrier) : torusCollar (0, y) =
    (((SphereCircle.prod y).1 : EuclideanSpace ℝ (Fin 3)), (SphereCircle.prod y).2) := by
  simp [torusCollar, Manifold.radial]

end BordismB
