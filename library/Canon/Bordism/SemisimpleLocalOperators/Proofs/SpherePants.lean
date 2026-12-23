/-
The sphere algebras of positive unitary theories are semisimple.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.LiftTheory
import Canon.Bordism.SemisimpleLocalOperators.SphereAlgebra
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveSemisimple
import Canon.Bordism.UnitaryTQFT

/-!
# The sphere algebra of a positive unitary theory

The product `S² × ℝ²` about `S² × S¹` is a round model over the plane, so `S²` times the disc and
the pair of pants gives a semisimple algebra in a unitary theory with positive definite forms.

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.tubeModel`: `S² × ℝ²` as a round model.

## Main results

* `BordismB.TQFT.IsPositiveUnitary.hasSemisimpleSphereAlgebra`: such theories have a semisimple
  sphere algebra.
* `BordismB.HandleCalculus.SquareFree.hasSemisimpleSphereAlgebra_liftTQFT`: so have their lifts.
-/

open Set Filter Topology Function CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

namespace HandleCalculus.RoundAlgebra

variable {Y : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- The collar of `S² × D²` read through an identification with `S² × S¹`. -/
def tubeBand (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (p : ℝ × Y.carrier) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  SphereDiscModel.collar (p.1, (e.trans SphereCircle.prod.symm) p.2)

/-- The collar in coordinates. -/
theorem tubeBand_apply {t : ℝ} (ht : -1 < t) (y : Y.carrier) :
    tubeBand e (t, y) =
      ((e y).1, (1 + t) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) := by
  rw [tubeBand, SphereDiscModel.collar_eq ht]
  simp [Manifold.CircleSurgery.circleVector]

/-- `S² × ℝ²` as a round model about a copy of `S² × S¹`. -/
def tubeModel (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    RoundModel (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (I := (𝓡 2).prod (𝓡 2)) 2 Y
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) where
  proj := Prod.snd
  lift f := Prod.map id f
  collar := tubeBand e
  isRadialCollar := by
    have hs : ∀ z, ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).PreservesAt
        SphereCircle.manifold.orientation SphereCircle.prod.symm z := by
      intro z
      have h := Manifold.Orientation.Preserves.diffeomorph_symm (f := SphereCircle.prod)
        SphereCircle.preserves_prod
      exact h z
    have hg : ∀ y, Y.orientation.PreservesAt SphereCircle.manifold.orientation
        (e.trans SphereCircle.prod.symm) y := by
      intro y
      have h := Manifold.Orientation.PreservesAt.comp (hs (e y)) (he y)
        (SphereCircle.prod.symm.contMDiff.mdifferentiable (by simp) (e y))
        (e.contMDiff.mdifferentiable (by simp) y)
      exact h
    obtain ⟨hcont, hcomp, hsm, hinj, hpres, hnorm, hcov⟩ := isRadialCollar_discCollar
    let G := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr (e.trans SphereCircle.prod.symm)
    refine ⟨hcont, hcomp, fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_,
      fun p hp => hnorm (p.1, (e.trans SphereCircle.prod.symm) p.2) hp, fun a ha => ?_⟩
    · obtain ⟨Φ, hx, hΦ⟩ := hsm (p.1, (e.trans SphereCircle.prod.symm) p.2) hp
      exact ⟨{  toPartialEquiv := G.toEquiv.transPartialEquiv Φ.toPartialEquiv
                open_source := Φ.open_source.preimage G.continuous
                open_target := Φ.open_target
                contMDiffOn_toFun :=
                  Φ.contMDiffOn_toFun.comp G.contMDiff.contMDiffOn (fun _ h => h)
                contMDiffOn_invFun :=
                  G.symm.contMDiff.comp_contMDiffOn Φ.contMDiffOn_invFun },
        hx, fun q hq => @hΦ (G q) hq⟩
    · have hp' : |p.1| < 1 / 2 := hp
      have hq' : |q.1| < 1 / 2 := hq
      have key := @hinj (p.1, (e.trans SphereCircle.prod.symm) p.2) hp'
        (q.1, (e.trans SphereCircle.prod.symm) q.2) hq' hpq
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 key
      exact Prod.ext h₁ ((e.trans SphereCircle.prod.symm).injective h₂)
    · exact Manifold.Orientation.PreservesAt.comp (hpres (G p) hp)
        (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
          (hg p.2) mdifferentiableAt_id
          ((e.trans SphereCircle.prod.symm).contMDiff.mdifferentiable (by simp) p.2))
        ((hsm (G p) hp).mdifferentiableAt (by simp))
        (G.contMDiff.mdifferentiable (by simp) p)
    · obtain ⟨q, hq, hqa⟩ := hcov a ha
      have hq' : |q.1| < 1 / 2 := hq
      exact ⟨(q.1, (e.trans SphereCircle.prod.symm).symm q.2), hq',
        (congrArg (fun y => SphereDiscModel.collar (q.1, y))
          ((e.trans SphereCircle.prod.symm).apply_symm_apply q.2)).trans hqa⟩
  continuous_proj := continuous_snd
  proj_lift _ _ := rfl
  lift_congr h := Prod.ext rfl h
  lift_id _ := rfl
  lift_comp _ _ _ := rfl
  isLocalDiffeomorphAt_lift h :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph _) h
  preservesAt_lift hd h :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) h
      mdifferentiableAt_id hd
  preservesAt_neg_lift hd h := by
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) h
      mdifferentiableAt_id hd
  collar_scale {s} y hs hs' := by
    rw [tubeBand_apply (by norm_num), tubeBand_apply (by linarith), add_zero, one_smul,
      add_sub_cancel]
    rfl

/-- The parametrisations of the boundaries of tubes. -/
theorem tubeModel_boundary (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (y : Y.carrier) :
    (tubeModel he).boundary γ y =
      ((e y).1, γ (Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) := by
  show Prod.map id γ (tubeBand e (0, y)) = _
  rw [tubeBand_apply (by norm_num), add_zero, one_smul]
  rfl

/-- The sphere times the disc in its model. -/
theorem realises_sphereTimesDisc (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {W : BordismB (ClosedOrientedManifold.empty 3) Y}
    {ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hW : IsSphereTimesDisc W e ι) :
    (tubeModel he).Realises W (Metric.closedBall 0 1) isEmptyElim ((tubeModel he).boundary id) :=
  ⟨ι, hW.1, hW.2.1.trans univ_prod, fun x => isEmptyElim x,
    fun y => (hW.2.2 y).trans (tubeModel_boundary he id y).symm⟩

/-- The sphere times the pair of pants in its model. -/
theorem realises_sphereTimesPants (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hP : IsSphereTimesPants P e ι) :
    (tubeModel he).Realises P (pants 2)
      (Sum.elim ((tubeModel he).boundary (hom (pt (-(1 / 2))) (1 / 4)))
        ((tubeModel he).boundary (hom (pt (1 / 2)) (1 / 4)))) ((tubeModel he).boundary id) := by
  obtain ⟨hd, hr, hl, hr', ho⟩ := hP
  refine ⟨ι, hd, hr.trans univ_prod, fun x => ?_,
    fun y => (ho y).trans (tubeModel_boundary he id y).symm⟩
  rcases x with z | z
  · exact (hl z).trans (tubeModel_boundary he (hom (pt (-(1 / 2))) (1 / 4)) z).symm
  · exact (hr' z).trans (tubeModel_boundary he (hom (pt (1 / 2)) (1 / 4)) z).symm

end HandleCalculus.RoundAlgebra

namespace TQFT

open HandleCalculus.RoundAlgebra

/-- **The sphere algebra of a unitary theory with positive definite forms is semisimple.** -/
theorem IsPositiveUnitary.hasSemisimpleSphereAlgebra {Z : TQFT 3 (ModuleCat.{0} ℂ)}
    {h : ∀ S : ClosedOrientedManifold 3, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
    (hu : Z.IsPositiveUnitary h) :
    Z.HasSemisimpleSphereAlgebra := fun _ _ _ _ _ _ he hW hP =>
  exists_semisimpleAlgebra_of_model (tubeModel he) le_rfl
    (realises_sphereTimesDisc he hW) (realises_sphereTimesPants he hP) Z hu

end TQFT

namespace HandleCalculus.SquareFree

/-- The lift of a theory with semisimple sphere algebra has one. -/
theorem hasSemisimpleSphereAlgebra_liftTQFT {Z : TQFT 3 (ModuleCat.{0} ℂ)}
    (hZ : Z.HasSemisimpleSphereAlgebra) : (liftTQFT.{u} Z).HasSemisimpleSphereAlgebra :=
  fun Y e W ι P ι' he hW hP =>
    exists_lift_algebra (m₂ := TensorProduct.curry (μ Z.toFunctor _ _ ≫
      Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom) (hZ Y e W ι P ι' he hW hP)

end HandleCalculus.SquareFree

end BordismB
