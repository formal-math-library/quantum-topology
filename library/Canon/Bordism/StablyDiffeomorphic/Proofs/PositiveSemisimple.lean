/-
Positive unitary theories are semisimple.
-/
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveAlgebra
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundRelations

/-!
# Positive unitary theories are semisimple

Euclidean space about the sphere and `ℝ³ × S¹` about `S² × S¹` are round models, so the pair of
pants in each gives a commutative algebra in every theory, which is semisimple when the theory is
unitary with positive definite forms.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.exists_commAlgebra_of_model`: the algebra of a round model.
* `BordismB.TQFT.IsPositiveUnitary.isSemisimple`: such theories are semisimple.
-/

open Set Filter Topology Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- Euclidean space as a round model about the sphere. -/
def ballModel {m : ℕ} (hm : 0 < m) : RoundModel (m + 1) (ClosedOrientedManifold.sphere m)
    (Manifold.Orientation.euclidean (m + 1)) where
  proj := id
  lift f := f
  collar := Manifold.radial
  isRadialCollar := isRadialCollar_radial hm
  continuous_proj := continuous_id
  proj_lift _ _ := rfl
  lift_congr h := h
  lift_id _ := rfl
  lift_comp _ _ _ := rfl
  isLocalDiffeomorphAt_lift h := h
  preservesAt_lift _ h := h
  preservesAt_neg_lift _ h := h
  collar_scale {s} y _ _ := by
    simp [Manifold.radial]

/-- Four-space as a round model about the three-sphere. -/
abbrev sphereModel : RoundModel 4 (ClosedOrientedManifold.sphere 3)
    (Manifold.Orientation.euclidean 4) :=
  ballModel (by norm_num)

/-- The collar of `D³ × S¹` read through an identification with `S² × S¹`. -/
def torusBand {Y : ClosedOrientedManifold 3} (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (p : ℝ × Y.carrier) :
    EuclideanSpace ℝ (Fin 3) × Circle :=
  torusCollar (p.1, (e.trans SphereCircle.prod.symm) p.2)

/-- The collar read through an orientation-preserving identification is a radial collar. -/
theorem isRadialCollar_torusBand {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    IsRadialCollar (L := Y) ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
      (fun p => ‖p.1‖) (torusBand e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := isRadialCollar_torusCollar
  set c := e.trans SphereCircle.prod.symm
  have hc : ∀ y, Y.orientation.PreservesAt SphereCircle.manifold.orientation c y := fun y =>
    Manifold.Orientation.PreservesAt.comp (f := ⇑e) (g := ⇑SphereCircle.prod.symm)
      (SphereCircle.preserves_prod.diffeomorph_symm _) (he y)
      (SphereCircle.prod.symm.contMDiff.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))
  have hb : torusBand e = torusCollar ∘ Prod.map id c := rfl
  refine ⟨h1, h2, fun p hp => ?_, fun p hp q hq h => ?_, fun p hp => ?_,
    fun p hp => h6 (p.1, c p.2) hp, fun a ha => ?_⟩
  · rw [hb]
    exact IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
        (c.isLocalDiffeomorph p.2))
      (h3 (p.1, c p.2) hp)
  · have := h4 (x₁ := (p.1, c p.2)) hp (x₂ := (q.1, c q.2)) hq h
    exact Prod.ext (congrArg Prod.fst this :) (c.injective (congrArg Prod.snd this :))
  · rw [hb]
    exact Manifold.Orientation.PreservesAt.comp (g := torusCollar)
      (h5 (p.1, c p.2) hp)
      (Manifold.Orientation.PreservesAt.prodMap (p := p)
        (Manifold.Orientation.preservesAt_id Manifold.lineOrientation p.1) (hc p.2)
        mdifferentiableAt_id (c.contMDiff.mdifferentiableAt (by simp)))
      ((h3 (p.1, c p.2) hp).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap (c.contMDiff.mdifferentiableAt (by simp)))
  · obtain ⟨q, hq, rfl⟩ := h7 a ha
    exact ⟨(q.1, c.symm q.2), hq, by simp [hb]⟩

/-- `ℝ³ × S¹` as a round model about a copy of `S² × S¹`. -/
def torusModel {Y : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    RoundModel (X := EuclideanSpace ℝ (Fin 3) × Circle) (I := (𝓡 3).prod (𝓡 1)) 3 Y
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) where
  proj := Prod.fst
  lift f := Prod.map f id
  collar := torusBand e
  isRadialCollar := isRadialCollar_torusBand he
  continuous_proj := continuous_fst
  proj_lift _ _ := rfl
  lift_congr h := Prod.ext h rfl
  lift_id _ := rfl
  lift_comp _ _ _ := rfl
  isLocalDiffeomorphAt_lift h :=
    IsLocalDiffeomorphAt.prodMap h ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)
  preservesAt_lift hd h :=
    Manifold.Orientation.PreservesAt.prodMap h (Manifold.Orientation.preservesAt_id _ _) hd
      mdifferentiableAt_id
  preservesAt_neg_lift hd h := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap h (Manifold.Orientation.preservesAt_id _ _) hd
      mdifferentiableAt_id
  collar_scale {s} y _ _ := by
    simp [torusBand, torusCollar, Manifold.radial]

variable {m n : ℕ} [NeZero n] {Y : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  [BoundarylessManifold I X] {o : Manifold.Orientation I X}

section Algebra

variable (M : RoundModel n Y o) (hn : 2 ≤ n) {W : BordismB (ClosedOrientedManifold.empty m) Y}
  {P : BordismB (Y.sum Y) Y}
  (hW : M.Realises W (Metric.closedBall 0 1) isEmptyElim (M.boundary id))
  (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
    (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id))

include hn hW hP

open Functor.LaxMonoidal

open scoped TensorProduct

universe u in
/-- **The ball and the pair of pants of a round model give a commutative algebra.** -/
theorem exists_commAlgebra_of_model {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
      φ ((ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ Y)).hom (1 : k)) = 1 ∧
        ∀ x y : Z.obj Y,
          φ ((μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = φ x * φ y :=
  exists_commAlgebra Z _ _ (M.pants_unit hn hW hP)
    ((Hom.ofDiffeo_comp_mk P _ _).trans (M.pants_comm hn hP))
    ((congrArg (fun t => Hom.comp t _) (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).trans
      (M.pants_rotate hn hP))

/-- **The ball and the pair of pants of a round model give a semisimple algebra.** -/
theorem exists_semisimpleAlgebra_of_model (Z : TQFT m (ModuleCat.{0} ℂ))
    {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
    (hu : Z.IsPositiveUnitary h) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (φ : Z.obj Y ≃ₗ[ℂ] R),
      φ ((ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ Y)).hom (1 : ℂ)) = 1 ∧
        (∀ x y : Z.obj Y,
          φ ((μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[ℂ] y)) =
            φ x * φ y) ∧
        IsSemisimpleRing R :=
  exists_semisimpleAlgebra Z hu (M.pants_unit hn hW hP)
    ((Hom.ofDiffeo_comp_mk P _ _).trans (M.pants_comm hn hP))
    ((congrArg (fun t => Hom.comp t _) (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).trans
      (M.pants_rotate hn hP))
    (M.pants_frobenius hn hW hP)

end Algebra

section Ball

variable (hm : 0 < m)

/-- The parametrisations of the unit sphere by embeddings of the ball. -/
theorem ballModel_boundary
    (γ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (z : (ClosedOrientedManifold.sphere m).carrier) : (ballModel hm).boundary γ z = γ z.1 := by
  show γ (Manifold.radial (0, z)) = γ z.1
  simp [Manifold.radial]

/-- The standard ball is the ball of the round model. -/
theorem realises_of_isStandardBall
    {W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))} (h : IsStandardBall W ι) :
    (ballModel hm).Realises W (Metric.closedBall 0 1) isEmptyElim ((ballModel hm).boundary id) :=
  ⟨ι, h.1, h.2.1, fun x => isEmptyElim x,
    fun z => (h.2.2 z).trans (ballModel_boundary hm id z).symm⟩

/-- The standard ball minus two balls is the pair of pants of the round model. -/
theorem realises_of_isStandardBallMinusTwoBalls
    {P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m)} {ι : P.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (h : IsStandardBallMinusTwoBalls P ι) :
    (ballModel hm).Realises P (pants (m + 1))
      (Sum.elim ((ballModel hm).boundary (hom (pt (-(1 / 2))) (1 / 4)))
        ((ballModel hm).boundary (hom (pt (1 / 2)) (1 / 4)))) ((ballModel hm).boundary id) := by
  obtain ⟨hd, hr, hl, hr₂, ho⟩ := h
  refine ⟨ι, hd, hr, fun x => ?_, fun z => (ho z).trans (ballModel_boundary hm id z).symm⟩
  rcases x with z | z
  · exact (hl z).trans (ballModel_boundary hm (hom (pt (-(1 / 2))) (1 / 4)) z).symm
  · exact (hr₂ z).trans (ballModel_boundary hm (hom (pt (1 / 2)) (1 / 4)) z).symm

end Ball

section Torus

variable {Y : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)

/-- The parametrisations of the torus by embeddings of the ball. -/
theorem torusModel_boundary (γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : Y.carrier) : (torusModel he).boundary γ y = (γ (e y).1, (e y).2) := by
  show Prod.map γ id (torusBand e (0, y)) = _
  simp [torusBand, torusCollar, Manifold.radial]

/-- The thickened circle is the ball of the round model. -/
theorem realises_of_isThickenedCircle {W : BordismB (ClosedOrientedManifold.empty 3) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (h : IsThickenedCircle W e ι) :
    (torusModel he).Realises W (Metric.closedBall 0 1) isEmptyElim ((torusModel he).boundary id) :=
  ⟨ι, h.1, h.2.1.trans (prod_univ (β := Circle)), fun x => isEmptyElim x,
    fun y => (h.2.2 y).trans (torusModel_boundary he id y).symm⟩

/-- The pair of pants times the circle is the pair of pants of the round model. -/
theorem realises_of_isPantsTimesCircle {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (h : IsPantsTimesCircle P e ι) :
    (torusModel he).Realises P (pants 3)
      (Sum.elim ((torusModel he).boundary (hom (pt (-(1 / 2))) (1 / 4)))
        ((torusModel he).boundary (hom (pt (1 / 2)) (1 / 4)))) ((torusModel he).boundary id) := by
  obtain ⟨hd, hr, hl, hr₂, ho⟩ := h
  refine ⟨ι, hd, hr.trans (prod_univ (β := Circle)), fun x => ?_,
    fun y => (ho y).trans (torusModel_boundary he id y).symm⟩
  rcases x with z | z
  · exact (hl z).trans (torusModel_boundary he (hom (pt (-(1 / 2))) (1 / 4)) z).symm
  · exact (hr₂ z).trans (torusModel_boundary he (hom (pt (1 / 2)) (1 / 4)) z).symm

end Torus

end HandleCalculus.RoundAlgebra

namespace TQFT

open HandleCalculus.RoundAlgebra

/-- **A unitary theory with positive definite forms is semisimple.** -/
theorem IsPositiveUnitary.isSemisimple {Z : TQFT 3 (ModuleCat.{0} ℂ)}
    {h : ∀ S : ClosedOrientedManifold 3, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
    (hu : Z.IsPositiveUnitary h) :
    Z.IsSemisimple :=
  ⟨fun _ _ _ _ hW hP => exists_semisimpleAlgebra_of_model (ballModel (by norm_num)) (by norm_num)
      (realises_of_isStandardBall _ hW) (realises_of_isStandardBallMinusTwoBalls _ hP) Z hu,
    fun _ _ _ _ _ _ he hW hP => exists_semisimpleAlgebra_of_model (torusModel he) (by norm_num)
      (realises_of_isThickenedCircle he hW) (realises_of_isPantsTimesCircle he hP) Z hu⟩

end TQFT

end BordismB
