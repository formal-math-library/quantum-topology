/-
The product of the circle and the two-sphere as the normalisation of closed values.
-/
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.Bordism.BentCylinderLoop
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold3.Models.Standard

/-!
# The product of the circle and the two-sphere

The product of the circle and the two-sphere is a loop of slices over the sphere, so in the
bordism category it is the coevaluation of the sphere, the exchange, and the evaluation.  Its
fundamental group is infinite cyclic, so the gauge theory of every finite group gives it `1`.

## Main results

* `FusionFieldTheory.exists_circleSphere`: one closed connected manifold with both properties.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory
open Set Function Manifold BordismB

noncomputable section

namespace FusionFieldTheory

/-- A loop of slices over a surface is, in the bordism category, the coevaluation of the surface,
the exchange, and the evaluation. -/
theorem mk_toBordism_eq_of_loop (L : ClosedOrientedManifold 2) {M : ClosedOrientedManifold 3}
    {E : ℝ × L.carrier → M.carrier}
    (hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ E)
    (hor : (lineOrientation.prod L.orientation).Preserves M.orientation E)
    (hiff : ∀ (s s' : ℝ) (x x' : L.carrier),
      E (s, x) = E (s', x') ↔ x = x' ∧ ∃ j : ℤ, s - s' = 2 * j)
    (hsurj : Surjective E) :
    (Hom.mk M.toBordism : ClosedOrientedManifold.empty 2 ⟶ _) =
      η_ L L.reverse ≫ (β_ L L.reverse).hom ≫ ε_ L L.reverse := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hg := isGluing_bentCylinder_loop (M := L) (X := M.toBordism)
    (E := fun p => Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞ (E p))
    (fun p => ClosedOrientedManifold.isLocalDiffeomorphAt_into_toBordism (hloc p))
    (fun p => ClosedOrientedManifold.preservesAt_into_toBordism (hor p)
      ((hloc p).mdifferentiableAt (by simp)))
    (fun s s' x x' => (EquivLike.injective _).eq_iff.trans (hiff s s' x x'))
    ((EquivLike.surjective _).comp hsurj) hβ
  rw [← Hom.mk_bendOut_relabelIn_sumComm]
  exact (Hom.mk_comp_mk_eq_of_isGluing hg).symm

/-- The gauge theory of a finite group gives the product of the circle and a simply connected
manifold without boundary the value `1`. -/
theorem partitionFunction_circle_prod {n : ℕ} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [SimplyConnectedSpace S]
    (G : Type) [Group G] [Finite G] : FiniteGauge.partitionFunction G (Circle × S) = 1 := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) (Circle × S) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin n)) S
  have : LocallyPathConnectedSpace (Circle × S) :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) _
  have hX : SemilocallySimplyConnected (Circle × S) :=
    ChartedSpace.semilocallySimplyConnected
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) _
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  have hcard : Nat.card (FundamentalGroup (Circle × S) (1, x) →* G) = Nat.card G :=
    Nat.card_congr ((((FundamentalGroup.fstMulEquiv (1 : Circle) x).trans
      (Circle.fundamentalGroupEquiv 1)).monoidHomCongrLeftEquiv).trans (zpowersHom G).symm)
  rw [FiniteGauge.partitionFunction_eq_card_div_card hX ((1, x) : Circle × S), hcard,
    div_self (by exact_mod_cast (Nat.card_pos (α := G)).ne')]

/-- **The normalising manifold.**  One closed connected oriented three-manifold is, in the
bordism category, the loop over the two-sphere and has, for every finite group, `1` as the value of
the gauge theory. -/
theorem exists_circleSphere :
    ∃ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier ∧
      (∀ (G : Type) [Group G] [Finite G], FiniteGauge.partitionFunction G M.carrier = 1) ∧
      (Hom.mk M.toBordism : ClosedOrientedManifold.empty 2 ⟶ _) =
        η_ (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.sphere 2).reverse ≫
          (β_ (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.sphere 2).reverse).hom ≫
            ε_ (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.sphere 2).reverse := by
  let D := Manifold.OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞
  let ψ := Manifold3.CircleSphere.ofProd.trans D
  let M : ClosedOrientedManifold 3 :=
    { carrier := Manifold.OverEuclidean 3 Manifold3.CircleSphere
      orientation :=
        Manifold.OverEuclidean.orientation 3 Manifold3.CircleSphere.orientation }
  have hψ : (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)).Preserves
      M.orientation ψ :=
    Manifold3.CircleSphere.preserves_ofProd.diffeomorph_trans (ModelChange.preserves_equiv _ _ _)
  refine ⟨M, ?_, fun G _ _ => ?_, ?_⟩
  · have := Manifold3.CircleSphere.connectedSpace
    exact D.surjective.connectedSpace D.continuous
  · have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere le_rfl
    refine Eq.trans ?_ (partitionFunction_circle_prod (n := 2)
      (S := (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) G)
    exact FiniteGauge.PrincipalBundleB.finsum_isoClass_eq_of_homeomorph ψ.toHomeomorph.symm
      _ _ (fun _ => rfl) (fun _ => rfl)
  · let L : ClosedOrientedManifold 2 :=
      { carrier := (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        orientation := Manifold.sphereOrientation 2 }
    let u : ℝ × L.carrier → Circle × L.carrier := fun p => (Circle.exp (Real.pi * p.1), p.2)
    have hu : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) ∞ u := fun p =>
      (isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero p.1).prodMap
        ((Diffeomorph.refl (𝓡 2) L.carrier ∞).isLocalDiffeomorph p.2)
    have huo : (lineOrientation.prod L.orientation).Preserves
        (Surface.circleOrientation.prod L.orientation) u := by
      intro p
      have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1)
          (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
        (isLocalDiffeomorph_circleExp_mul (n := ∞) Real.pi_ne_zero p.1).mdifferentiableAt
          (by simp)
      have hpi : lineOrientation.PreservesAt Surface.circleOrientation
          (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
        (Surface.preserves_circleExp _).comp
          (preservesAt_lineOrientation_of_deriv_pos (by simp [Real.pi_pos]))
          (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero)
          (((differentiable_id.const_mul Real.pi) p.1).mdifferentiableAt)
      exact Orientation.PreservesAt.prodMap hpi (Orientation.preservesAt_id _ _) hexp
        mdifferentiableAt_id
    refine mk_toBordism_eq_of_loop L (E := fun p => ψ (u p))
      (fun p => (hu p).comp _ _ (ψ.isLocalDiffeomorph _))
      (fun p => (hψ _).comp (huo p) (ψ.mdifferentiable (by simp) _)
        ((hu p).mdifferentiableAt (by simp))) (fun s s' x x' => ?_) fun y => ?_
    · rw [EmbeddingLike.apply_eq_iff_eq]
      refine Prod.mk_inj.trans (and_comm.trans (and_congr Iff.rfl ?_))
      rw [Circle.exp_eq_exp]
      refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
      · refine mul_left_cancel₀ Real.pi_ne_zero ?_
        linear_combination h
      · linear_combination Real.pi * h
    · obtain ⟨⟨w, x⟩, rfl⟩ := ψ.surjective y
      refine ⟨((w : ℂ).arg / Real.pi, x), ?_⟩
      show ψ (Circle.exp (Real.pi * ((w : ℂ).arg / Real.pi)), x) = _
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
      rfl

end FusionFieldTheory
