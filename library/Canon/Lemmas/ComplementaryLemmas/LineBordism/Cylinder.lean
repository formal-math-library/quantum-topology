/-
Cylinders over finite sets of points, as bordisms of directed lines.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Collars
import Canon.Lemmas.Bordism.FlatInterval

/-!
# Cylinders over finite sets of points
-/

open Set Function Topology Manifold Module Bordism Checks
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

/-- The ends of an oriented cobordism of dimension one can be given other names and signs, as long
as the boundary orientation of each of its points stays the same. -/
theorem isOrientedCobordism_comp {A B A' B' : BordismB.ClosedOrientedManifold 0} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (0 + 1)) X] [IsManifold (𝓡∂ (0 + 1)) ∞ X]
    [T2Space X] [CompactSpace X] {o : Manifold.Orientation (𝓡∂ (0 + 1)) X}
    {j : A.carrier ⊕ B.carrier → X} (h : IsOrientedCobordism A.orientation B.orientation o j)
    (β : A'.carrier ⊕ B'.carrier ≃ A.carrier ⊕ B.carrier)
    (hβ : ∀ z, @id (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
          (((-A'.orientation).sum B'.orientation).toFun z) =
      ((-A.orientation).sum B.orientation).toFun (β z)) :
    IsOrientedCobordism A'.orientation B'.orientation o (j ∘ β) := by
  have := discreteTopology_of_chartedSpace_euclidean_zero A'.carrier
  have := discreteTopology_of_chartedSpace_euclidean_zero B'.carrier
  obtain ⟨-, -, hj, hr, -, hd, ho⟩ := h
  refine ⟨contMDiff_of_discreteTopology, contMDiff_of_discreteTopology,
    (continuous_of_discreteTopology.isClosedEmbedding (hj.injective.comp β.injective)).isEmbedding,
    (β.surjective.range_comp j).trans hr, fun z v w _ ↦
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w, hd, fun z b c hc _ ↦ ?_⟩
  have hi : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  exact (Iff.of_eq (congrArg (b.orientation = ·) (hβ z))).trans
    (ho (β z) b c hc fun i ↦ isEmptyElim i)

/-- The boundary orientation of the points of the ends: incoming points count with the opposite
sign. -/
theorem toFun_sum_signedPoints {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) B]
    [IsManifold (𝓡 0) 1 A] [IsManifold (𝓡 0) 1 B] (ε : A → ℤˣ) (δ : B → ℤˣ) (z : A ⊕ B) :
    let o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
      ((-Published2.SignedPoints.orientation ε).sum (Published2.SignedPoints.orientation δ)).toFun z
    (Sum.elim (ε · ≠ 1) (δ · = 1) z → o = (Manifold.Orientation.euclidean 0).toFun 0) ∧
      (¬ Sum.elim (ε · ≠ 1) (δ · = 1) z → o = -(Manifold.Orientation.euclidean 0).toFun 0) := by
  rcases z with a | b
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (congrArg Neg.neg (if_neg h)).trans (_root_.Orientation.neg_neg_eq _)
    · exact congrArg Neg.neg (if_pos (not_not.1 h))
  · exact ⟨fun h ↦ if_pos h, fun h ↦ if_neg h⟩

section Cylinder

variable {P : Type} [TopologicalSpace P] [DiscreteTopology P] [Finite P]

/-- The coordinates of the cylinder over a finite set of points. -/
theorem cylinder_coordinates (ε : P → ℤˣ) :
    let c := BordismB.cylinder (Published2.SignedPoints.manifold ε)
    let e := BordismB.cylinderDiffeomorph (Published2.SignedPoints.manifold ε)
    ContMDiff (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) ∞ (fun x : c.carrier ↦ ((e x).1 : ℝ)) ∧
      (∀ x, mfderiv (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) (fun x : c.carrier ↦ ((e x).1 : ℝ)) x ≠ 0) ∧
      (∀ p, e (c.inEnd p) = (0, p)) ∧ ∀ p, e (c.outEnd p) = (1, p) := by
  intro c e
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtypeVal_Icc
  have := discreteTopology_of_chartedSpace_euclidean_zero
    (Published2.SignedPoints.manifold ε).carrier
  have h2 : ∀ x : c.carrier, IsLocalDiffeomorphAt (𝓡∂ (0 + 1)) (𝓡∂ 1) ∞ (fun x ↦ (e x).1) x :=
    fun x ↦ ((e.isLocalDiffeomorph x).comp _ _
      ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph _)).comp _ _
        (isLocalDiffeomorphAt_snd_discrete _)
  refine ⟨h1.comp (contMDiff_fst.comp e.contMDiff), fun x h ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · have h3 := mfderiv_comp x (h1.mdifferentiableAt (x := (e x).1) (by simp))
      ((h2 x).contMDiffAt.mdifferentiableAt (by simp))
    have h4 : Injective (mfderiv (𝓡∂ (0 + 1)) (𝓡∂ 1) (fun x ↦ (e x).1) x) :=
      ((h2 x).mfderivToContinuousLinearEquiv (by simp)).injective
    have h5 := FlatFrame.dval_injective (e x).1 ((DFunLike.congr_fun (h3.symm.trans h)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).trans
        ((Models.Interval.dval_eq (e x).1 0).trans (mul_zero _)).symm)
    exact FlatFrame.single_ne_zero (h4 (h5.trans (map_zero _).symm))
  · refine Prod.ext (Subtype.ext ?_) rfl
    change (projIcc (0 : ℝ) 1 zero_le_one
      (BordismB.collarProfile (halfLineCoord (halfLineMk 0))) : ℝ) = 0
    simp [BordismB.collarProfile]
  · refine Prod.ext (Subtype.ext ?_) rfl
    change (projIcc (0 : ℝ) 1 zero_le_one
      (1 - BordismB.collarProfile (halfLineCoord (halfLineMk 0))) : ℝ) = 1
    simp [BordismB.collarProfile]

variable {ι κ : Type} [Finite ι] [Finite κ] {Y₀ : ι → HnObject.{0} ρ} {Y₁ : κ → HnObject.{0} ρ}

/-- A point of an end is positive for the boundary orientation. -/
def IsOutward : (points Y₀).carrier ⊕ (points Y₁).carrier → Prop :=
  Sum.elim (fun y ↦ sign (Y₀ y.1) y.2 ≠ 1) fun y ↦ sign (Y₁ y.1) y.2 = 1

end Cylinder

end ComplementaryLemmas.LineBordism
