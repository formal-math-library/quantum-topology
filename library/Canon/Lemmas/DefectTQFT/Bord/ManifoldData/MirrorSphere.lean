/-
Strata of isomorphic decorated manifolds, and mirror images of decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Induction
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.OrientedStratified.FrontierFinite
import Canon.Lemmas.OrientedStratified.LocalDiffeomorphism
import Canon.Lemmas.OrientedStratified.RevProduct
import Canon.Lemmas.OrientedStratified.SmoothExtension
import Canon.Lemmas.TQFT.Defect.PlanePiece
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Strata and mirror images of decorated manifolds

Isomorphic decorated manifolds have diffeomorphic strata.  A decorated sphere with all orientations
reversed is isomorphic, by a reflection, to one that is oriented as the boundary of the ball.

## Main results

* `OrientedStratified.Decorated.Equivalent.nonempty_diffeomorph`
* `OrientedStratified.Decorated.exists_rev_equivalent`
* `OrientedStratified.Stratification.isFrontierFinite_of_forall_mem`: manifolds with a single step.
-/

open Set Filter Topology SignedModel OrientedStratified.Stratification
open scoped ContDiff Manifold

universe u v w

namespace OrientedStratified

/-- A compact manifold that is a single step of its filtration has finitely many strata, and they
are closed. -/
theorem Stratification.isFrontierFinite_of_forall_mem {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ}
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    {S : Stratification C n X} (h : ∀ x, x ∈ S.stratum n) : S.IsFrontierFinite univ := by
  have h1 (A) (hA : A ∈ S.strataIn univ) : ∃ x, connectedComponent x = A := by
    obtain ⟨j, x, hx, rfl⟩ := hA
    obtain rfl := S.stratum_unique (h x) hx.1
    exact ⟨x, by rw [inter_univ, eq_univ_of_forall h, connectedComponentIn_univ]⟩
  refine ⟨fun A hA B hB hAB => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := h1 A hA
    obtain ⟨y, rfl⟩ := h1 B hB
    rw [isClosed_connectedComponent.closure_eq] at hAB ⊢
    obtain ⟨z, hz, hz'⟩ := hAB
    rw [connectedComponent_eq hz, connectedComponent_eq hz']
  · have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
    refine (finite_range fun c : ConnectedComponents X => ConnectedComponents.mk ⁻¹' {c}).subset
      fun A hA => ?_
    obtain ⟨x, rfl⟩ := h1 A hA
    exact ⟨_, connectedComponents_preimage_singleton⟩

/-- Isomorphic decorated manifolds have diffeomorphic strata. -/
theorem Decorated.Equivalent.nonempty_diffeomorph {n : ℕ} {L : Fin (n + 1) → Type v} {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Decorated fullSpace L X}
    {T : Decorated fullSpace L Y} (h : S.Equivalent T) (j : ℕ) :
    letI := (S.strataAtlas j).chartedSpace
    letI := (T.strataAtlas j).chartedSpace
    Nonempty (S.stratum j ≃ₘ⟮𝓡 j, 𝓡 j⟯ T.stratum j) := by
  let _ := (S.strataAtlas j).chartedSpace
  let _ := (T.strataAtlas j).chartedSpace
  obtain ⟨f, hf⟩ := h
  have hj (x : X) : f x ∈ T.stratum j ↔ x ∈ S.stratum j :=
    mem_stratum_iff (hf x).1.2.1.self_of_nhds j
  let g : S.stratum j ≃ T.stratum j := f.toEquiv.subtypeEquiv fun x => (hj x).symm
  have hg : IsLocalDiffeomorph (𝓡 j) (𝓡 j) ∞ g := fun x => by
    obtain ⟨φ, hφ, hφi⟩ := (hf x).1.2.2 j x.2
    exact IsLocalDiffeomorphAt.congr_of_eventuallyEq hφi.isLocalDiffeomorphAt
      (hφ.mono fun y hy => Subtype.ext hy.symm)
  exact ⟨hg.diffeomorphOfBijective g.bijective⟩

/-- An isometry with negative determinant reverses the orientation of Euclidean space. -/
theorem isIsoAt_eucAtlas_of_det_neg {n : ℕ} (R : Euc n ≃ₗᵢ[ℝ] Euc n)
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap < 0) (x : Euc n) :
    ((eucAtlas n (degreeGroupoid (fullSpace n))).push (mulSign (-1)).toOpenPartialHomeomorph rfl
      rev_mem_degreeGroupoid).IsIsoAt (eucAtlas n _) R x := by
  refine MaximalAtlas.isIsoAt_of_chart (MaximalAtlas.trans_mem_push _ _ rfl _
    (mem_singleChartAtlas (eucChart n) mem_univ)) (mem_singleChartAtlas (eucChart n) mem_univ)
      R.toHomeomorph.toOpenPartialHomeomorph ⟨trivial, trivial⟩ trivial trivial
        (smoothGroupoid_le_degreeGroupoid (mem_smoothGroupoid_of_forall fun p hp => ?_))
  let E := EuclideanSpace.equiv (Fin n) ℝ
  let A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
    (E.symm.trans (R.toContinuousLinearEquiv.trans E) : _ →L[ℝ] _)
  have hA : A.det < 0 :=
    (LinearMap.det_conj R.toLinearEquiv.toLinearMap E.toLinearEquiv).trans_lt hR
  refine ⟨by simp [KeepsInterior, fullSpace], A, Eventually.of_forall fun q => ⟨rfl, rfl⟩,
    A.contDiff.contDiffAt, ?_⟩
  rw [A.fderiv]
  have hp1 : -1 * p.1 = 1 := hp.1.2
  show 0 < sign (1 * (p.1 * 1)) * A.det
  rw [one_mul, mul_one, neg_eq_iff_eq_neg.1 ((neg_one_mul _).symm.trans hp1)]
  simpa [sign] using hA

/-- A decorated sphere with all orientations reversed is isomorphic to one that is oriented as the
boundary of the ball. -/
theorem Decorated.exists_rev_equivalent {n : ℕ} {L : Fin (n + 1) → Type v}
    {S : Decorated fullSpace L (UnitSphere n)} (hS : S.IsSphereOriented) :
    ∃ T : Decorated fullSpace L (UnitSphere n), S.rev.Equivalent T ∧ T.IsSphereOriented := by
  obtain ⟨R, hR⟩ : ∃ R : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1),
      LinearMap.det R.toLinearEquiv.toLinearMap < 0 := by
    have h0 : (EuclideanSpace.single 0 1 : Euc (n + 1)) ≠ 0 := by simp
    refine ⟨(ℝ ∙ (EuclideanSpace.single 0 1 : Euc (n + 1)))ᗮ.reflection, ?_⟩
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton h0]
    norm_num
  let r : UnitSphere n ≃ₜ UnitSphere n := R.symm.toHomeomorph.sets (by ext; simp)
  let T : Decorated fullSpace L (UnitSphere n) :=
    { toStratification := S.rev.toStratification.comap r r.isOpenEmbedding
      label x := S.label (r x)
      mem_stratum x := S.mem_stratum (r x)
      isLocallyConstant j := (S.isLocallyConstant j).comp_continuous
        (f := fun x : (S.rev.toStratification.comap r r.isOpenEmbedding).stratum j =>
          (⟨r x, x.2⟩ : S.stratum j)) (by fun_prop) }
  have hT : T.Equivalent S.rev := ⟨r, fun x => ⟨isOrientedIsoAt_comap _ _ r.isOpenEmbedding x, rfl⟩⟩
  refine ⟨T, hT.symm, fun p => ?_⟩
  have h1 := ((isOrientedIsoAt_comap S.rev.toStratification r r.isOpenEmbedding p.1).1.prod p.2
    (G' := degreeGroupoid (lastIn n (univ : Set ℝ)))
      fun _ => liftPartial_mem_degreeGroupoid univ).comp (MaximalAtlas.isIsoAt_push_prod (K := univ)
        (G := degreeGroupoid univ) (G' := degreeGroupoid (lastIn n univ)) S.orientation (-1)
          rev_mem_degreeGroupoid rev_mem_degreeGroupoid
            (fun _ => liftPartial_mem_degreeGroupoid univ) _)
  refine ((h1.comp ((hS _).push _ rfl rev_mem_degreeGroupoid)).comp
    (isIsoAt_eucAtlas_of_det_neg R hR _)).congr (Eventually.of_forall fun q => ?_)
  show _ = R (Real.exp q.2.1 • R.symm q.1)
  rw [map_smul, R.apply_symm_apply]

end OrientedStratified
