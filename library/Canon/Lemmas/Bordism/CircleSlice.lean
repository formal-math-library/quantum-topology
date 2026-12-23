/-
The classes of a product with the circle that vanish on a slice, under disjoint unions and
under a change of the first factor.
-/
import Canon.Lemmas.Bordism.CircleSum
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Manifold.ProdHalfSpace

/-!
# The classes that vanish on a slice of a product with the circle

For an identification `e` of a surface `S` with `M × S¹`, the classes of degree one of `S` that
vanish on the slice `M × {1}` form the subspace which
`BordismB.ClosedOrientedManifold.IsCircleProduct` asks for.  This file computes it for a disjoint
union of two products and shows that it does not change when `M` is replaced by a diffeomorphic
manifold.

## Main results

* `BordismB.ker_map_slice_sumCircleProd`: for `S ⊔ S'` identified with `(M ⊔ N) × S¹` it is the
  direct sum of the subspaces of `S` and of `S'`.
* `BordismB.ker_map_slice_trans_prodCongr`: it is the same for `e` and for `e` followed by
  `σ × id`, with `σ` a diffeomorphism of `M` onto `M'`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

variable {S S' : ClosedOrientedManifold 2} {M N M' : ClosedOrientedManifold 1}

/-- The classes of a disjoint union of two surfaces identified with `M × S¹` and `N × S¹` which
vanish on `(M ⊔ N) × {1}` are those whose restrictions to the two surfaces vanish on `M × {1}`
and on `N × {1}`. -/
theorem ker_map_slice_sumCircleProd
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (e' : S'.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle) :
    LinearMap.ker (singularCohomologyB.map ℝ ℝ 1
      (⟨fun x => (sumCircleProd e e').symm (x, 1),
        (sumCircleProd e e').symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
          C((M.sum N).carrier, (S.sum S').carrier))) =
      sumLagrangian
        (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1
          (⟨fun x => e.symm (x, 1),
            e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
              C(M.carrier, S.carrier))))
        (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1
          (⟨fun x => e'.symm (x, 1),
            e'.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
              C(N.carrier, S'.carrier)))) := by
  ext a
  rw [mem_sumLagrangian_iff, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker]
  generalize hj : (⟨fun x => e.symm (x, 1),
    e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(M.carrier, S.carrier)) = j
  generalize hj' : (⟨fun x => e'.symm (x, 1),
    e'.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(N.carrier, S'.carrier)) = j'
  generalize hj'' : (⟨fun x => (sumCircleProd e e').symm (x, 1),
    (sumCircleProd e e').symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C((M.sum N).carrier, (S.sum S').carrier)) = j''
  have hl : (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)).comp j =
      j''.comp (ContinuousMap.sumInl : C(M.carrier, (M.sum N).carrier)) := by
    subst hj hj''
    exact ContinuousMap.ext fun x => rfl
  have hr : (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)).comp j' =
      j''.comp (ContinuousMap.sumInr : C(N.carrier, (M.sum N).carrier)) := by
    subst hj' hj''
    exact ContinuousMap.ext fun x => rfl
  have e1 : singularCohomologyB.map ℝ ℝ 1 j (singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) a) =
      singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(M.carrier, (M.sum N).carrier))
        (singularCohomologyB.map ℝ ℝ 1 j'' a) :=
    LinearMap.congr_fun ((singularCohomologyB.map_comp ℝ ℝ 1 _ j).symm.trans
      ((congrArg (singularCohomologyB.map ℝ ℝ 1) hl).trans
        (singularCohomologyB.map_comp ℝ ℝ 1 j'' _))) a
  have e2 : singularCohomologyB.map ℝ ℝ 1 j' (singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) a) =
      singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(N.carrier, (M.sum N).carrier))
        (singularCohomologyB.map ℝ ℝ 1 j'' a) :=
    LinearMap.congr_fun ((singularCohomologyB.map_comp ℝ ℝ 1 _ j').symm.trans
      ((congrArg (singularCohomologyB.map ℝ ℝ 1) hr).trans
        (singularCohomologyB.map_comp ℝ ℝ 1 j'' _))) a
  constructor
  · intro h0
    exact ⟨e1.trans ((congrArg (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum N).carrier))) h0).trans (map_zero _)),
      e2.trans ((congrArg (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(N.carrier, (M.sum N).carrier))) h0).trans (map_zero _))⟩
  · rintro ⟨h1, h2⟩
    exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 _
      (e1.symm.trans h1) (e2.symm.trans h2)

/-- Let `e` identify a surface with `M × S¹` and let `σ` be a diffeomorphism from `M` onto `M'`.
The classes of the surface which vanish on `M' × {1}`, for the identification of the surface
with `M' × S¹` by `e` followed by `σ` times the identity, are those which vanish on
`M × {1}`. -/
theorem ker_map_slice_trans_prodCongr
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (σ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier) :
    LinearMap.ker (singularCohomologyB.map ℝ ℝ 1
      (⟨fun x => (e.trans (Manifold.prodCongrDiffeomorph σ
          (Diffeomorph.refl (𝓡 1) Circle ∞))).symm (x, 1),
        (e.trans (Manifold.prodCongrDiffeomorph σ
          (Diffeomorph.refl (𝓡 1) Circle ∞))).symm.continuous.comp
            (continuous_id.prodMk continuous_const)⟩ : C(M'.carrier, S.carrier))) =
      LinearMap.ker (singularCohomologyB.map ℝ ℝ 1
        (⟨fun x => e.symm (x, 1),
          e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
            C(M.carrier, S.carrier))) := by
  let τ : C(M'.carrier, M.carrier) := ⟨σ.symm, σ.symm.continuous⟩
  let τ' : C(M.carrier, M'.carrier) := ⟨σ, σ.continuous⟩
  have hj : (⟨fun x => (e.trans (Manifold.prodCongrDiffeomorph σ
          (Diffeomorph.refl (𝓡 1) Circle ∞))).symm (x, 1),
        (e.trans (Manifold.prodCongrDiffeomorph σ
          (Diffeomorph.refl (𝓡 1) Circle ∞))).symm.continuous.comp
            (continuous_id.prodMk continuous_const)⟩ : C(M'.carrier, S.carrier)) =
      (⟨fun x => e.symm (x, 1),
          e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
            C(M.carrier, S.carrier)).comp τ :=
    ContinuousMap.ext fun x => rfl
  have hinj : Function.Injective (singularCohomologyB.map ℝ ℝ 1 τ) := by
    have h1 : τ.comp τ' = ContinuousMap.id M.carrier :=
      ContinuousMap.ext fun x => σ.symm_apply_apply x
    refine Function.LeftInverse.injective (g := singularCohomologyB.map ℝ ℝ 1 τ') fun b => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h1, singularCohomologyB.map_id,
      LinearMap.id_apply]
  rw [hj, singularCohomologyB.map_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hinj)

end BordismB
