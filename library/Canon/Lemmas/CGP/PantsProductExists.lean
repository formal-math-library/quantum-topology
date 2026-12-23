/-
The map `P^⊔_{(k,l)}` exists.
-/
import Canon.CGP.GradedStateSpace
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.MiddleSwapCylinder
import Canon.Lemmas.CGP.Pants.Existence
import Canon.Lemmas.CGP.Pants.Unique
import Canon.Lemmas.CGP.StateMapExists
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.CGP.UnionMapExists

/-!
# The product of the pants exists

The disjoint union map and the maps `V` of decorated cobordisms exist for decorated surfaces of
every genus.  The reordering cylinder, the pants and its union with an identity cylinder
exist and are unique up to diffeomorphism, so each of them has one map `V`, and the composite of
the three maps is `P^⊔_{(k,l)}`.

## Main results

* `CGP.exists_isMappingCylinder_sumMiddleSwap`: the reordering cylinder.
* `CGP.map_middleExchange_lagrangian`: the reordering keeps the Lagrangian subspaces.
* `CGP.exists_isPantsProduct`: the map `P^⊔_{(k,l)}` exists.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- The exchange of the two middle summands preserves orientation. -/
theorem preserves_sumMiddleSwap (S A T B : DecoratedSurface r) :
    ((S.sum A).sum (T.sum B)).surface.orientation.Preserves
      ((S.sum T).sum (A.sum B)).surface.orientation (sumMiddleSwap S A T B) := by
  open BordismB.ClosedOrientedManifold in
  exact preserves_trans
    (preserves_trans (preserves_sumAssoc _ _ _)
      (preserves_sumCongr (preserves_refl _)
        (preserves_trans
          (preserves_trans (preserves_sumAssoc_symm _ _ _)
            (preserves_sumCongr (preserves_sumComm _ _) (preserves_refl _)))
          (preserves_sumAssoc _ _ _))))
    (preserves_sumAssoc_symm _ _ _)

/-- The exchange of the two middle summands has a mapping cylinder. -/
theorem exists_isMappingCylinder_sumMiddleSwap (S A T B : DecoratedSurface r) :
    ∃ R : DecoratedCobordism ((S.sum A).sum (T.sum B)) ((S.sum T).sum (A.sum B)),
      R.IsMappingCylinder (sumMiddleSwap S A T B) :=
  DecoratedCobordism.exists_isMappingCylinder_middleExchange _
    (preserves_sumMiddleSwap S A T B) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit [NeZero r] in
/-- A map exchanging the two middle summands of two disjoint unions carries the Lagrangian
subspace of the one to that of the other: on each summand it is the inclusion. -/
theorem map_middleExchange_lagrangian {S A T B : DecoratedSurface r}
    (f : ((S.sum A).sum (T.sum B)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((S.sum T).sum (A.sum B)).surface.carrier)
    (hS : ∀ x, f (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x))
    (hA : ∀ x, f (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x))
    (hT : ∀ x, f (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x))
    (hB : ∀ x, f (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x)) :
    ((S.sum T).sum (A.sum B)).lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
      ((S.sum A).sum (T.sum B)).lagrangian := by
  let g : C(((S.sum T).sum (A.sum B)).surface.carrier, ((S.sum A).sum (T.sum B)).surface.carrier) :=
    ⟨f.symm, f.symm.continuous⟩
  have key : ∀ a, a ∈ ((S.sum T).sum (A.sum B)).lagrangian ↔
      singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩ a ∈
        ((S.sum A).sum (T.sum B)).lagrangian := fun a => by
    have e : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        (p : C(X, Y)) (p' : C(Y, ((S.sum A).sum (T.sum B)).surface.carrier)) (q : C(X, Z))
        (q' : C(Z, ((S.sum T).sum (A.sum B)).surface.carrier)), (∀ x, f (p' (p x)) = q' (q x)) →
        singularCohomologyB.map ℝ ℝ 1 p (singularCohomologyB.map ℝ ℝ 1 p'
          (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩ a)) =
            singularCohomologyB.map ℝ ℝ 1 q (singularCohomologyB.map ℝ ℝ 1 q' a) :=
      fun p p' q q' h => by
        rw [map_map_singularCohomology, map_map_singularCohomology, map_map_singularCohomology]
        exact congrArg (fun c => singularCohomologyB.map ℝ ℝ 1 c a) (ContinuousMap.ext h)
    constructor
    · intro h
      exact ⟨⟨(congrArg (· ∈ S.lagrangian) (e _ _ _ _ hS)).mpr h.1.1,
          (congrArg (· ∈ A.lagrangian) (e _ _ _ _ hA)).mpr h.2.1⟩,
        (congrArg (· ∈ T.lagrangian) (e _ _ _ _ hT)).mpr h.1.2,
        (congrArg (· ∈ B.lagrangian) (e _ _ _ _ hB)).mpr h.2.2⟩
    · intro h
      exact ⟨⟨(congrArg (· ∈ S.lagrangian) (e _ _ _ _ hS)).mp h.1.1,
          (congrArg (· ∈ T.lagrangian) (e _ _ _ _ hT)).mp h.2.1⟩,
        (congrArg (· ∈ A.lagrangian) (e _ _ _ _ hA)).mp h.1.2,
        (congrArg (· ∈ B.lagrangian) (e _ _ _ _ hB)).mp h.2.2⟩
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun a ha => (key a).1 ha) fun b hb => ?_
  have hb' : singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩
      (singularCohomologyB.map ℝ ℝ 1 g b) = b := by
    rw [map_map_singularCohomology, show g.comp ⟨f, f.continuous⟩ = ContinuousMap.id _ from
      ContinuousMap.ext f.symm_apply_apply, singularCohomologyB.map_id, LinearMap.id_apply]
  exact ⟨_, (key _).2 (hb'.symm ▸ hb), hb'⟩

/-- **The map `P^⊔_{(k,l)}` exists**, for decorated surfaces of every genus. -/
theorem exists_isPantsProduct (S T : DecoratedSurface r) {k l j : ℤ} (h : j = k + l) :
    ∃ p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j)), IsPantsProduct S T k l j h p := by
  obtain ⟨u, hu⟩ := exists_linearMap_mk_disjointUnion (S.sum (sphere r k)) (T.sum (sphere r l))
  obtain ⟨R, hR⟩ := exists_isMappingCylinder_sumMiddleSwap S (sphere r k) T (sphere r l)
  obtain ⟨g₁, hg₁⟩ := exists_isStateMap R
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (S.sum T)
  obtain ⟨P, hP⟩ := Pants.exists_isPants r k l j h
  obtain ⟨X, hX⟩ := I.exists_isDisjointUnion P
  obtain ⟨g₂, hg₂⟩ := exists_isStateMap X
  exact ⟨u.compr₂ (g₂ ∘ₗ g₁), u, g₁, g₂, hu, ⟨R, hR⟩,
    fun R' hR' => hg₁.of_isDiffeomorphic (hR.isDiffeomorphic hR'), ⟨I, P, X, hI, hP, hX⟩,
    fun I' P' X' hI' hP' hX' => hg₂.of_isDiffeomorphic
      (hX.isDiffeomorphic_of_isDiffeomorphic hX' (hI.isDiffeomorphic hI')
        (hP.isDiffeomorphic hP')), fun _ _ => rfl⟩

end CGP
