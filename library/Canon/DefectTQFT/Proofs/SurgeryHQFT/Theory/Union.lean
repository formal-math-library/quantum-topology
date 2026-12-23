/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Spaces
import Canon.Lemmas.Manifold.SumElimDiffeomorph

/-!
# Disjoint unions of marks

The decorated surface of a union of marks is the disjoint union of the decorated surfaces of the
pieces, read through the inclusions; so its space is the tensor product of theirs.

## Main definitions

* `DefectTQFT.SurgeryHQFT.unionDiffeo`: the diffeomorphism of the inclusions.
* `DefectTQFT.SurgeryHQFT.markUnionEquiv`: the space of a union of marks is a tensor product.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR BordismB
open scoped Manifold ContDiff TensorProduct

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L : ExtendedXSurface X x}
  (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)

/-- The pieces of a disjoint union of X-surfaces, as one diffeomorphism. -/
def unionDiffeo : ((toClosedSurface M.toXManifold).sum (toClosedSurface N.toXManifold)).carrier
    ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (toClosedSurface L.toXManifold).carrier :=
  (Manifold.exists_diffeomorph_eq_sumElim_iff.2 ⟨D.isLocalDiffeomorph_i, D.isLocalDiffeomorph_j,
    D.injective_i, D.injective_j, D.isCompl_range⟩).choose

theorem coe_unionDiffeo : ⇑(unionDiffeo D) = Sum.elim D.i D.j :=
  (Manifold.exists_diffeomorph_eq_sumElim_iff.2 ⟨D.isLocalDiffeomorph_i, D.isLocalDiffeomorph_j,
    D.injective_i, D.injective_j, D.isCompl_range⟩).choose_spec

theorem unionDiffeo_inl (p : M.toXManifold.M) : unionDiffeo D (Sum.inl p) = D.i p :=
  congrFun (coe_unionDiffeo D) (Sum.inl p)

theorem unionDiffeo_inr (p : N.toXManifold.M) : unionDiffeo D (Sum.inr p) = D.j p :=
  congrFun (coe_unionDiffeo D) (Sum.inr p)

theorem preserves_unionDiffeo :
    ((toClosedSurface M.toXManifold).sum (toClosedSurface N.toXManifold)).orientation.Preserves
      (toClosedSurface L.toXManifold).orientation (unionDiffeo D) := by
  rw [coe_unionDiffeo]
  exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨(ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D.isPreserving_i,
      (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D.isPreserving_j⟩

/-- Pulling back in two steps is pulling back along the composite. -/
theorem comap_comap_of_comp {S T U : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] {f : C(T, U)} {i : C(S, T)} {j : C(S, U)} (h : ∀ p, f (i p) = j p)
    (V : Submodule ℝ (singularCohomologyB ℝ S ℝ 1)) :
    (V.comap (singularCohomologyB.map ℝ ℝ 1 i)).comap (singularCohomologyB.map ℝ ℝ 1 f) =
      V.comap (singularCohomologyB.map ℝ ℝ 1 j) := by
  obtain rfl : f.comp i = j := ContinuousMap.ext h
  rw [← Submodule.comap_comp, ← singularCohomologyB.map_comp]

section Marks

variable {G : Type w'} [Group G] {A : Type u} [Category.{v} A] [Preadditive A]
  [MonoidalCategory A] [MonoidalPreadditive A] [RightRigidCategory A] {γ : Grading G A}
  (φ : FundamentalGroup.Concat X x ≃* G) (c : ∀ g, (γ.component g).FullSubcategory)
  (a : Mark x M.toXManifold) (b : Mark x N.toXManifold)

/-- The marked points of a union of marks are those of the pieces. -/
theorem image_marks_unionDiffeo :
    MarkedPoint.map (S := ((markSurface φ c M a).sum (markSurface φ c N b)).surface)
        (S' := (markSurface φ c L (a.union D b)).surface) (unionDiffeo D) ''
      ((markSurface φ c M a).sum (markSurface φ c N b)).marks =
      (markSurface φ c L (a.union D b)).marks := by
  classical
  let il : a.T.Simplex 2 → (a.union D b).T.Simplex 2 := fun t =>
    ⟨t.1.image (a.unionInl D b), a.image_unionInl_mem D b t.2.1,
      by rw [Finset.card_image_of_injective _ (a.strictMono_unionInl D b).injective, t.2.2]⟩
  let ir : b.T.Simplex 2 → (a.union D b).T.Simplex 2 := fun t =>
    ⟨t.1.image (a.unionInr D b), a.image_unionInr_mem D b t.2.1,
      by rw [Finset.card_image_of_injective _ (a.strictMono_unionInr D b).injective, t.2.2]⟩
  have hl : ∀ t, MarkedPoint.map (S' := (markSurface φ c L (a.union D b)).surface) (unionDiffeo D)
      ((markPoint φ c a t).inl (S' := (markSurface φ c N b).surface)) =
        markPoint φ c (a.union D b) (il t) := fun t => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := markPoint_comp φ c
      (D.isLocalDiffeomorph_i.contMDiff.of_le (by simp))
      (unionTriangulation_apply_inl D a b) (a.strictMono_unionInl D b).injective
      (a.unionInl_mem_negativeTriangles_iff D b) (fun u v h => Mark.union_deg_inl D a b φ u v h)
      (t := t) (t' := il t) (fun q => congrFun (Finset.orderEmbOfFin_unique (il t).2.2
        (fun q => Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ q))
        ((a.strictMono_unionInl D b).comp t.vertex.strictMono)) q)
    refine MarkedPoint.map_inl _ _ ?_ h₂.symm h₄.symm ?_
    · exact (congrFun (coe_unionDiffeo D) _).trans h₁.symm
    · refine Eq.trans ?_ h₃.symm
      exact congrArg (fun e : M.toXManifold.M → L.toXManifold.M =>
        (mfderiv (𝓡 2) (𝓡 2) e (markPoint φ c a t).pt (markPoint φ c a t).vec :
          EuclideanSpace ℝ (Fin 2))) (funext fun p => congrFun (coe_unionDiffeo D) _)
  have hr : ∀ t, MarkedPoint.map (S' := (markSurface φ c L (a.union D b)).surface) (unionDiffeo D)
      ((markPoint φ c b t).inr (S := (markSurface φ c M a).surface)) =
        markPoint φ c (a.union D b) (ir t) := fun t => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := markPoint_comp φ c
      (D.isLocalDiffeomorph_j.contMDiff.of_le (by simp))
      (unionTriangulation_apply_inr D a b) (a.strictMono_unionInr D b).injective
      (a.unionInr_mem_negativeTriangles_iff D b) (fun u v h => Mark.union_deg_inr D a b φ u v h)
      (t := t) (t' := ir t) (fun q => congrFun (Finset.orderEmbOfFin_unique (ir t).2.2
        (fun q => Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ q))
        ((a.strictMono_unionInr D b).comp t.vertex.strictMono)) q)
    refine MarkedPoint.map_inr _ _ ?_ h₂.symm h₄.symm ?_
    · exact (congrFun (coe_unionDiffeo D) _).trans h₁.symm
    · refine Eq.trans ?_ h₃.symm
      exact congrArg (fun e : N.toXManifold.M → L.toXManifold.M =>
        (mfderiv (𝓡 2) (𝓡 2) e (markPoint φ c b t).pt (markPoint φ c b t).vec :
          EuclideanSpace ℝ (Fin 2))) (funext fun p => congrFun (coe_unionDiffeo D) _)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
    exacts [⟨il t, (hl t).symm⟩, ⟨ir t, (hr t).symm⟩]
  · rintro _ ⟨⟨s, hs, hcard⟩, rfl⟩
    rcases (a.mem_union_faces D b).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · refine ⟨_, Or.inl ⟨_, ⟨⟨t, ht, ?_⟩, rfl⟩, rfl⟩, hl _⟩
      rwa [Finset.card_image_of_injective _ (a.strictMono_unionInl D b).injective] at hcard
    · refine ⟨_, Or.inr ⟨_, ⟨⟨t, ht, ?_⟩, rfl⟩, rfl⟩, hr _⟩
      rwa [Finset.card_image_of_injective _ (a.strictMono_unionInr D b).injective] at hcard

/-- On a direct sum of Lagrangian subspaces the inclusions keep the subspaces. -/
theorem keepsLagrangian_unionDiffeo (h : IsDirectSum M N L D) :
    KeepsLagrangian ((markSurface φ c M a).sum (markSurface φ c N b))
      (markSurface φ c L (a.union D b)) (unionDiffeo D) := by
  show (sumLagrangian (M := toClosedSurface M.toXManifold) (M' := toClosedSurface N.toXManifold)
      M.lagrangian N.lagrangian).comap _ = L.lagrangian
  rw [h]
  exact (Submodule.comap_inf _ _ _).trans (congrArg₂ (· ⊓ ·)
    (comap_comap_of_comp (fun p => congrFun (coe_unionDiffeo D) (Sum.inl p)) M.lagrangian)
    (comap_comap_of_comp (fun p => congrFun (coe_unionDiffeo D) (Sum.inr p)) N.lagrangian))

variable {k : Type w} [Field k] [RightRigidCategory (γ.component 1).FullSubcategory]
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

/-- The action of the inclusions on the spaces. -/
def unionTransport (hD : IgnoresWeights map ∨ IsDirectSum M N L D) :
    obj ((markSurface φ c M a).sum (markSurface φ c N b)) ≅
      obj (markSurface φ c L (a.union D b)) :=
  diffeoTransport hZ (S := (markSurface φ c M a).sum (markSurface φ c N b))
    (T := markSurface φ c L (a.union D b)) (unionDiffeo D) (preserves_unionDiffeo D)
    (image_marks_unionDiffeo D φ c a b)
    (hD.imp_right (keepsLagrangian_unionDiffeo D φ c a b))

/-- The space of a union of marks is the tensor product of the spaces of the pieces. -/
def markUnionEquiv (hD : IgnoresWeights map ∨ IsDirectSum M N L D) :
    obj (markSurface φ c L (a.union D b)) ≃ₗ[k]
      obj (markSurface φ c M a) ⊗[k] obj (markSurface φ c N b) :=
  ((μ _ _) ≪≫ unionTransport D φ c a b hZ hD).symm.toLinearEquiv

end Marks

end DefectTQFT.SurgeryHQFT

end
