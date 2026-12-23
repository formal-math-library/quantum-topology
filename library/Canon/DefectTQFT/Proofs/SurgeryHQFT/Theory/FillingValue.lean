/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingMarks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Spaces
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue

/-!
# The linear map of a filling

The linear map of the dual graph of a filling, divided by the product of the dimensions of the
colours of the edges outside the incoming base, is the linear map of the filling.  It is the value
of its triangulation times the product over the edges of the incoming base.

## Main definitions

* `DefectTQFT.SurgeryHQFT.valueScalar`: the factor of a triangulation.
* `DefectTQFT.SurgeryHQFT.IsFillingValue`: the linear map of a filling.

## Main results

* `DefectTQFT.SurgeryHQFT.IsFillingValue.eq`: there is at most one.
* `DefectTQFT.SurgeryHQFT.isFillingValue_of_mem`: it comes from the value of the triangulation.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open AbstractSimplicialComplex
open scoped Manifold

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G]

variable {k : Type w} [Field k] {X : Type v'} [TopologicalSpace X] {x : X} {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  (φ : FundamentalGroup.Concat X x ≃* G) (c : ∀ g, (γ.component g).FullSubcategory)
  (N : NeutralBraiding A) (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T))
  (W : WeightedXCobordism X x) (a : Mark x W.base₀.toXManifold) (b : Mark x W.base₁.toXManifold)

/-- The factor of a triangulation: the inverse of the product of the dimensions over its edges,
times that product over the edges of the incoming base. -/
def valueScalar (T : TriangulationB W.toXCobordism.W)
    (h : Fin T.numVertices → Fin T.numVertices → G) : k :=
  (edgeProduct (colourDim c) T h)⁻¹ * edgeProduct (colourDim c) a.T (a.deg φ)

variable {map W a b}

/-- `f` is **the linear map of the filling**: the map of its dual graph times its factor. -/
def IsFillingValue (map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
      DecoratedCobordism S T → (obj S ⟶ obj T))
    (F : Filling W.toXCobordism a b)
    (f : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)) : Prop :=
  ∃ g, TetraSystem.DualData.IsGraphMap (S := markSurface φ c W.base₀ a)
      (S' := markSurface φ c W.base₁ b) (V := cobordismBordism W.toXCobordism) map
      ((fillingLabelling φ F).data c N hN) W.weight g ∧
    f = valueScalar (k := k) φ c W a F.T (F.deg φ) • g.hom

omit [RightRigidCategory A] [PivotalCategoryB A] [Linear k A]
  [RightRigidCategory (γ.component 1).FullSubcategory] in
/-- The degrees of a filling are flat. -/
theorem isFlatOn_deg (F : Filling W.toXCobordism a b) {s : Finset (Fin F.T.numVertices)}
    (hs : s ∈ F.T.faces) : StateSum.IsFlatOn (F.deg φ) (s : Set (Fin F.T.numVertices)) :=
  fun u hu v hv w hw => edgeDegree_trans φ F.T W.toXCobordism.charMap F.path
    ((F.T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hu (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)))
      (Finset.insert_nonempty _ _))

/-- The value of the triangulation of a filling gives the linear map of the filling. -/
theorem isFillingValue_of_mem (F : Filling W.toXCobordism a b)
    {f : obj (markSurface φ c W.base₀ a) ⟶ obj (markSurface φ c W.base₁ b)}
    (hf : f ∈ triangulationValue (S := markSurface φ c W.base₀ a)
      (S' := markSurface φ c W.base₁ b) c N hN (cobordismBordism W.toXCobordism) map W.weight
      F.T F.sign (F.deg φ)) :
    IsFillingValue φ c N hN map F (edgeProduct (colourDim (k := k) c) a.T (a.deg φ) • f.hom) := by
  obtain ⟨_, _, -, g, hg, rfl⟩ := hf
  refine ⟨g, hg, ?_⟩
  rw [valueScalar, ModuleCat.hom_smul, smul_smul, mul_comm]
  rfl

variable {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ η)

include hZ in
/-- **A filling has at most one linear map.** -/
theorem IsFillingValue.eq {F : Filling W.toXCobordism a b}
    {f f' : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)}
    (hf : IsFillingValue φ c N hN map F f) (hf' : IsFillingValue φ c N hN map F f') : f = f' := by
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hf'
  rw [hg.eq hZ hg']

end DefectTQFT.SurgeryHQFT

end
