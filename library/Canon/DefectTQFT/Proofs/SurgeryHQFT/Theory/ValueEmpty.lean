/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.FillingSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingValue

/-!
# The linear map of a filling of the cylinder over the empty surface

Without points there are no ribbons, so the dual graph is the graph of the identity cylinder, and
no edges, so the factor is one.

## Main results

* `DefectTQFT.SurgeryHQFT.isGraphMap_eq_id_of_isEmpty`: the map of a system without points.
* `DefectTQFT.SurgeryHQFT.IsFillingValue.eq_id_of_isEmpty`: the linear map over the empty surface.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR BordismB
open Set
open scoped Manifold ContDiff

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- The map of a system in a bordism without points is the identity. -/
theorem isGraphMap_eq_id_of_isEmpty {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphFunctor obj map μ ε) {S : DecoratedSurface C} {V : BordismB S.surface S.surface}
    [IsEmpty S.surface.carrier] [IsEmpty V.carrier]
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}
    {f : obj S ⟶ obj S} (hf : d.IsGraphMap map 0 f) : f = 𝟙 (obj S) := by
  obtain ⟨_, _, _, _, _, _, G, -, -, -, -, -, rfl⟩ := hf
  refine hZ.map_id S ⟨V, G, 0⟩
    ⟨{ toEquiv := Equiv.equivOfIsEmpty V.carrier (Icc (0 : ℝ) 1 × S.surface.carrier)
       contMDiff_toFun := fun z => isEmptyElim z
       contMDiff_invFun := fun z => isEmptyElim z },
      ⟨fun z => isEmptyElim z, 1, one_pos, fun p _ => isEmptyElim p.2,
        fun p _ => isEmptyElim p.2⟩, ?_, rfl⟩
  refine Prod.ext (Set.ext fun z => isEmptyElim z.1) (Set.ext fun z => ?_)
  exact (IsEmpty.false (α := V.carrier) (z.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)).elim

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory}
  {N : NeutralBraiding A} {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **The empty surface.**  A filling of the cylinder over the empty surface has the identity as
its linear map. -/
theorem IsFillingValue.eq_id_of_isEmpty (hZ : IsGraphFunctor obj map μ η)
    {M : ExtendedXSurface X x} (hM : IsEmpty M.toXManifold.M) {m : Mark x M.toXManifold}
    {F : Filling M.toXManifold.cylinderCobordism m m}
    {v : obj (markSurface φ c M m) →ₗ[k] obj (markSurface φ c M m)}
    (hv : IsFillingValue (W := weightedCylinder M) φ c N hN map F v) : v = LinearMap.id := by
  have hW : IsEmpty M.toXManifold.cylinderCobordism.W :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × M.toXManifold.M))
  have : IsEmpty (Fin F.T.numVertices) := ⟨fun u => hW.false (F.T.vertex u)⟩
  have : IsEmpty (Fin m.T.numVertices) := ⟨fun u => hM.false (m.T.vertex u)⟩
  have : IsEmpty (F.T.Simplex 1) := ⟨fun s => isEmptyElim (s.vertex 0)⟩
  have : IsEmpty (m.T.Simplex 1) := ⟨fun s => isEmptyElim (s.vertex 0)⟩
  obtain ⟨g, hg, rfl⟩ := hv
  have h1 : valueScalar (k := k) φ c (weightedCylinder M) m F.T (F.deg φ) = 1 :=
    (congrArg₂ (fun p q : k => p⁻¹ * q) (Fintype.prod_empty _) (Fintype.prod_empty _)).trans
      ((congrArg (· * 1) inv_one).trans (mul_one 1))
  have : IsEmpty (markSurface φ c M m).surface.carrier := hM
  have : IsEmpty (cobordismBordism M.toXManifold.cylinderCobordism).carrier := hW
  have hid : g = 𝟙 (obj (markSurface φ c M m)) :=
    isGraphMap_eq_id_of_isEmpty hZ (S := markSurface φ c M m)
      (V := cobordismBordism M.toXManifold.cylinderCobordism) hg
  exact ((congrArg (· • g.hom) h1).trans (one_smul k g.hom)).trans
    (congrArg ModuleCat.Hom.hom hid)

end DefectTQFT.SurgeryHQFT

end
