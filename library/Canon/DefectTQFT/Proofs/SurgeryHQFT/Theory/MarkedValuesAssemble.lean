/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.FillingsFull
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingValueExists
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueEmpty
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueGlue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueStack
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueUnion
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Values

/-!
# The marked values of a graph functor

If the value of triangulations is invariant under changes, all fillings of the same marks have one
linear map, and the linear maps of fillings are marked values.

## Main definitions

* `DefectTQFT.SurgeryHQFT.markedValues`: the linear maps of fillings as marked values.

## Main results

* `DefectTQFT.SurgeryHQFT.IsFillingValue.eq_of_isChangeInvariant`: one linear map for all fillings.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open scoped Manifold

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) {k : Type w} [Field k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory)
  (N : NeutralBraiding A) (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ η)

variable {φ c N hN} in
include hZ in
/-- **One linear map for all fillings of the same marks**, once the value of triangulations is
invariant under changes. -/
theorem IsFillingValue.eq_of_isChangeInvariant {W : WeightedXCobordism X x}
    {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
    (hinv : IsChangeInvariant (d := 2) W.toXCobordism.orientation.toOrientation
      fun (T : TriangulationB W.toXCobordism.W) ε h =>
        triangulationValue (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b) c N hN
          (cobordismBordism W.toXCobordism) map W.weight T ε h)
    {F F' : Filling W.toXCobordism a b}
    {v v' : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)}
    (hv : IsFillingValue φ c N hN map F v) (hv' : IsFillingValue φ c N hN map F' v') : v = v' := by
  obtain ⟨g, hg, rfl⟩ := hv
  have hmem : (edgeProduct (colourDim (k := k) c) F.T (F.deg φ))⁻¹ • g ∈
      triangulationValue (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b) c N hN
        (cobordismBordism W.toXCobordism) map W.weight F.T F.sign (F.deg φ) :=
    ⟨F.isFundamentalCycle, fun _ hs => isFlatOn_deg φ F hs,
      isValueData_filling φ c N hN (W := W) F, g, hg, rfl⟩
  have key := (isFillingValue_of_mem φ c N hN F'
    ((F.eq_of_isChangeInvariant φ hinv F').symm ▸ hmem)).eq φ c N hN hZ hv'
  rw [← key, valueScalar, ModuleCat.hom_smul, smul_smul, mul_comm]

/-- **The marked values of a graph functor** whose value of triangulations is invariant under
changes and whose colours have dimensions other than zero. -/
def markedValues [PathConnectedSpace X] (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hinv : ∀ (W : WeightedXCobordism X x) (a : Mark x W.base₀.toXManifold)
      (b : Mark x W.base₁.toXManifold),
      IsChangeInvariant (d := 2) W.toXCobordism.orientation.toOrientation
        fun (T : TriangulationB W.toXCobordism.W) ε h =>
          triangulationValue (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b) c N
            hN (cobordismBordism W.toXCobordism) map W.weight T ε h) :
    MarkedValues φ c hZ := by
  have hval := fun (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b) =>
      (exists_isFillingValue φ c N hN map F).choose_spec
  have hone : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
      {b : Mark x W.base₁.toXManifold} (F F' : Filling W.toXCobordism a b)
      (v v' : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)),
      IsFillingValue φ c N hN map F v → IsFillingValue φ c N hN map F' v' → v = v' :=
    fun W a b _ _ _ _ hv hv' => IsFillingValue.eq_of_isChangeInvariant hZ (hinv W a b) hv hv'
  exact
  { value := fun W {a b} F => (exists_isFillingValue φ c N hN map F).choose
    value_eq := fun W {a b} F F' => hone W F F' _ _ (hval W F) (hval W F')
    value_map := @fun W W' E h₀ h₁ hw a b a' b' i j F =>
      ⟨F.map E i j, IsFillingValue.map_xHomeomorph hZ E h₀ h₁ hw i j (hval W F)
        (hval W' (F.map E i j))⟩
    value_holonomy := fun W g g₀ g₁ hg e₀ e₁ he₀ he₁ h₀ h₁ {a b a' b'} i j F => by
      obtain ⟨δ, hA, hδ⟩ := hg
      have hA' := fun p hp => hA p (W.toXCobordism.range_union.subset hp)
      exact ⟨F.transfer δ hA' he₀ he₁ i j, IsFillingValue.transfer hZ δ hA' hδ he₀ he₁ h₀ h₁ i j
        (hval W F) (hval (withCharMap W g g₀ g₁) (F.transfer δ hA' he₀ he₁ i j))⟩
    value_stack₀ := fun W {a a' b} F K => by
      obtain ⟨F'⟩ := HQFT.StateSum.nonempty_filling W.toXCobordism a' b
      exact ⟨F', IsFillingValue.stack₀ hZ hdim hone W (hval W F)
        (hval (weightedCylinder W.base₀) K) (hval W F')⟩
    value_stack₁ := fun W {a b b'} F K => by
      obtain ⟨F'⟩ := HQFT.StateSum.nonempty_filling W.toXCobordism a b'
      exact ⟨F', IsFillingValue.stack₁ hZ hdim hone W (hval W F)
        (hval (weightedCylinder W.base₁) K) (hval W F')⟩
    value_glue := @fun W₀ W₁ W f D h₀ h₁ hf hw a b b' d a' d' i l j F₀ F₁ => by
      obtain ⟨F, v, hv, e⟩ := IsFillingValue.exists_glue hZ D h₀ h₁ hf hw i l j hdim
        (fun F₀' => by
          obtain ⟨v', h'⟩ := exists_isFillingValue φ c N hN map F₀'
          exact (hone W₀ F₀' F₀ v' _ h' (hval W₀ F₀)) ▸ h') F₀ (hval W₁ F₁)
      exact ⟨F, (congrArg (· ∘ₗ _) (hone W F F _ v (hval W F) hv)).trans e⟩
    value_union := @fun W₁ W₂ W D h₀ h₁ hw a₁ b₁ a₂ b₂ F₁ F₂ =>
      ⟨F₁.union D F₂, IsFillingValue.union hZ D h₀ h₁ hw (hval W₁ F₁) (hval W₂ F₂)
        (hval W (F₁.union D F₂))⟩
    value_empty := @fun M hM m F =>
      IsFillingValue.eq_id_of_isEmpty hZ hM (hval (weightedCylinder M) F) }

end DefectTQFT.SurgeryHQFT

end
