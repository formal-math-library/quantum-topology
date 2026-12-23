/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Filling
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.UnionLaws
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.FillingSystem
import Canon.Lemmas.HQFT.StateSum.Cylinder.Stack

/-!
# From values of fillings to a filling system

A graph functor gives the spaces of marks, with their transports and decompositions.  Linear maps
of fillings that depend only on the ends, follow X-homeomorphisms and holonomies, stack, glue and
are multiplicative on disjoint unions then make a filling system: the idempotents are the maps of
the cylinders and are absorbed on both sides.

## Main definitions

* `DefectTQFT.SurgeryHQFT.MarkedValues`: linear maps of fillings, with their laws.
* `DefectTQFT.SurgeryHQFT.MarkedValues.toFillingSystem`: the filling system.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open scoped TensorProduct Manifold

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {A : Type u}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  (φ : FundamentalGroup.Concat X x ≃* G) (c : ∀ g, (γ.component g).FullSubcategory)
  {k : Type w} [Field k]
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

/-- Linear maps of fillings between the spaces of marks.  They depend only on the marks of the
ends, follow X-homeomorphisms and changes of map with the same holonomy, and turn stacking,
gluing and disjoint union into composition and tensor product. -/
structure MarkedValues where
  /-- The linear map of a filling. -/
  value : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold}, Filling W.toXCobordism a b →
    (obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b))
  value_eq : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F F' : Filling W.toXCobordism a b),
    value W F = value W F'
  value_map : ∀ {W W' : WeightedXCobordism X x}
    (F : W.toXCobordism.XHomeomorph W'.toXCobordism)
    (h₀ : IgnoresWeights map ∨ RespectsLagrangian W.base₀ W'.base₀ F.base₀)
    (h₁ : IgnoresWeights map ∨ RespectsLagrangian W.base₁ W'.base₁ F.base₁),
    (IgnoresWeights map ∨ W.weight = W'.weight) →
    ∀ {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
      {a' : Mark x W'.base₀.toXManifold} {b' : Mark x W'.base₁.toXManifold}
      (i : Mark.Iso F.base₀ a a') (j : Mark.Iso F.base₁ b b') (F₁ : Filling W.toXCobordism a b),
    ∃ F₂ : Filling W'.toXCobordism a' b',
      value W' F₂ ∘ₗ (markTransport φ c hZ (M := W.base₀) (N := W'.base₀) i h₀).toLinearMap =
        (markTransport φ c hZ (M := W.base₁) (N := W'.base₁) j h₁).toLinearMap ∘ₗ value W F₁
  value_holonomy : ∀ (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (g₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (g₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x),
    SameHolonomy ((𝓡∂ 3).boundary W.toXCobordism.W) g
      W.toXCobordism.charMap →
    ∀ (e₀ : W.base₀.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₀.toXManifold)
      (e₁ : W.base₁.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₁.toXManifold),
    (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
    ∀ (h₀ : IgnoresWeights map ∨
        RespectsLagrangian W.base₀ (withCharMap W g g₀ g₁).base₀ e₀)
      (h₁ : IgnoresWeights map ∨
        RespectsLagrangian W.base₁ (withCharMap W g g₀ g₁).base₁ e₁)
      {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
      {a' : Mark x (withCharMap W g g₀ g₁).base₀.toXManifold}
      {b' : Mark x (withCharMap W g g₀ g₁).base₁.toXManifold}
      (i : Mark.Iso e₀ a a') (j : Mark.Iso e₁ b b') (F₁ : Filling W.toXCobordism a b),
    ∃ F₂ : Filling (withCharMap W g g₀ g₁).toXCobordism a' b',
      value (withCharMap W g g₀ g₁) F₂ ∘ₗ (markTransport φ c hZ i h₀).toLinearMap =
        (markTransport φ c hZ j h₁).toLinearMap ∘ₗ value W F₁
  value_stack₀ : ∀ (W : WeightedXCobordism X x) {a a' : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b)
    (K : Filling W.toXCobordism.xBase₀.cylinderCobordism a' a),
    ∃ F' : Filling W.toXCobordism a' b,
      value W F' = value W F ∘ₗ
        (show obj (markSurface φ c W.base₀ a') →ₗ[k] obj (markSurface φ c W.base₀ a) from
          value (weightedCylinder W.base₀) K)
  value_stack₁ : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b b' : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b)
    (K : Filling W.toXCobordism.xBase₁.cylinderCobordism b b'),
    ∃ F' : Filling W.toXCobordism a b',
      value W F' =
        (show obj (markSurface φ c W.base₁ b) →ₗ[k] obj (markSurface φ c W.base₁ b') from
          value (weightedCylinder W.base₁) K) ∘ₗ value W F
  value_glue : ∀ {W₀ W₁ W : WeightedXCobordism X x}
    {f : W₀.toXCobordism.xBase₁.XHomeomorph W₁.toXCobordism.xBase₀}
    (D : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f)
    (h₀ : IgnoresWeights map ∨ RespectsLagrangian W₀.base₀ W.base₀ D.base₀)
    (h₁ : IgnoresWeights map ∨ RespectsLagrangian W₁.base₁ W.base₁ D.base₁)
    (hf : IgnoresWeights map ∨ RespectsLagrangian W₀.base₁ W₁.base₀ f),
    (IgnoresWeights map ∨ ∃ hf : RespectsLagrangian W₀.base₁ W₁.base₀ f,
      WeightedXCobordism.IsGluing W₀ W₁ W ⟨f, hf⟩ D) →
    ∀ {a : Mark x W₀.base₀.toXManifold} {b : Mark x W₀.base₁.toXManifold}
      {b' : Mark x W₁.base₀.toXManifold} {d : Mark x W₁.base₁.toXManifold}
      {a' : Mark x W.base₀.toXManifold} {d' : Mark x W.base₁.toXManifold}
      (i : Mark.Iso D.base₀ a a') (l : Mark.Iso f b b') (j : Mark.Iso D.base₁ d d')
      (F₀ : Filling W₀.toXCobordism a b) (F₁ : Filling W₁.toXCobordism b' d),
    ∃ F : Filling W.toXCobordism a' d',
      value W F ∘ₗ (markTransport φ c hZ (M := W₀.base₀) (N := W.base₀) i h₀).toLinearMap =
        (markTransport φ c hZ (M := W₁.base₁) (N := W.base₁) j h₁).toLinearMap ∘ₗ
          (value W₁ F₁ ∘ₗ
            ((markTransport φ c hZ (M := W₀.base₁) (N := W₁.base₀) l hf).toLinearMap ∘ₗ
              value W₀ F₀))
  value_union : ∀ {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (h₀ : IgnoresWeights map ∨ IsDirectSum W₁.base₀ W₂.base₀ W.base₀ D.base₀)
    (h₁ : IgnoresWeights map ∨ IsDirectSum W₁.base₁ W₂.base₁ W.base₁ D.base₁),
    (IgnoresWeights map ∨ W.weight = W₁.weight + W₂.weight) →
    ∀ {a₁ : Mark x W₁.base₀.toXManifold} {b₁ : Mark x W₁.base₁.toXManifold}
      {a₂ : Mark x W₂.base₀.toXManifold} {b₂ : Mark x W₂.base₁.toXManifold}
      (F₁ : Filling W₁.toXCobordism a₁ b₁) (F₂ : Filling W₂.toXCobordism a₂ b₂),
    ∃ F : Filling W.toXCobordism (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂)
        (Mark.union (L := W.base₁.toXManifold) D.base₁ b₁ b₂),
      (markUnionEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ φ c b₁ b₂ hZ
          h₁).toLinearMap ∘ₗ value W F =
        TensorProduct.map (value W₁ F₁) (value W₂ F₂) ∘ₗ
          (markUnionEquiv (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ φ c a₁ a₂ hZ
            h₀).toLinearMap
  value_empty : ∀ {M : ExtendedXSurface X x}, IsEmpty M.toXManifold.M →
    ∀ {m : Mark x M.toXManifold} (F : Filling M.toXManifold.cylinderCobordism m m),
      (show obj (markSurface φ c M m) →ₗ[k] obj (markSurface φ c M m) from
        value (weightedCylinder M) F) = LinearMap.id

namespace MarkedValues

variable {φ c hZ} (V : MarkedValues φ c hZ) [PathConnectedSpace X]

/-- The idempotent of a mark: the map of the cylinder. -/
def idem (M : ExtendedXSurface X x) (m : Mark x M.toXManifold) :
    obj (markSurface φ c M m) →ₗ[k] obj (markSurface φ c M m) :=
  V.value (weightedCylinder M) (HQFT.StateSum.nonempty_filling (weightedCylinder M).toXCobordism m m).some

/-- The cylinder at the incoming end is absorbed. -/
theorem value_comp_idem (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b) :
    V.value W F ∘ₗ V.idem W.base₀ a = V.value W F := by
  obtain ⟨F', hF'⟩ := V.value_stack₀ W F
    (HQFT.StateSum.nonempty_filling W.toXCobordism.xBase₀.cylinderCobordism a a).some
  exact hF'.symm.trans (V.value_eq W F' F)

/-- The cylinder at the outgoing end is absorbed. -/
theorem idem_comp_value (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b) :
    V.idem W.base₁ b ∘ₗ V.value W F = V.value W F := by
  obtain ⟨F', hF'⟩ := V.value_stack₁ W F
    (HQFT.StateSum.nonempty_filling W.toXCobordism.xBase₁.cylinderCobordism b b).some
  exact hF'.symm.trans (V.value_eq W F' F)

/-- A map between its idempotents is itself. -/
theorem sandwich (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b) :
    V.idem W.base₁ b ∘ₗ V.value W F ∘ₗ V.idem W.base₀ a = V.value W F := by
  rw [V.value_comp_idem, V.idem_comp_value]

/-- The filling system of the values of fillings. -/
def toFillingSystem (hfin : ∀ S, Module.Finite k (obj S)) : FillingSystem.{v', w} X x k where
  free := IgnoresWeights map
  Space M m := obj (markSurface φ c M m)
  group _ _ := inferInstance
  module _ _ := inferInstance
  finite _ _ := hfin _
  idem := V.idem
  transport i h := markTransport φ c hZ i h
  transport_refl i h := markTransport_refl φ c hZ i h
  transport_trans he i j l hf hg hh := markTransport_trans φ c hZ he i j l hf hg hh
  transport_idem := @fun M N f m m' i h => by
    obtain ⟨F, hF⟩ := V.value_map (W := weightedCylinder M) (W' := weightedCylinder N)
      (XManifold.cylinderMap f) h h (Or.inr rfl) i i
      (HQFT.StateSum.nonempty_filling (weightedCylinder M).toXCobordism m m).some
    exact hF.symm.trans (congrArg (· ∘ₗ (markTransport φ c hZ i h).toLinearMap)
      (V.value_eq (weightedCylinder N) F _))
  value W _ _ F := V.value W F
  nonempty_filling W a b := HQFT.StateSum.nonempty_filling W.toXCobordism a b
  value_eq W _ _ F F' := by rw [V.value_eq W F F']
  value_collar M m := ⟨_, V.sandwich (weightedCylinder M) (HQFT.StateSum.nonempty_filling (weightedCylinder M).toXCobordism m m).some⟩
  value_map := @fun W W' F h₀ h₁ hw a b a' b' i j F₁ => by
    obtain ⟨F₂, h⟩ := V.value_map F h₀ h₁ hw i j F₁
    exact ⟨F₂, by rw [V.sandwich, V.sandwich]; exact h⟩
  value_holonomy W g g₀ g₁ hg e₀ e₁ he₀ he₁ h₀ h₁ _ _ _ _ i j F₁ := by
    obtain ⟨F₂, h⟩ := V.value_holonomy W g g₀ g₁ hg e₀ e₁ he₀ he₁ h₀ h₁ i j F₁
    exact ⟨F₂, by rw [V.sandwich, V.sandwich]; exact h⟩
  value_stack₀ W a a' b F K := by
    obtain ⟨F', h⟩ := V.value_stack₀ W F K
    refine ⟨F', ?_⟩
    rw [V.sandwich, V.sandwich, h]
    exact congrArg (V.value W F ∘ₗ ·) (V.sandwich (weightedCylinder W.base₀) K).symm
  value_stack₁ W a b b' F K := by
    obtain ⟨F', h⟩ := V.value_stack₁ W F K
    refine ⟨F', ?_⟩
    rw [V.sandwich, V.sandwich, h]
    exact congrArg (· ∘ₗ V.value W F) (V.sandwich (weightedCylinder W.base₁) K).symm
  value_glue := @fun W₀ W₁ W f D h₀ h₁ hf hw a b b' d a' d' i l j F₀ F₁ => by
    obtain ⟨F, h⟩ := V.value_glue D h₀ h₁ hf hw i l j F₀ F₁
    exact ⟨F, by rw [V.sandwich, V.sandwich, V.sandwich]; exact h⟩
  unionEquiv D hD a b := markUnionEquiv D φ c a b hZ hD
  transport_union := @fun M N L M' N' L' D hD D' hD' f g h hi hj a b a' b' i j hf hg hh =>
    markTransport_union φ c hZ D hD D' hD' h hi hj i j hf hg hh
  transport_unionSwap D hD D' hD' hi hj a b hL y :=
    markTransport_unionSwap φ c hZ D hD D' hD' hi hj a b hL y
  transport_unionAssoc D₁ hD₁ D₂ hD₂ E₁ hE₁ E₂ hE₂ h₁ h₂ h₃ a b d hL y :=
    markTransport_unionAssoc φ c hZ D₁ hD₁ D₂ hD₂ E₁ hE₁ E₂ hE₂ h₁ h₂ h₃ a b d hL y
  value_union := @fun W₁ W₂ W D h₀ h₁ hw a₁ b₁ a₂ b₂ F₁ F₂ => by
    obtain ⟨F, h⟩ := V.value_union D h₀ h₁ hw F₁ F₂
    exact ⟨F, (congrArg ((markUnionEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ φ
      c b₁ b₂ hZ h₁).toLinearMap ∘ₗ ·) (V.sandwich W F)).trans (h.trans (by
        rw [V.sandwich, V.sandwich]))⟩
  unit hM m := markUnit φ c hZ hM m
  idem_empty hM m := V.value_empty hM _
  unit_transport hM hN _ _ _ i h y := markUnit_transport φ c hZ hM hN i h y
  transport_unionEmpty D hD hN e he h a b y :=
    markTransport_unionEmpty φ c hZ D hD (hN := hN) e he h a b y

end MarkedValues

end DefectTQFT.SurgeryHQFT

end
