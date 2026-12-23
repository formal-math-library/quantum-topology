/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.ExtendedTheory
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.FillingKernel
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MarkedValuesAssemble

/-!
# The theory of a graph functor

The marked values of a graph functor give a filling system, hence a homotopy quantum field theory
with gluing anomaly, whose values on closed manifolds are the linear maps of any fillings; if the
graph functor ignores weights, it comes from a theory without extension data.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_extendedHQFT`: the theory, with its closed values.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open scoped Manifold

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X} [PathConnectedSpace X]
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

include hZ in
/-- **The theory of a graph functor.**  Its closed values are the linear maps of fillings; a
functor that ignores weights gives a theory without extension data. -/
theorem exists_extendedHQFT (hfin : ∀ S, Module.Finite k (obj S))
    (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hinv : ∀ (W : WeightedXCobordism X x) (a : Mark x W.base₀.toXManifold)
      (b : Mark x W.base₁.toXManifold),
      IsChangeInvariant (d := 2) W.toXCobordism.orientation.toOrientation
        fun (T : TriangulationB W.toXCobordism.W) ε h =>
          triangulationValue (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b) c N
            hN (cobordismBordism W.toXCobordism) map W.weight T ε h) :
    ∃ E : ExtendedHQFT X x k,
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M) (a : Mark x W.base₀.toXManifold)
        (b : Mark x W.base₁.toXManifold) (F : Filling W.toXCobordism a b)
        (v : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)),
        IsFillingValue φ c N hN map F v →
          E.value W h₀ h₁ = markUnit φ c hZ (M := W.base₁) h₁ b
            (v ((markUnit φ c hZ (M := W.base₀) h₀ a).symm 1))) ∧
      (IgnoresWeights map → ∃ H : HQFT.{0} X x 2 k, (ExtendedHQFT.ofHQFT H).IsIsomorphic E ∧
        ∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
          (h₁ : IsEmpty W.toXCobordism.xBase₁.M),
          H.unitIso W.toXCobordism.xBase₁ h₁
            (H.τ W.toXCobordism ((H.unitIso W.toXCobordism.xBase₀ h₀).symm 1)) =
              E.value W h₀ h₁) := by
  let V := markedValues φ c N hN hZ hdim hinv
  let K := (V.toFillingSystem hfin).toExtendedKernel
  refine ⟨K.toExtendedHQFT, fun W h₀ h₁ a b F v hv => ?_, fun hw => ⟨K.toHQFT hw,
    K.ofHQFT_toHQFT_isIsomorphic hw, fun W h₀ h₁ => K.toHQFT_closed_value hw W h₀ h₁⟩⟩
  refine (K.toExtendedHQFT_closed_value W h₀ h₁ a b).trans ?_
  have e : (V.toFillingSystem hfin).collared W a b = v :=
    (((V.toFillingSystem hfin).collared_eq F).trans (V.sandwich W F)).trans
      (IsFillingValue.eq φ c N hN hZ (exists_isFillingValue φ c N hN map F).choose_spec hv)
  exact congrArg (markUnit φ c hZ (M := W.base₁) h₁ b) (LinearMap.congr_fun e _)

end DefectTQFT.SurgeryHQFT

end
