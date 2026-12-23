/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushOpen
import Canon.Lemmas.KTheory.SectionProduct
import Canon.Lemmas.KTheory.TwistingClasses

/-!
# Exterior products and open push-forwards of twisted `K`-groups

For algebras `A` and `B` without unit the product `K_0(A) × K_0(B) → K_0(A ⊗ B)` is read with
units adjoined.  A pairing of twistings over a homeomorphism, as the identity of `X₁ × X₂`, maps the
tensor product of the algebras of sections to the sections over the product, and so gives the
exterior product of the twisted groups.  The push-forward along an open embedding restricts to a
homomorphism of the twisted groups.

## Main definitions

* `KTheory.nonUnitalCross`: the product for algebras without unit.
* `KTheory.CompactOperatorBundle.Pairing.exteriorProduct`: the exterior product.
* `KTheory.CompactOperatorBundle.twistedPushOpen`: the push-forward.
-/

noncomputable section

open Topology
open scoped TensorProduct

namespace KTheory

section NonUnital

variable {A B C G : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [Group G]
  [TopologicalSpace G] {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
  {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)}
  {γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)} {a : G → A →ₙₐ[ℂ] A} {b : G → B →ₙₐ[ℂ] B}
  {c : G → C →ₙₐ[ℂ] C} (ha : ∀ g x, α g (x : A) = (a g x : A))
  (hb : ∀ g y, β g (y : B) = (b g y : B)) (hc : ∀ g z, γ g (z : C) = (c g z : C))

/-- The map `K_0^G(A ⊗ B) → K_0^G(A⁺ ⊗ B⁺)`. -/
def tensorK0 : nonUnitalK0 (nonUnitalTensorAction_coe ha hb) →+ equivariantK0 (tensorAction α β) :=
  (equivariantK0.map (tensorInclusion A B) (tensorInclusion_action ha hb)).comp
    (nonUnitalK0 (nonUnitalTensorAction_coe ha hb)).subtype

/-- The map `K_0^G(A ⊗ B) → K_0^G(A⁺ ⊗ B⁺)` is injective. -/
theorem injective_tensorK0 : Function.Injective (tensorK0 ha hb) :=
  (injective_map_tensorInclusion ha hb).comp Subtype.val_injective

/-- The product over `A⁺ ⊗ B⁺` of two classes of rank zero comes from `K_0^G(A ⊗ B)`. -/
theorem cross_mem_range_tensorK0 {x : equivariantK0 α} (hx : x ∈ nonUnitalK0 ha)
    (y : nonUnitalK0 hb) :
    ((equivariantK0.cross (tensorMaps α β) x).comp (nonUnitalK0 hb).subtype) y ∈
      (tensorK0 ha hb).range := by
  obtain ⟨w, hw, h⟩ := exists_map_tensorInclusion_eq_cross ha hb hx y.2
  exact ⟨⟨w, hw⟩, h⟩

/-- The **product** `K_0^G(A) × K_0^G(B) → K_0^G(A ⊗ B)` for algebras without unit: the product of
`x` and `y` is the class that becomes their product over `A⁺ ⊗ B⁺`. -/
def nonUnitalCross :
    nonUnitalK0 ha →+ nonUnitalK0 hb →+ nonUnitalK0 (nonUnitalTensorAction_coe ha hb) :=
  AddMonoidHom.mk' (fun x =>
      (AddMonoidHom.ofInjective (injective_tensorK0 ha hb)).symm.toAddMonoidHom.comp
        (((equivariantK0.cross (tensorMaps α β) x.1).comp (nonUnitalK0 hb).subtype).codRestrict
          (tensorK0 ha hb).range (cross_mem_range_tensorK0 ha hb x.2)))
    fun x x' => AddMonoidHom.ext fun y => by
      refine Eq.trans (congrArg (AddMonoidHom.ofInjective (injective_tensorK0 ha hb)).symm ?_)
        (map_add _ _ _)
      exact Subtype.ext
        (DFunLike.congr_fun (map_add (equivariantK0.cross (tensorMaps α β)) x.1 x'.1) y.1)

/-- The product `K_0^G(A) × K_0^G(B) → K_0^G(C)` along an equivariant map `m : A ⊗ B → C`. -/
def productAlong (m : A ⊗[ℂ] B →ₙₐ[ℂ] C) (hm : ∀ g x y, m (a g x ⊗ₜ b g y) = c g (m (x ⊗ₜ y))) :
    nonUnitalK0 ha →+ nonUnitalK0 hb →+ nonUnitalK0 hc :=
  (nonUnitalCross ha hb).compr₂ (nonUnitalK0Map (nonUnitalTensorAction_coe ha hb) hc m fun g t => by
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]
    | tmul x y => exact hm g x y)

end NonUnital

namespace CompactOperatorBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section product

variable {X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- The product of sections `Γ(τ₁) ⊗ Γ(τ₂) → Γ(τ)`: the value of `a ⊗ b` at the product of the
frames `p` and `q` is the operator `a(p) ⊗ b(q)`. -/
def Pairing.sectionProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) :
    τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra :=
  Classical.choose (show ∃ t : τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra,
      ∀ a b p q, (t (a ⊗ₜ b)).1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q) from
    μ.exists_sectionProduct hf)

/-- The **exterior product** `K^{τ₁}_G(X₁) × K^{τ₂}_G(X₂) → K^τ_G(X)` of a pairing of twistings over
a homeomorphism of `X₁ × X₂` with `X`: the product
`K_0(Γ(τ₁)) × K_0(Γ(τ₂)) → K_0(Γ(τ₁) ⊗ Γ(τ₂))` of the algebras of sections, followed by the map that
the product of sections induces.  Through a completion of the tensor product it is the same map:
`KTheory.CompactOperatorBundle.Pairing.exteriorProduct_eq_of_completion`.  Its value at two classes
is their product in `K_0` of the algebra that a unit and the sections `a ⊗ 1`, `1 ⊗ b` and `c`
generate, and no other class is (`KTheory.CompactOperatorBundle.Pairing.exteriorProduct_eq_iff`).

See more: standard textbooks
Convention: the homeomorphism is the identity for the product itself, and one group acts on both factors; the algebras have no unit, so their product is read with units adjoined; the tensor product is the algebraic one, whose classes go to `K_0(Γ(τ))` as those of a completion do. -/
def Pairing.exteriorProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) :
    τ₁.twistedK →+ τ₂.twistedK →+ τ.twistedK :=
  productAlong τ₁.action_inr τ₂.action_inr τ.action_inr (μ.sectionProduct hf)
    (μ.translate_tensor hf (Classical.choose_spec (μ.exists_sectionProduct hf)))

end product

variable {X Y Z H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] [T2Space Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- The push-forward along an open embedding, as a homomorphism of the twisted groups. -/
def twistedPushOpen (τ : CompactOperatorBundle G X H P) (a : EquivariantMap G Y X)
    (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z) (hab : ∀ y, b.1 (j.1 y) = a.1 y)
    (hj : IsOpenEmbedding j.1) : (τ.pullback a).twistedK →+ (τ.pullback b).twistedK :=
  ((τ.pushOpen a b j hab hj).comp (τ.pullback a).twistedK.subtype).codRestrict _ fun x =>
    τ.pushOpen_mem_twistedK a b j hab hj x.2

end CompactOperatorBundle

end KTheory
