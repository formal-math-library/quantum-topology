/-
Operators on the tensor product of two D-modules on a group.
-/
import Canon.Lemmas.ComplementaryLemmas.TwistedProduct.Relations

/-!
# Two D-modules on a group and the operators on their tensor product

On the tensor product `M ⊗ N` of two D-modules on a group the operators of `M` commute with those of
`N`, so the relations of `ComplementaryLemmas.TwistedProduct.Relations` hold for them.  This file writes
the operators that occur there by maps of tensor products, and puts the relations together.

## Main results

All names are in `ComplementaryLemmas.TwistedProduct`.

* `isAction_tensorFirst`, `isAction_tensorSecond`: the two structures of a D-module on the twisted
  product.
* `commute_tensor`: they commute.
* `isAction_tensorDagger`: the structure of the dagger product.
* `tensorTwisted_apply`, `tensorBoth_apply`, `tensorDagger_apply`: the operators as maps of tensor
  products.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct

namespace ComplementaryLemmas.TwistedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {g : Type*} [LieRing g] [LieAlgebra k g] {L R : g →ₗ⁅k⁆ Derivation k A A}
  {coad : g →ₗ[k] A ⊗[k] g}

/-- Actions are carried along by a homomorphism of algebras. -/
theorem IsAction.map {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
    {m : A →ₐ[k] B} {l r : g →ₗ⁅k⁆ B} (h : IsAction L R coad m l r) (φ : B →ₐ[k] B') :
    IsAction L R coad (φ.comp m) (φ.toLieHom.comp l) (φ.toLieHom.comp r) where
  commute x y := (h.commute x y).map φ
  lie_left x f := by
    have e := congrArg φ (h.lie_left x f)
    rw [Ring.lie_def, map_sub, map_mul, map_mul] at e
    exact e
  lie_right x f := by
    have e := congrArg φ (h.lie_right x f)
    rw [Ring.lie_def, map_sub, map_mul, map_mul] at e
    exact e
  right_eq x := by
    have e : φ.toLinearMap ∘ₗ prodMap m.toLinearMap (l : g →ₗ[k] B) =
        prodMap (φ.comp m).toLinearMap (φ.toLieHom.comp l : g →ₗ[k] B') :=
      TensorProduct.ext' fun f y => map_mul φ (m f) (l y)
    have e' := congrArg φ (h.right_eq x)
    rw [map_neg] at e'
    exact e'.trans (congrArg Neg.neg (LinearMap.congr_fun e (coad x)))

/-- The operators of an action: functions, left and right translations. -/
def operators {B : Type*} [Ring B] [Algebra k B] (m : A →ₐ[k] B) (l r : g →ₗ⁅k⁆ B) : Set B :=
  Set.range m ∪ Set.range l ∪ Set.range r

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Functions acting on the first factor. -/
abbrev first (N : Type*) [AddCommGroup N] [Module k N] (m : A →ₐ[k] Module.End k M) :
    A →ₐ[k] Module.End k (M ⊗[k] N) := (Module.End.rTensorAlgHom k M N).comp m

/-- Functions acting on the second factor. -/
abbrev second (M : Type*) [AddCommGroup M] [Module k M] (m : A →ₐ[k] Module.End k N) :
    A →ₐ[k] Module.End k (M ⊗[k] N) := (Module.End.lTensorAlgHom k N M).comp m

/-- A Lie algebra acting on the first factor. -/
abbrev firstLie (N : Type*) [AddCommGroup N] [Module k N] (l : g →ₗ⁅k⁆ Module.End k M) :
    g →ₗ⁅k⁆ Module.End k (M ⊗[k] N) := (Module.End.rTensorAlgHom k M N).toLieHom.comp l

/-- A Lie algebra acting on the second factor. -/
abbrev secondLie (M : Type*) [AddCommGroup M] [Module k M] (l : g →ₗ⁅k⁆ Module.End k N) :
    g →ₗ⁅k⁆ Module.End k (M ⊗[k] N) := (Module.End.lTensorAlgHom k N M).toLieHom.comp l

/-- Operators on the two factors commute. -/
theorem commute_factors (a : Module.End k M) (b : Module.End k N) :
    Commute (Module.End.rTensorAlgHom k M N a) (Module.End.lTensorAlgHom k N M b) :=
  TensorProduct.ext' fun _ _ => rfl

variable (h : IsTranslationFrame L R coad)

section First

variable (m : A →ₐ[k] Module.End k M) (ρ : g →ₗ⁅k⁆ Module.End k N)

/-- The twisted action of a Lie algebra that acts on the second factor. -/
def tensorTwisted : g →ₗ⁅k⁆ Module.End k (M ⊗[k] N) :=
  twisted h (m := first N m) (ρ := secondLie M ρ) fun _ _ => commute_factors _ _

/-- The twisted action as a map of tensor products. -/
theorem tensorTwisted_apply (x : g) : tensorTwisted h m ρ x =
    TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) M N M N).compl₁₂
      (m.toLinearMap ∘ₗ antipode k) ρ.toLinearMap) (coad x) := by
  have e : prodMap (inverse (first N m)).toLinearMap
      (secondLie M ρ : g →ₗ[k] Module.End k (M ⊗[k] N)) = TensorProduct.lift
        ((TensorProduct.mapBilinear (RingHom.id k) M N M N).compl₁₂
          (m.toLinearMap ∘ₗ antipode k) ρ.toLinearMap) :=
    TensorProduct.ext' fun f y => TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun e (coad x)

variable {m} {l r : g →ₗ⁅k⁆ Module.End k M} (hD : IsAction L R coad m l r)

/-- Left translations of the first point, with the product of the two points fixed. -/
def tensorLeft : g →ₗ⁅k⁆ Module.End k (M ⊗[k] N) :=
  leftFirst h (hD.map (Module.End.rTensorAlgHom k M N)) (ρ := secondLie M ρ)
    (fun _ _ => commute_factors _ _) fun _ _ => commute_factors _ _

/-- These left translations as a difference. -/
theorem tensorLeft_apply (x : g) :
    tensorLeft h ρ hD x = (l x).rTensor N - tensorTwisted h m ρ x := rfl

/-- The diagonal right translations. -/
def tensorRight (r : g →ₗ⁅k⁆ Module.End k M) : g →ₗ⁅k⁆ Module.End k (M ⊗[k] N) :=
  rightFirst (r := firstLie N r) (ρ := secondLie M ρ) fun _ _ => commute_factors _ _

/-- **The first structure of a D-module on the twisted product.** -/
theorem isAction_tensorFirst :
    IsAction L R coad (first N m) (tensorLeft h ρ hD) (tensorRight ρ r) :=
  isAction_first h (hD.map (Module.End.rTensorAlgHom k M N)) (fun _ _ => commute_factors _ _)
    (fun _ _ => commute_factors _ _) fun _ _ => commute_factors _ _

end First

section Second

/-- Functions of the product of the two points. -/
def tensorBoth (m₁ : A →ₐ[k] Module.End k M) (m₂ : A →ₐ[k] Module.End k N) :
    A →ₐ[k] Module.End k (M ⊗[k] N) :=
  both (m₁ := first N m₁) (m₂ := second M m₂) fun _ _ => commute_factors _ _

/-- Functions of the product of the two points, as maps of tensor products. -/
theorem tensorBoth_apply (m₁ : A →ₐ[k] Module.End k M) (m₂ : A →ₐ[k] Module.End k N) (f : A) :
    tensorBoth m₁ m₂ f =
      TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) M N M N).compl₁₂
        m₁.toLinearMap m₂.toLinearMap) (comul f) := by
  have hc : ∀ a b, Commute (first N m₁ a) (second M m₂ b) := fun _ _ => commute_factors _ _
  have e : (Algebra.TensorProduct.lift (first N m₁) (second M m₂) hc).toLinearMap =
      TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) M N M N).compl₁₂
        m₁.toLinearMap m₂.toLinearMap) :=
    TensorProduct.ext' fun a b => by
      refine (Algebra.TensorProduct.lift_tmul _ _ hc a b).trans ?_
      exact TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun e (comul f)

variable {m₁ : A →ₐ[k] Module.End k M} {l₁ r₁ : g →ₗ⁅k⁆ Module.End k M}
  {m₂ : A →ₐ[k] Module.End k N} {l₂ r₂ : g →ₗ⁅k⁆ Module.End k N}
  (h₁ : IsAction L R coad m₁ l₁ r₁) (h₂ : IsAction L R coad m₂ l₂ r₂)

include h₂ in
/-- **The second structure of a D-module on the twisted product.** -/
theorem isAction_tensorSecond :
    IsAction L R coad (tensorBoth m₁ m₂) (tensorTwisted h m₁ l₂) (secondLie M r₂) :=
  isAction_second h (h₂.map (Module.End.lTensorAlgHom k N M)) (fun _ _ => commute_factors _ _)
    (fun _ _ => commute_factors _ _) fun _ _ => commute_factors _ _

include h₂ in
/-- **The two structures commute**: functions, left and right translations of the first one with
those of the second one. -/
theorem commute_tensor : ∀ b ∈ operators (first N m₁) (tensorLeft h l₂ h₁) (tensorRight l₂ r₁),
    ∀ c ∈ operators (tensorBoth m₁ m₂) (tensorTwisted h m₁ l₂) (secondLie M r₂), Commute b c := by
  have h₁' := h₁.map (Module.End.rTensorAlgHom k M N)
  have h₂' := h₂.map (Module.End.lTensorAlgHom k N M)
  have hc : ∀ a b, Commute (Module.End.rTensorAlgHom k M N a) (Module.End.lTensorAlgHom k N M b) :=
    commute_factors
  rintro _ ((⟨f, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) _ ((⟨f', rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩)
  · exact commute_both_left (m₁ := first N m₁) (m₂ := second M m₂) (fun _ _ => hc _ _) f f'
  · exact commute_twisted h (m := first N m₁) (ρ := secondLie M l₂) (fun _ _ => hc _ _) f y
  · exact hc _ _
  · exact commute_leftFirst_both h h₁' h₂' (fun _ _ => hc _ _) (fun _ _ => hc _ _)
      (fun _ _ => hc _ _) (fun _ _ => hc _ _) x f'
  · exact commute_leftFirst_twisted h h₁' (ρ := secondLie M l₂) (fun _ _ => hc _ _)
      (fun _ _ => hc _ _) x y
  · exact (hc _ _).sub_left (commute_prodMap (m := inverse (first N m₁)) (ρ := secondLie M l₂)
      (fun _ => hc _ _) (fun z => h₂'.commute z y) _)
  · exact commute_rightFirst_both h h₁' h₂' (fun _ _ => hc _ _) (fun _ _ => hc _ _)
      (fun _ _ => hc _ _) (fun _ _ => hc _ _) x f'
  · exact commute_rightFirst_twisted h h₁' (ρ := secondLie M l₂) (fun _ _ => hc _ _)
      (fun _ _ => hc _ _) x y
  · exact (hc _ _).add_left (h₂'.commute x y)

/-- The right translations of the dagger product. -/
def tensorDagger (r₁ : g →ₗ⁅k⁆ Module.End k M) (m₂ : A →ₐ[k] Module.End k N) :
    g →ₗ⁅k⁆ Module.End k (M ⊗[k] N) :=
  daggerRight h (r₁ := firstLie N r₁) (m₂ := second M m₂) fun _ _ => (commute_factors _ _).symm

/-- The right translations of the dagger product, as maps of tensor products. -/
theorem tensorDagger_apply (r₁ : g →ₗ⁅k⁆ Module.End k M) (m₂ : A →ₐ[k] Module.End k N) (x : g) :
    tensorDagger h r₁ m₂ x =
      TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) M N M N).compl₁₂
        r₁.toLinearMap m₂.toLinearMap) (TensorProduct.comm k A g (coad x)) := by
  have e : prodMap (second M m₂).toLinearMap
      (firstLie N r₁ : g →ₗ[k] Module.End k (M ⊗[k] N)) = TensorProduct.lift
        ((TensorProduct.mapBilinear (RingHom.id k) M N M N).compl₁₂
          r₁.toLinearMap m₂.toLinearMap) ∘ₗ (TensorProduct.comm k A g).toLinearMap :=
    TensorProduct.ext' fun f y => TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun e (coad x)

include h₁ in
/-- **The structure of a D-module on the dagger product.** -/
theorem isAction_tensorDagger :
    IsAction L R coad (tensorBoth m₁ m₂) (firstLie N l₁) (tensorDagger h r₁ m₂) :=
  isAction_dagger h (h₁.map (Module.End.rTensorAlgHom k M N)) (fun _ _ => commute_factors _ _)
    (fun _ _ => (commute_factors _ _).symm) fun _ _ => (commute_factors _ _).symm

include h₁ h₂ in
/-- The dagger product commutes with the diagonal right translations of the twisted product, along
which semi-infinite cohomology is taken. -/
theorem commute_right_dagger (x : g) :
    ∀ c ∈ operators (tensorBoth m₁ m₂) (firstLie N l₁) (tensorDagger h r₁ m₂),
      Commute (tensorRight l₂ r₁ x) c := by
  have h₁' := h₁.map (Module.End.rTensorAlgHom k M N)
  have h₂' := h₂.map (Module.End.lTensorAlgHom k N M)
  have hc : ∀ a b, Commute (Module.End.rTensorAlgHom k M N a) (Module.End.lTensorAlgHom k N M b) :=
    commute_factors
  rintro _ ((⟨f, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩)
  · exact commute_rightFirst_both h h₁' h₂' (fun _ _ => hc _ _) (fun _ _ => hc _ _)
      (fun _ _ => hc _ _) (fun _ _ => hc _ _) x f
  · exact (h₁'.commute y x).symm.add_left (hc _ _).symm
  · exact commute_rightFirst_dagger h h₂' (fun _ _ => (hc _ _).symm) (fun _ _ => hc _ _) x y

end Second

end ComplementaryLemmas.TwistedProduct
