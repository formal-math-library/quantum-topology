/-
Powers of an object indexed by the components of closed one-manifolds.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.Bordism.DiffeoFunctor
import Canon.Lemmas.Bordism.ComponentOrthogonal

/-!
# Powers indexed by components

The powers of an object of a symmetric monoidal category are a symmetric monoidal functor of the
finite set of factors.  With the components of a closed one-manifold as factors they are a functor
of diffeomorphisms.

## Main definitions

* `CategoryTheory.PowerFunctor C`: a symmetric monoidal functor of finite sets and bijections.
* `CategoryTheory.PowerFunctor.diffeoFunctor`: the functor of diffeomorphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory

attribute [local instance] BordismB.ClosedOrientedManifold.finite_connectedComponents
  BordismB.isEmpty_components_empty

/-- The components of a disjoint union. -/
abbrev BordismB.componentsSum {m : ℕ} (M N : ClosedOrientedManifold m) :
    ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ≃
      ConnectedComponents (M.sum N).carrier :=
  (ConnectedComponents.equivSum M.carrier N.carrier).symm

namespace CategoryTheory

open BordismB

/-- A symmetric monoidal functor of finite sets and bijections. -/
structure PowerFunctor (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C] where
  /-- The value on a set. -/
  obj : Type → C
  /-- The value on a bijection. -/
  congr : ∀ {ι κ : Type} [Finite ι] [Finite κ], (ι ≃ κ) → (obj ι ≅ obj κ)
  /-- The value on a disjoint union, its parts being placed along a bijection. -/
  sum : ∀ {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ], (ι ⊕ κ ≃ τ) → (obj ι ⊗ obj κ ≅ obj τ)
  /-- The value on an empty set. -/
  empty : ∀ (ι : Type) [IsEmpty ι], 𝟙_ C ≅ obj ι
  congr_refl : ∀ {ι : Type} [Finite ι], (congr (Equiv.refl ι)).hom = 𝟙 (obj ι)
  congr_comp : ∀ {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ] (σ : ι ≃ κ) (σ' : κ ≃ τ),
    (congr σ).hom ≫ (congr σ').hom = (congr (σ.trans σ')).hom
  sum_comp_congr : ∀ {ι κ τ ρ : Type} [Finite ι] [Finite κ] [Finite τ] [Finite ρ]
    (e : ι ⊕ κ ≃ τ) (σ : τ ≃ ρ), (sum e).hom ≫ (congr σ).hom = (sum (e.trans σ)).hom
  tensorHom_comp_sum : ∀ {ι κ ι' κ' τ : Type} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    [Finite τ] (σ : ι ≃ ι') (σ' : κ ≃ κ') (e : ι' ⊕ κ' ≃ τ),
    ((congr σ).hom ⊗ₘ (congr σ').hom) ≫ (sum e).hom = (sum ((σ.sumCongr σ').trans e)).hom
  sum_assoc : ∀ {ι κ ρ τ μ ν : Type} [Finite ι] [Finite κ] [Finite ρ] [Finite τ] [Finite μ]
    [Finite ν] (e₁ : ι ⊕ κ ≃ τ) (e₂ : τ ⊕ ρ ≃ μ) (e₃ : κ ⊕ ρ ≃ ν) (e₄ : ι ⊕ ν ≃ μ),
    (Equiv.sumAssoc ι κ ρ).trans (((Equiv.refl ι).sumCongr e₃).trans e₄) =
      (e₁.sumCongr (Equiv.refl ρ)).trans e₂ →
    (sum e₁).hom ▷ obj ρ ≫ (sum e₂).hom =
      (α_ (obj ι) (obj κ) (obj ρ)).hom ≫ obj ι ◁ (sum e₃).hom ≫ (sum e₄).hom
  braiding_comp_sum : ∀ {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ] (e : κ ⊕ ι ≃ τ),
    (β_ (obj ι) (obj κ)).hom ≫ (sum e).hom = (sum ((Equiv.sumComm ι κ).trans e)).hom
  whiskerLeft_empty_comp_sum : ∀ {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ] [IsEmpty κ]
    (e : ι ⊕ κ ≃ τ), obj ι ◁ (empty κ).hom ≫ (sum e).hom =
      (ρ_ (obj ι)).hom ≫ (congr ((Equiv.sumEmpty ι κ).symm.trans e)).hom

namespace PowerFunctor

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] (P : PowerFunctor C)

/-- The powers indexed by the components of closed one-manifolds, as a functor of
diffeomorphisms. -/
def diffeoFunctor : DiffeoFunctor C where
  obj M := P.obj (ConnectedComponents M.carrier)
  map d _ := (P.congr (componentsCongr d)).hom
  map_refl M := by
    refine (congrArg (fun e ↦ (P.congr e).hom) (Equiv.ext fun x ↦ ?_)).trans P.congr_refl
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl
  map_trans d _ e _ := by
    refine (congrArg (fun e ↦ (P.congr e).hom) (Equiv.ext fun x ↦ ?_)).trans
      (P.congr_comp _ _).symm
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl
  map_circle d _ := by
    refine (congrArg (fun e ↦ (P.congr e).hom) (Equiv.ext fun x ↦ ?_)).trans P.congr_refl
    exact circleComponent.symm.injective rfl
  sum M N := P.sum (componentsSum M N)
  empty := P.empty _
  sum_map d _ e _ := by
    refine (P.sum_comp_congr _ _).trans (Eq.trans ?_ (P.tensorHom_comp_sum _ _ _).symm)
    refine congrArg (fun e ↦ (P.sum e).hom) (Equiv.ext fun x ↦ ?_)
    obtain x | x := x <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x <;> rfl
  sum_assoc M N L := by
    refine (congrArg (CategoryStruct.comp _) (P.sum_comp_congr _ _)).trans
      (P.sum_assoc _ _ _ _ (Equiv.ext fun x ↦ ?_))
    obtain ((x | x) | x) := x <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x <;> rfl
  sum_comm M N := by
    refine (P.sum_comp_congr _ _).trans (Eq.trans ?_ (P.braiding_comp_sum _).symm)
    refine congrArg (fun e ↦ (P.sum e).hom) (Equiv.ext fun x ↦ ?_)
    obtain x | x := x <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x <;> rfl
  sum_empty M := by
    refine (congrArg (CategoryStruct.comp _) (P.sum_comp_congr _ _)).trans
      ((P.whiskerLeft_empty_comp_sum _).trans ?_)
    refine (congrArg (fun e ↦ CategoryStruct.comp _ (P.congr e).hom)
      (a₂ := Equiv.refl _) (Equiv.ext fun x ↦ ?_)).trans
        ((congrArg _ P.congr_refl).trans (Category.comp_id _))
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl

end PowerFunctor

end CategoryTheory
