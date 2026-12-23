/-
Induction of finite-dimensional representations along a morphism of algebras.
-/
import Canon.Hopf.FDRep
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Induced representations

For a morphism `φ : A → B` of algebras over a field, with `B` finite-dimensional, the induced
representation of `X` is `B ⊗_A X`, the quotient of `B ⊗ X` by `b φ(a) ⊗ x = b ⊗ a x`.

## Main definitions

* `Hopf.FDRep.inducedMk φ X b x`: the class `b ⊗ x`.
* `Hopf.FDRep.induce φ`: induction `X ↦ B ⊗_A X`.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct

namespace FDRep

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [FiniteDimensional k B] (φ : A →ₐ[k] B)

/-- The relations `b φ(a) ⊗ x = b ⊗ a x` that cut `B ⊗_A X` out of `B ⊗ X`. -/
def inducedRelations (X : FDRep k A) : Submodule k (B ⊗[k] X.V) :=
  Submodule.span k
    (Set.range fun p : B × A × X.V => (p.1 * φ p.2.1) ⊗ₜ[k] p.2.2 - p.1 ⊗ₜ[k] X.ρ p.2.1 p.2.2)

/-- The space `B ⊗_A X`. -/
abbrev InducedSpace (X : FDRep k A) : Type u :=
  (B ⊗[k] X.V) ⧸ inducedRelations φ X

omit [FiniteDimensional k B] in
/-- Left multiplication on `B ⊗ X` preserves the relations. -/
theorem inducedRelations_le_comap (X : FDRep k A) (b : B) :
    inducedRelations φ X ≤
      (inducedRelations φ X).comap ((LinearMap.mulLeft k b).rTensor X.V) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  refine Submodule.subset_span ⟨(b * p.1, p.2), ?_⟩
  simp [mul_assoc]

/-- `B ⊗_A X` with `B` acting by left multiplication. -/
noncomputable abbrev inducedObj (X : FDRep k A) : FDRep k B where
  V := InducedSpace φ X
  ρ := AlgHom.ofLinearMap
    { toFun := fun b => Submodule.mapQ _ _ _ (inducedRelations_le_comap φ X b)
      map_add' := fun b c => by
        refine Submodule.linearMap_qext _ (TensorProduct.ext' fun d x => ?_)
        simp [add_mul, add_tmul]
      map_smul' := fun r b => by
        refine Submodule.linearMap_qext _ (TensorProduct.ext' fun d x => ?_)
        simp [← TensorProduct.smul_tmul'] }
    (Submodule.linearMap_qext _ (TensorProduct.ext' fun d x => by simp))
    (fun b c => Submodule.linearMap_qext _ (TensorProduct.ext' fun d x => by simp))

/-- The class `b ⊗ x` in `B ⊗_A X`. -/
noncomputable def inducedMk (X : FDRep k A) : B →ₗ[k] X.V →ₗ[k] InducedSpace φ X :=
  (TensorProduct.mk k B X.V).compr₂ (inducedRelations φ X).mkQ

/-- The action on a class. -/
theorem inducedObj_ρ_inducedMk (X : FDRep k A) (b c : B) (x : X.V) :
    (inducedObj φ X).ρ b (inducedMk φ X c x) = inducedMk φ X (b * c) x :=
  rfl

omit [FiniteDimensional k B] in
/-- Linear maps out of `B ⊗_A X` that agree on classes are equal. -/
theorem inducedSpace_ext {X : FDRep k A} {N : Type*} [AddCommGroup N] [Module k N]
    {f g : InducedSpace φ X →ₗ[k] N}
    (h : ∀ b x, f (inducedMk φ X b x) = g (inducedMk φ X b x)) : f = g :=
  Submodule.linearMap_qext _ (TensorProduct.ext' h)

omit [FiniteDimensional k B] in
/-- Tensoring a homomorphism with `B` preserves the relations. -/
theorem inducedRelations_le_comap_lTensor {X Y : FDRep k A} (f : X ⟶ Y) :
    inducedRelations φ X ≤ (inducedRelations φ Y).comap (f.1.lTensor B) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  refine Submodule.subset_span ⟨(p.1, p.2.1, f.1 p.2.2), ?_⟩
  simp [IsRepHom.apply f.2]

/-- Induction `X ↦ B ⊗_A X` along a morphism of algebras `φ : A → B`, with `B` finite-dimensional:
the quotient of `B ⊗ X` by `b φ(a) ⊗ x = b ⊗ a x`, on which `B` acts by left multiplication; on
morphisms it is `b ⊗ x ↦ b ⊗ f x`.

See more: webb-finite-group-rep-theory p.65
Convention: the source's rings are algebras over a field k here, with B finite-dimensional and all representations finite-dimensional: this is the restriction of B ⊗_A − to finite-dimensional modules. -/
noncomputable def induce : FDRep k A ⥤ FDRep k B where
  obj X := inducedObj φ X
  map f := ⟨Submodule.mapQ _ _ (f.1.lTensor B) (inducedRelations_le_comap_lTensor φ f),
    fun _ => inducedSpace_ext φ fun _ _ => rfl⟩
  map_id _ := hom_ext (inducedSpace_ext φ fun _ _ => rfl)
  map_comp _ _ := hom_ext (inducedSpace_ext φ fun _ _ => rfl)

end FDRep

end Hopf
