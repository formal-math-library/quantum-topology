/-
Finite-dimensional representations along an isomorphism of bialgebras.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.Representation
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# Finite-dimensional representations along an isomorphism of bialgebras

An isomorphism of bialgebras `e : A ≃ H` turns a representation of `A` into one of `H` on the
same space.  As `e` commutes with the coproducts and the counits, this is a linear equivalence of
monoidal categories whose comparison maps are identities.

## Main definitions

* `Hopf.FDRep.transport e`: the functor.
* `Hopf.FDRep.transportCoreMonoidal e`: its monoidal structure.
-/

universe u v v'

noncomputable section

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {k : Type u} {A : Type v} {H : Type v'} [Field k] [Ring A] [Bialgebra k A] [Ring H]
  [Bialgebra k H] (e : A ≃ₐc[k] H)

/-- The inverse of an isomorphism of bialgebras, as a homomorphism of algebras. -/
abbrev transportHom : H →ₐ[k] A := (e.symm : H →ₐc[k] A)

/-- A representation of `A` as a representation of `H` on the same space. -/
def transport : FDRep k A ⥤ FDRep k H where
  obj X := { V := X.V, ρ := X.ρ.comp (transportHom e) }
  map f := ⟨f.1, fun h => f.2 (transportHom e h)⟩

/-- The linear map under the image of a morphism is that of the morphism. -/
theorem transport_map_val {X Y : FDRep k A} (f : X ⟶ Y) : ((transport e).map f).1 = f.1 := rfl

instance : (transport e).Faithful where
  map_injective {_ _ _ _} h := hom_ext (congrArg (fun m => m.1) h)

instance : (transport e).Full where
  map_surjective {X Y} f := ⟨⟨f.1, fun a => by
    obtain ⟨h, rfl⟩ : ∃ h, transportHom e h = a := ⟨e a, e.symm_apply_apply a⟩
    exact f.2 h⟩, hom_ext rfl⟩

instance : (transport e).EssSurj where
  mem_essImage M := ⟨{ V := M.V, ρ := M.ρ.comp (e : A →ₐc[k] H) },
    ⟨isoOfLinearEquiv (LinearEquiv.refl k M.V) fun h => LinearMap.ext fun v =>
      congrArg (fun u => M.ρ u v) (e.apply_symm_apply h)⟩⟩

instance : (transport e).IsEquivalence where

instance : (transport e).Additive where
  map_add {_ _ _ _} := hom_ext rfl

instance : (transport e).Linear k where
  map_smul _ _ := hom_ext rfl

/-- The action on a tensor product does not see the isomorphism. -/
theorem tensorRep_comp_transportHom (X Y : FDRep k A) :
    tensorRep (X.ρ.comp (transportHom e)) (Y.ρ.comp (transportHom e)) =
      (tensorRep X.ρ Y.ρ).comp (transportHom e) := by
  refine AlgHom.ext fun h => ?_
  have hc : Algebra.TensorProduct.map (transportHom e) (transportHom e)
      (Coalgebra.comul (R := k) h) = Coalgebra.comul (R := k) (transportHom e h) :=
    CoalgHomClass.map_comp_comul_apply (e.symm : H →ₐc[k] A) h
  simp only [tensorRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← hc]
  congr 1
  generalize Coalgebra.comul (R := k) h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The trivial representation does not see the isomorphism. -/
theorem trivialRep_comp_transportHom :
    (trivialRep k A).comp (transportHom e) = trivialRep k H := by
  refine AlgHom.ext fun h => ?_
  simp only [trivialRep, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply]
  exact congrArg _ (CoalgHomClass.counit_comp_apply (e.symm : H →ₐc[k] A) h)

/-- The monoidal structure of the functor, with identity comparison maps. -/
@[instance_reducible]
def transportCoreMonoidal : (transport e).CoreMonoidal where
  εIso := isoOfLinearEquiv (LinearEquiv.refl k k) (fun h => LinearMap.ext fun c =>
    (LinearMap.congr_fun (AlgHom.congr_fun (trivialRep_comp_transportHom e) h) c).symm)
  μIso X Y := isoOfLinearEquiv (LinearEquiv.refl k (X.V ⊗[k] Y.V))
    (fun h => LinearMap.ext fun t =>
      LinearMap.congr_fun (AlgHom.congr_fun (tensorRep_comp_transportHom e X Y) h) t)
  μIso_hom_natural_left _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ := hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : (transport e).Monoidal := (transportCoreMonoidal e).toMonoidal

end Hopf.FDRep

end
