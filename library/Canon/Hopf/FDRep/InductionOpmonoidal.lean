/-
The opmonoidal monad of a morphism of bialgebras and the family of a universal R-matrix on it.
-/
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.Induction
import Canon.Lemmas.Hopf.FDRepDual

/-!
# The opmonoidal monad `B ⊗_A -`

For a morphism `φ : A → B` of bialgebras over a field, with `B` finite-dimensional, restriction is
monoidal, so induction and the monad `X ↦ B ⊗_A X` are opmonoidal; a universal R-matrix of `B`
induces a natural family `X ⊗ Y ⟶ TY ⊗ TX`.

## Main definitions

* `Hopf.FDRep.induceOplaxMonoidal φ`, `Hopf.FDRep.inductionMonadOplaxMonoidal φ`: the opmonoidal
  structures of induction and of the monad.
* `Hopf.FDRep.inducedRMatrix φ hR`: the R-matrix induced by a universal R-matrix of `B`.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

section Bialgebra

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [Bialgebra k B] (φ : A →ₐc[k] B)

/-- Restriction along a morphism of bialgebras commutes with tensor products of
representations. -/
theorem tensorRep_comp {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : B →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W) :
    tensorRep (ρ.comp (φ : A →ₐ[k] B)) (σ.comp (φ : A →ₐ[k] B)) =
      (tensorRep ρ σ).comp (φ : A →ₐ[k] B) := by
  refine AlgHom.ext fun a => ?_
  rw [AlgHom.comp_apply, tensorRep_apply, tensorRep_apply, Algebra.TensorProduct.map_comp]
  exact congrArg (fun t => Module.endTensorEndAlgHom (Algebra.TensorProduct.map ρ σ t))
    (congr($(BialgHom.map_comp_comulAlgHom φ) a))

/-- The counit of a morphism of bialgebras: the unit representations agree. -/
theorem trivialRep_comp (a : A) (c : k) :
    trivialRep k A a c = trivialRep k B (φ a) c := by
  rw [trivialRep_apply, trivialRep_apply]
  exact congrArg (· * c) (congr($(CoalgHomClass.counit_comp φ) a)).symm

/-- The unit coherence isomorphism of restriction. -/
noncomputable def restrictεIso :
    𝟙_ (FDRep k A) ≅ (restrict (φ : A →ₐ[k] B)).obj (𝟙_ (FDRep k B)) :=
  isoOfLinearEquiv (M := trivial k A) (N := (restrict (φ : A →ₐ[k] B)).obj (trivial k B))
    (LinearEquiv.refl k k) fun a => LinearMap.ext fun c => trivialRep_comp φ a c

/-- The tensor coherence isomorphism of restriction. -/
noncomputable def restrictμIso (M N : FDRep k B) :
    (restrict (φ : A →ₐ[k] B)).obj M ⊗ (restrict (φ : A →ₐ[k] B)).obj N ≅
      (restrict (φ : A →ₐ[k] B)).obj (M ⊗ N) :=
  isoOfLinearEquiv (M := tensor ((restrict (φ : A →ₐ[k] B)).obj M) ((restrict (φ : A →ₐ[k] B)).obj N))
    (N := (restrict (φ : A →ₐ[k] B)).obj (tensor M N)) (LinearEquiv.refl k (M.V ⊗[k] N.V)) fun a => by
    rw [LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id]
    exact congr($(tensorRep_comp φ M.ρ N.ρ) a)

/-- Restriction along a morphism of bialgebras is monoidal, with identity coherence maps. -/
noncomputable instance restrictMonoidal : (restrict (φ : A →ₐ[k] B)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := restrictεIso φ
      μIso := restrictμIso φ
      μIso_hom_natural_left := fun _ _ => hom_ext (TensorProduct.ext rfl)
      μIso_hom_natural_right := fun _ _ => hom_ext (TensorProduct.ext rfl)
      associativity := fun _ _ _ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl) }

variable [FiniteDimensional k B]

/-- Induction along a morphism of bialgebras is opmonoidal:
`b ⊗ (x ⊗ y) ↦ ∑ (b₁ ⊗ x) ⊗ (b₂ ⊗ y)` and `b ⊗ c ↦ ε(b) c`.

See more: standard textbooks -/
noncomputable instance induceOplaxMonoidal : (induce (φ : A →ₐ[k] B)).OplaxMonoidal :=
  (induceAdjunction (φ : A →ₐ[k] B)).leftAdjointOplaxMonoidal

/-- The opmonoidal structure of the monad `T = B ⊗_A -`, through the coproduct and the counit of
`B`: `T(X ⊗ Y) ⟶ TX ⊗ TY`, `b ⊗ (x ⊗ y) ↦ ∑ (b₁ ⊗ x) ⊗ (b₂ ⊗ y)`, and `b ⊗ c ↦ ε(b) c`.

See more: standard textbooks -/
noncomputable instance inductionMonadOplaxMonoidal :
    (inductionMonad φ).toFunctor.OplaxMonoidal :=
  inferInstanceAs (induce (φ : A →ₐ[k] B) ⋙ restrict (φ : A →ₐ[k] B)).OplaxMonoidal

end Bialgebra

section Quasitriangular

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B) {R : B ⊗[k] B}

/-- The family `X ⊗ Y ⟶ TY ⊗ TX` that a universal R-matrix `R = ∑ α ⊗ β` of `B` induces on the
monad `T = B ⊗_A -`: `x ⊗ y ↦ ∑ (β ⊗ y) ⊗ (α ⊗ x)`.

See more: standard textbooks -/
noncomputable def inducedRMatrix (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    X ⊗ Y ⟶ (inductionMonad φ).obj Y ⊗ (inductionMonad φ).obj X :=
  ((inductionMonad φ).η.app X ⊗ₘ (inductionMonad φ).η.app Y) ≫
    Functor.LaxMonoidal.μ (restrict (φ : A →ₐ[k] B)) ((induce (φ : A →ₐ[k] B)).obj X)
      ((induce (φ : A →ₐ[k] B)).obj Y) ≫
    (restrict (φ : A →ₐ[k] B)).map
      ((braidedCategory hR).braiding ((induce (φ : A →ₐ[k] B)).obj X)
        ((induce (φ : A →ₐ[k] B)).obj Y)).hom ≫
    Functor.OplaxMonoidal.δ (restrict (φ : A →ₐ[k] B)) ((induce (φ : A →ₐ[k] B)).obj Y)
      ((induce (φ : A →ₐ[k] B)).obj X)

end Quasitriangular

end FDRep

end Hopf
