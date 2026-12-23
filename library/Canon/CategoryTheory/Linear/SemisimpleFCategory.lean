import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map

universe w v u u₁

namespace CategoryTheory

open Limits TensorProduct

/-- Let `F` be a field. An *F-category* (F-linear category) is an additive category (here: a
preadditive category with all finite biproducts, in particular a zero object) whose hom sets are
`F`-vector spaces with `F`-bilinear composition (Mathlib's `Linear F C`) and are
finite-dimensional over `F`. The empty category is not an F-category (it has no zero object).

See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15,
unnumbered, ⸢Semisimple categories⸣.
See more: Milne, Introduction to Shimura varieties, p. 130, unnumbered (§ Semisimple categories).
Catalogue: nt-def-f-linear-category. -/
class IsFLinearCategory (F : Type u₁) [Field F] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear F C] : Prop extends HasFiniteBiproducts C where
  /-- Every hom space is a finite-dimensional `F`-vector space. -/
  finiteDimensional_hom (X Y : C) : FiniteDimensional F (X ⟶ Y)

/-- The semisimple category attached to a set `N` with a continuous action of the Galois group
`Γ = Gal(L/K)` of a Galois extension `L/K` (the source's case is `L` a separable closure of
`K`, `Γ = Gal(K^sep/K)`; here `L/K` is any Galois extension, a choice made here, not in the
source): `Γ` carries its Krull topology, `N` is discrete, and the action is continuous, i.e.
every stabiliser is open. An object is a finite-dimensional `K`-vector space `V` with an
`N`-grading `L ⊗_K V = ⊕ₙ Vₙ` by `L`-subspaces that is `Γ`-stable, `(σ ⊗ 1)(Vₙ) = V_{σn}`;
morphisms are `K`-linear maps `f` with `(1 ⊗ f)(Vₙ) ⊆ Wₙ`. Simple objects correspond to
`Γ`-orbits in `N` (claimed in the source; unproved here); for `N = X*(T)` this is `Rep_K(T)`.
Only the `Γ`-set structure of `N` and the continuity of the action are used, not the group
structure of `N`.

Hypotheses added to the type, which the source does not state explicitly (discrete `N`, bare
`Γ`-set, any characteristic; the source works in characteristic zero): `[IsGalois K L]` (`Γ`
is a Galois group) and
`[TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul (L ≃ₐ[K] L) N]` (the action is
continuous), following the setting of Milne, p. 134, where `Γ` acts continuously on a discrete
set. Without them the extension `ℝ/ℚ`, which is not Galois,
carries objects.

See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15,
15.7.
See more: Milne, Introduction to Shimura varieties, p. 134, prose.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
structure GaloisGradedSpace (K : Type u) (L : Type u₁) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (N : Type*) [MulAction (L ≃ₐ[K] L) N] [TopologicalSpace N]
    [DiscreteTopology N] [ContinuousSMul (L ≃ₐ[K] L) N] where
  /-- The underlying `K`-vector space. -/
  V : Type w
  [addCommGroup : AddCommGroup V]
  [module : Module K V]
  [finiteDimensional : FiniteDimensional K V]
  /-- The graded pieces of `L ⊗_K V`. -/
  grading : N → Submodule L (L ⊗[K] V)
  iSupIndep_grading : iSupIndep grading
  iSup_grading : ⨆ n, grading n = ⊤
  /-- `Γ` permutes the graded pieces as it permutes `N`. -/
  map_grading (σ : L ≃ₐ[K] L) (n : N) :
    ((grading n).restrictScalars K).map (σ.toLinearMap.rTensor V) =
      (grading (σ • n)).restrictScalars K

namespace GaloisGradedSpace

attribute [instance] addCommGroup module finiteDimensional

variable {K : Type u} {L : Type u₁} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  {N : Type*} [MulAction (L ≃ₐ[K] L) N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul (L ≃ₐ[K] L) N]

/-- The morphisms `A ⟶ B` of `GaloisGradedSpace K L N`: the `K`-linear maps `f : A.V → B.V`
with `(1 ⊗ f)(Aₙ) ⊆ Bₙ` for every `n`, a `K`-subspace of all `K`-linear maps.

See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15
(15.7).
See more: Milne, Introduction to Shimura varieties, p. 134, prose.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
def gradedHoms (A B : GaloisGradedSpace.{w} K L N) : Submodule K (A.V →ₗ[K] B.V) where
  carrier := {f | ∀ n, ∀ x ∈ A.grading n, f.lTensor L x ∈ B.grading n}
  add_mem' {f g} hf hg n x hx := by
    rw [LinearMap.lTensor_add, LinearMap.add_apply]; exact add_mem (hf n x hx) (hg n x hx)
  zero_mem' n x _ := by rw [LinearMap.lTensor_zero, LinearMap.zero_apply]; exact zero_mem _
  smul_mem' c f hf n x hx := by
    rw [LinearMap.lTensor_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem _ c (hf n x hx)

/-- `GaloisGradedSpace K L N` is a category under composition of linear maps.

See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15
(15.7).
See more: Milne, Introduction to Shimura varieties, p. 134, prose.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
instance category : Category.{w} (GaloisGradedSpace.{w} K L N) where
  Hom A B := gradedHoms A B
  id A := ⟨LinearMap.id, fun n x hx => by rwa [LinearMap.lTensor_id, LinearMap.id_apply]⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun n x hx => by
    rw [LinearMap.lTensor_comp_apply]; exact g.2 n _ (f.2 n x hx)⟩

/-- `GaloisGradedSpace K L N` is preadditive: hom sets are the `K`-subspaces `gradedHoms`.

See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15
(15.7).
See more: Milne, Introduction to Shimura varieties, p. 134, prose.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
instance preadditive : Preadditive (GaloisGradedSpace.{w} K L N) where
  homGroup A B := inferInstanceAs (AddCommGroup (gradedHoms A B))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

/-- `GaloisGradedSpace K L N` is `K`-linear.

See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15
(15.7).
See more: Milne, Introduction to Shimura varieties, p. 134, prose.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
instance linear : Linear K (GaloisGradedSpace.{w} K L N) where
  homModule A B := inferInstanceAs (Module K (gradedHoms A B))
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

end GaloisGradedSpace

section Invariants

variable (F : Type u₁) [Field F] (C : Type u) [Category.{v} C] [Preadditive C]

/-- `Σ(M)`: the type of isomorphism classes of simple objects of the category `M` (here `C`),
defined as the quotient of the simple objects by the relation of being isomorphic.

See more: Milne, Introduction to Shimura varieties, p. 130, unnumbered (§ Semisimple categories).
See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15,
unnumbered, following the Hom-set structure result.
Catalogue: nt-def-numerical-invariants-of-a-semisimple-f-category. -/
def SimpleIsoClasses : Type u :=
  Quotient ((isIsomorphicSetoid C).comap (Subtype.val : {X : C // Simple X} → C))

variable [Linear F C]

/-- `[D_τ]`: the isomorphism class of the `F`-algebra `End(e)` of a chosen representative `e`
of the class `τ ∈ Σ(M)`.

See more: Milne, Introduction to Shimura varieties, p. 130, unnumbered (§ Semisimple categories).
See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15,
unnumbered, following the Hom-set structure result.
Catalogue: nt-def-numerical-invariants-of-a-semisimple-f-category. -/
noncomputable def endAlgebraClass (τ : SimpleIsoClasses C) :
    Quotient (isIsomorphicSetoid (AlgCat.{v} F)) :=
  ⟦AlgCat.of F (End (Quotient.out τ).1)⟧

/-- The numerical invariants `(Σ(M), ([D_τ])_{τ ∈ Σ(M)})` of an `F`-linear category `M`.

See more: Milne, Introduction to Shimura varieties, p. 130, unnumbered (§ Semisimple categories).
See more: Clay Proceedings, Harmonic analysis, the trace formula, and Shimura varieties, §15,
unnumbered, following the Hom-set structure result.
Catalogue: nt-def-numerical-invariants-of-a-semisimple-f-category. -/
noncomputable def numericalInvariants :
    Σ S : Type u, S → Quotient (isIsomorphicSetoid (AlgCat.{v} F)) :=
  ⟨SimpleIsoClasses C, endAlgebraClass F C⟩

end Invariants

end CategoryTheory
