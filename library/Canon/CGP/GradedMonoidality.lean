/-
Monoidality of the graded vector spaces of decorated surfaces through the pants products.
-/
import Canon.CGP.GradedStateSpace

/-!
# Monoidality through the pants products

The graded theory `𝕍` is built from a theory `V` which is not monoidal.  It is monoidal through
the products `P^⊔` when these are bijective, add the multidegrees, and commute with the maps of
decorated cobordisms.

## Main definitions

* `CGP.IsMultigradedMonoidal obj part isMap isProduct map P`: the conditions for any graded
  spaces `obj` with parts `part` of given multidegrees, maps `map` satisfying `isMap` and products
  `P` satisfying `isProduct`.
* `CGP.IsMonoidalThroughPants map P`: `map` is `𝕍` on cobordisms, `P` is `P^⊔`, and the three
  conditions hold.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The conjunction of five conditions on maps `map` of decorated cobordisms and products `P` of
graded spaces `obj S`: the maps satisfy `isMap`; the products satisfy `isProduct`; the products
are bijective in every degree; they send the parts of multidegrees `k` and `k'` into the part of
the multidegree `(k, k')`; and they commute with the maps, the disjoint union acting as the
tensor product. -/
def IsMultigradedMonoidal
    (obj : DecoratedSurface r → GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)))
    (part : ∀ S : DecoratedSurface r, (Fin S.numComponentsB → ℤ) → ∀ m : ℤ, Set (obj S m))
    (isMap : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T) → Prop)
    (isProduct : ∀ S T : DecoratedSurface r, (obj S ⊗ obj T ⟶ obj (S.sum T)) → Prop)
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (P : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ⟶ obj (S.sum T)) : Prop :=
  (∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T), isMap M (map M)) ∧
    (∀ S T : DecoratedSurface r, isProduct S T (P S T)) ∧
    (∀ (S T : DecoratedSurface r) (j : ℤ), Function.Bijective ((P S T) j).hom) ∧
    (∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
      (k' : Fin T.numComponentsB → ℤ) (m n j : ℤ) (h : m + n = j),
      ∑ i, k i = m → ∑ i, k' i = n → ∀ x ∈ part S k m, ∀ y ∈ part T k' n,
        (GradedObject.Monoidal.ιTensorObj (obj S) (obj T) m n j h ≫ (P S T) j).hom
          (x ⊗ₜ[ULift.{1} ℂ] y) ∈ part (S.sum T) (Fin.append k k') j) ∧
    ∀ {S T S' T' : DecoratedSurface r} (M : DecoratedCobordism S T)
      (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T')),
      M.IsDisjointUnion M' X → (map M ⊗ₘ map M') ≫ P T T' = P S S' ≫ map X

/-- The graded functor `𝕍` is **monoidal through `P^⊔`**: `map` gives the maps `𝕍(M)` of
decorated cobordisms and `P` the products `P^⊔ : 𝕍(S) ⊗ 𝕍(T) → 𝕍(S ⊔ T)`; each product is
bijective and carries `𝕍_k(S) ⊗ 𝕍_{k'}(T)` into `𝕍_{(k,k')}(S ⊔ T)`, so that degrees add; and
`𝕍(M ⊔ M') ∘ P^⊔ = P^⊔ ∘ (𝕍(M) ⊗ 𝕍(M'))`.  The theory `V` under it, made by the universal
construction, is not asked to be monoidal.

See more: bcgp-non-semisimple-tqft p.35
See more: bcgp-non-semisimple-tqft p.34
See more: bcgp-non-semisimple-tqft p.35
Convention: the functor and the products are given as families of morphisms of graded spaces, fixed by `IsGradedStateMap` and `IsTensorMap`; every representative of a disjoint union is taken; defined for all `r ≥ 1`, the spaces being zero outside the source's range `r ≥ 2`, `4 ∤ r`. -/
def IsMonoidalThroughPants
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T))
    (P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)) : Prop :=
  IsMultigradedMonoidal GradedStateSpace
    (fun S k m => {x : GradedStateSpace S m |
      ∃ h : ∑ i, k i = m, (x : StateSpace r (S.sum (sphere r (-m)))) ∈
        gradedMultidegreePart S k m h})
    IsGradedStateMap IsTensorMap map P

end CGP
