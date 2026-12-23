/-
The strong part of the algebras in finitely cocomplete linear categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Rows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Embedding

/-!
# Algebras in strong arrows of finitely cocomplete linear categories

## Main results

* `ComparisonTheorems.TCPresentation.StrongArrows.isStrongAlgebras_strongPart_rex`: the composite algebras
  in the rows of `Rex_k`, with strong isomorphisms, are the algebras in the categories of strong
  arrows of `Rex_k`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

/-- The factorisations of a morphism into an active and a cellular one form a countable category. -/
theorem small_nerve_actCell {n : ℕ} {I : Fin n → SimplexCategory}
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve (DeltaN.ActCell ξ)ᵒᵖ).obj d) := by
  have : Countable SimplexCategory :=
    Function.Injective.countable (f := SimplexCategory.len) fun a b h => SimplexCategory.ext h
  have : Countable (DeltaN.{u} n) := inferInstanceAs (Countable (ULift (Fin n → SimplexCategory)))
  have : ∀ x y : DeltaN.{u} n, Countable (x ⟶ y) := fun x y => by
    have : ∀ a b : SimplexCategory, Countable (a ⟶ b) := fun a b =>
      Function.Injective.countable (f := fun φ => ⇑φ.toOrderHom) fun φ ψ h =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)
    exact inferInstanceAs (Countable (∀ k, (x.shape k ⟶ y.shape k)))
  have : Countable (DeltaN.ActCell ξ) := Subtype.countable
  have : Countable (DeltaN.ActCell ξ)ᵒᵖ :=
    Function.Injective.countable (f := Opposite.unop) unop_injective
  have : ∀ x y : (DeltaN.ActCell ξ)ᵒᵖ, Countable (x ⟶ y) := fun x y =>
    Function.Injective.countable (β := (y.unop.mid ⟶ x.unop.mid)) (f := fun φ => φ.unop.1)
      fun φ ψ h => Quiver.Hom.unop_inj (Subtype.ext h)
  have := countable_nerve_obj (C := (DeltaN.ActCell ξ)ᵒᵖ) d
  exact Countable.toSmall _

/-- **The composite algebras in the rows of finitely cocomplete linear categories, with strong
isomorphisms, are the algebras in the categories of strong arrows** of finitely cocomplete linear
categories. -/
theorem isStrongAlgebras_strongPart_rex {k : Type w} [CommRing k]
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (h : IsAlgRowsEmbedding (rexProj k) ι) :
    IsStrongAlgebras (rexProj k) (strongPart.inclusion Y ≫ ι) :=
  isStrongAlgebras_strongPart (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he)
    (isCompatibleRows_rexProj_realizations k) le_rfl (fun _ ξ => isCompatibleRows_rexProj k (small_nerve_actCell ξ)) h

end ComparisonTheorems.TCPresentation.StrongArrows
