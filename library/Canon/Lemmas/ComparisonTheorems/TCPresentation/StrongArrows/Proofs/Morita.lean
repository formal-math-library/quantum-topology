/-
The 3-category of algebras in finitely cocomplete linear categories, from strong arrows.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Morita
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Rex
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Spaces
import Canon.Lemmas.HigherCat.Proofs.RowCompletionExists
import Canon.Lemmas.HigherCat.Proofs.RowCompletionZigzag

/-!
# Algebras in strong arrows and the 3-category of algebras

The algebras in the categories of strong arrows of the finitely cocomplete linear categories `Rex_k`
form a double category: at `(i; j, l)` it has the algebras of shape `i` in the functors from the
walking string of cells of shape `(j, l)` to `Rex_k`.  Its completion, for every fixed shape of the
strong arrows, has an underlying 3-category, the 3-category of algebras, bimodules and strong
morphisms in `Rex_k`.

See more: the article of Johnson-Freyd and Scheimbauer on oplax transformations, Section 8.

## Main results

* `ComparisonTheorems.TCPresentation.exists_isStrongAlgebras_isCompletion`: the double category and its
  completion exist.
* `ComparisonTheorems.TCPresentation.IsAlgStrongRex.areWeaklyEquivalent_strongAlgebras`: the 3-category
  underlying the completion is the 3-category of algebras in `Rex_k`.
-/

universe w

open CategoryTheory HigherCat InfinityCat CobordismProgram

namespace ComparisonTheorems.TCPresentation

open StrongArrows

/-- **The double category of algebras in the categories of strong arrows of `Rex_k` exists**, and it
has a completion for every shape of the strong arrows. -/
theorem exists_isStrongAlgebras_isCompletion (k : Type w) [CommRing k] :
    ∃ (D D' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
      (δ : D ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (c : D ⟶ D'), IsStrongAlgebras (rexProj k) δ ∧
        ∀ m κ, IsCompletion ((HigherCat.firstRow κ).map (c.app m)) := by
  obtain ⟨Y, ι, h⟩ := exists_isAlgRowsEmbedding k
  have hD := isStrongAlgebras_strongPart_rex h
  obtain ⟨D', c, hc⟩ := exists_isCompletion_firstRow_map (D := strongPart Y) fun m =>
    (isNUpleSegal_iff_of_levelwise ((strongPart.inclusion Y).app m)
      (hD.kanComplex (RexOp.isSymmetricMonoidal_rowsProj k)
        (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he) m)
      (kanComplex_of_isAlgRowsEmbedding h m) (strongPart.isWeakEquivalence_inclusion_rex h m)).2
        (isNUpleSegal_of_isAlgRowsEmbedding h m)
  exact ⟨_, D', _, c, hD, hc⟩

variable {k : Type w} [CommRing k] {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}

/-- **The 3-category of algebras in `Rex_k` from strong arrows.**  Let `D` be the double category of
algebras in the categories of strong arrows of `Rex_k`: at `⟨m⟩` and at `(i; j, l)` it has the space
of composite algebras of shape `i` in the `m`-th power of the functors from a walking string of
cells of shape `(j, l)` to `Rex_k` (`StrongArrows.exists_strongArrows_universal`).  Let `c : D ⟶ D'`
be a completion in the direction of `i`, for all fixed `j` and `l`.  Then the 3-category underlying
`D'` is equivalent to the symmetric monoidal 3-category `B` of algebras and strong morphisms in
`Rex_k`. -/
theorem IsAlgStrongRex.areWeaklyEquivalent_strongAlgebras
    {i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B} (h : IsAlgStrongRex k ι i)
    {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {δ : D ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hδ : IsStrongAlgebras (rexProj k) δ) (c : D ⟶ D')
    (hc : ∀ m κ, IsCompletion ((HigherCat.firstRow κ).map (c.app m))) :
    AreWeaklyEquivalent (Functor.uncurry.obj (D' ⋙ underlyingSegal (1 + 1 + 1)))
      (Functor.uncurry.obj B) := by
  obtain ⟨e, -⟩ := hδ.exists_iso (isStrongAlgebras_strongPart_rex h.1)
  exact areWeaklyEquivalent_uncurry_of_rows (e.hom ≫ strongPart.inclusion Y) c i
    (isNUpleSegal_of_isAlgRowsEmbedding h.1) (satisfiesCSS_of_isAlgRowsEmbedding h.1)
    (fun m K => (isWeakEquivalence_of_isIso ((e.hom.app m).app K)).comp
      (strongPart.isWeakEquivalence_inclusion_rex h.1 m K)) hc h.2

end ComparisonTheorems.TCPresentation
