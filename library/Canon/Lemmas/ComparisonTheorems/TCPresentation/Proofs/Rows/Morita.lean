/-
The Morita category of finitely cocomplete linear categories exists.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Rows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Complete
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The Morita category of finitely cocomplete linear categories

Over every commutative ring the composite algebras in the rows of the finitely cocomplete linear
categories exist.  They form 3-uple Segal spaces, so that they have a completion, the symmetric
monoidal 3-category of algebras, bimodules and strong morphisms.

## Main results

* `ComparisonTheorems.TCPresentation.isNUpleSegal_of_isAlgRowsEmbedding`,
  `isWeakEquivalence_segal_of_isAlgRowsEmbedding`: the Segal conditions of the composite algebras.
* `ComparisonTheorems.TCPresentation.satisfiesCSS_of_isAlgRowsEmbedding`: completeness of the maps of
  algebras and of the 2-cells between them.
* `ComparisonTheorems.TCPresentation.exists_isAlgRowsEmbedding`: the composite algebras exist.
* `ComparisonTheorems.TCPresentation.exists_isAlgStrongRex`: so does their symmetric monoidal 3-category.
-/

universe w u

open CategoryTheory Opposite HigherCat HigherCat.Bridge InfinityCat

namespace ComparisonTheorems.TCPresentation

section Completions

variable {n : ℕ} {J : Type*} [Category J] {Z Z' : J ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- Natural maps between diagrams of fold Segal spaces extend to suitable completions. -/
theorem exists_completion_of_hom (hZ : ∀ j, IsNFoldSegal (Z.obj j))
    (hZ' : ∀ j, IsNFoldSegal (Z'.obj j)) (g : Z ⟶ Z') :
    ∃ (C B : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (i : Z ⟶ C) (i' : Z' ⟶ B) (f : C ⟶ B),
      (∀ j, IsCompletion (i.app j)) ∧ (∀ j, IsCompletion (i'.app j)) ∧ i ≫ f = g ≫ i' := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} (n + 1)
  have hc : ∀ {X : NUpleSimplicialSpace.{u} (n + 1)}, IsNFoldSegal X → IsCompletion (η.app X) :=
    fun {X} hX =>
      have h : Canon.MultiSimplicialSpace.IsCompletion (η.app X) :=
        Canon.MultiSimplicialSpace.isCompletion_of_completionCells
          (canon_isNFoldSegalSpace hX fun k => hX.1.kanComplex_obj 0 k.unop) (hL _).1 (hL _).2
      ⟨hX, isCompleteNFoldSegal_of_canon h.isComplete, isDwyerKanEquivalence_of_universal h⟩
  exact ⟨Z ⋙ L, Z' ⋙ L, Functor.whiskerLeft Z η, Functor.whiskerLeft Z' η,
    Functor.whiskerRight g L, fun j => hc (hZ j), fun j => hc (hZ' j),
    NatTrans.ext (funext fun j => (η.naturality (g.app j)).symm)⟩

end Completions

section

variable {k : Type w} [CommRing k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (h : IsAlgRowsEmbedding (rexProj k) ι)

include h

/-- The composite algebras in the rows of `Rex_k` form Kan complexes. -/
theorem kanComplex_of_isAlgRowsEmbedding (m : SegalGamma)
    (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((Y.obj m).obj K) :=
  kanComplex_of_isAlgRows (RexOp.isSymmetricMonoidal_rowsProj k) ⟨ι, h⟩ m K

/-- The composite algebras in the rows of `Rex_k` form 3-uple Segal spaces. -/
theorem isNUpleSegal_of_isAlgRowsEmbedding (m : SegalGamma) : IsNUpleSegal (Y.obj m) :=
  isNUpleSegal_of_isAlgRows_rows le_rfl (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he)
      (isCompatibleRows_rexProj_realizations k) ⟨ι, h⟩ m

/-- The composite algebras in the rows of `Rex_k` are complete in the direction of the maps of
algebras and in that of the rows. -/
theorem satisfiesCSS_of_isAlgRowsEmbedding (m : SegalGamma) (i : Fin (1 + 1)) :
    SatisfiesCSS (Y.obj m) i.succ :=
  satisfiesCSS_of_isAlgRows_rows le_rfl (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he)
      (isCompatibleRows_rexProj_realizations k) ⟨ι, h⟩ m (Nat.le_add_left 1 i)

/-- The composite algebras in the rows of `Rex_k` satisfy the Segal condition of `Γ`. -/
theorem isWeakEquivalence_segal_of_isAlgRowsEmbedding (m : ℕ)
    (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      (Y.map (SegalGamma.segalMorphism m β)).app K) :=
  isWeakEquivalence_segal_of_isAlgRows le_rfl (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ _ => hasGoodRelativeTensorProducts_rexProj k) ⟨ι, h⟩ m K

end

variable (k : Type w) [CommRing k]

/-- The composite algebras in the rows of `Rex_k` exist. -/
theorem exists_isAlgRowsEmbedding : ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
    (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1), IsAlgRowsEmbedding (rexProj k) ι :=
  exists_isAlgRows (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he) le_rfl
    fun _ _ => hasGoodRelativeTensorProducts_rexProj k

/-- **The symmetric monoidal 3-category of algebras in `Rex_k` exists**, for every commutative ring
`k`. -/
theorem exists_isAlgStrongRex : ∃ (Y B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
    (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B),
      IsAlgStrongRex k ι i := by
  obtain ⟨Y, ι, h⟩ := exists_isAlgRowsEmbedding k
  have hY (m) : IsNFoldSegal ((Y ⋙ underlyingSegal (1 + 1 + 1)).obj m) :=
    isNFoldSegal_underlyingSegal _ _
      (fun K => (isNUpleSegal_of_isAlgRowsEmbedding h m).kanComplex_obj 0 K.unop)
      (isNUpleSegal_of_isAlgRowsEmbedding h m)
  obtain ⟨B, -, i, -, -, hi, -⟩ := exists_completion_of_hom hY hY (𝟙 _)
  exact ⟨Y, B, ι, i, h, hi⟩

end ComparisonTheorems.TCPresentation
