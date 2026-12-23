import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.BoundaryStep

/-!
# Adjoints for the higher cells of spaces of composite levels

The restrictions to the boundaries of the stages reached from the empty boundary are closed under
pullback-hom maps up to weak equivalence.  So adjoints for the cells of every degree below `n` in
the underlying (n+1)-fold Segal space of the levels follow from adjoints for the cells of degree
one in the homotopy fibres of these restrictions which have at least two remaining directions.

## Main definitions

* `HigherCat.Bridge.BoundaryStage.IsReached`

## Main results

* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_levelsSpace`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex NerveSection)

namespace HigherCat.Bridge

variable {n : ℕ}

namespace BoundaryStage

/-- The stages reached from the empty boundary by fixing first directions. -/
inductive IsReached : ∀ {m : ℕ}, BoundaryStage n m → Prop where
  /-- The empty boundary is reached. -/
  | start : IsReached (BoundaryStage.start n)
  /-- The next stage of a reached stage is reached. -/
  | step : ∀ {m : ℕ} {σ : BoundaryStage n (m + 1)}, IsReached σ → IsReached σ.step

/-- The restrictions to boundaries of reached stages with more than `i` remaining directions. -/
inductive IsReachedRestriction (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (i : ℕ) :
    ∀ {N : ℕ} {A B : NUpleSimplicialSpace.{u} N}, (A ⟶ B) → Prop where
  | mk : ∀ {m : ℕ} (σ : BoundaryStage n m),
      σ.IsReached → i < m → IsReachedRestriction F i (σ.restriction F)

variable (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (v : (MultiSimplex (n + 1))ᵒᵖ)

/-- The empty boundary has no simplices. -/
theorem isEmpty_boundary_start (k : SimplexCategoryᵒᵖ) :
    IsEmpty (((start n).boundary v.unop : SSet.{0}).obj k) :=
  ⟨fun x => x.2.elim fun i _ => i.elim⟩

/-- There is exactly one family on the empty boundary. -/
theorem nonempty_unique_boundarySpace_start (q : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((((start n).boundarySpace F).obj v).obj q)) := by
  have h : ∀ {k}, ((start n).boundary v.unop : SSet.{0}).obj k → False :=
    (isEmpty_boundary_start v _).false
  exact ⟨{
    default := ⟨⟨fun x => (h x.1).elim, fun _ x => (h x.1).elim⟩,
      ⟨fun _ i => i.elim, fun e _ => (h e.1).elim⟩⟩
    uniq := fun t => Subtype.ext (NerveSection.ext (funext fun k => funext fun x => (h x.1).elim)) }⟩

/-- The degenerate images of a family on the empty boundary are isomorphisms. -/
theorem isIso_pointMap_start (p : ((start n).boundarySpace F).Obj) :
    IsIso ((pointMap ((start n).boundarySpace F) p).app v) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun q => (isIso_iff_bijective _).2 ⟨fun a b _ => ?_,
    fun t => ?_⟩
  · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  · obtain ⟨_⟩ := nonempty_unique_boundarySpace_start F v q
    exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0),
      Subsingleton.elim _ _⟩

end BoundaryStage

open BoundaryStage

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, SSet.Quasicategory (F.obj c))

include hF

/-- Adjoints for the cells of degree one in the homotopy fibres of the restrictions to boundaries
give adjoints for the cells of the degrees below `n` of the levels. -/
theorem admitsAdjointCells_underlyingSegal_levelsSpace
    (base : ∀ {m : ℕ} (σ : BoundaryStage n m), σ.IsReached → 2 ≤ m → ∀ p,
      AdmitsAdjointCells (((underlyingSegal (m + 1)).obj (fibre (σ.restriction F) p)).cells 1))
    {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    AdmitsAdjointCells (((underlyingSegal (n + 1)).obj (levelsSpace F)).cells j) := by
  obtain ⟨_⟩ := nonempty_unique_boundarySpace_start F (op (zeroIndex (n + 1))) (op ⦋0⦌)
  let p : ((start n).boundarySpace F).Obj := default
  have kA : ∀ K, SSet.KanComplex (((start n).total F).obj K) := (start n).kanComplex_total hF
  have kB : ∀ K, SSet.KanComplex (((start n).boundarySpace F).obj K) :=
    (start n).kanComplex_boundarySpace hF
  have h := admitsAdjointCells_underlyingSegal_fibre
    (fun i {N} {A B} φ => IsReachedRestriction F i φ)
    (fun {i N A B φ} h => by
      cases h with
      | mk σ hr hi => exact ⟨σ.kanComplex_total hF, σ.kanComplex_boundarySpace hF⟩)
    (fun {i N A B φ} h => by
      cases h with
      | mk σ hr hi => omega)
    (fun {i N A B φ} h hi₀ => by
      cases h with
      | mk σ hr hi =>
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
        exact ⟨_, _, σ.step.restriction F, .mk σ.step hr.step (by omega),
          .symm _ _ (.rel _ _ (σ.arrowLink_restriction_step hF))⟩)
    (fun {i N A B φ} h hi₀ p => by
      cases h with
      | mk σ hr hi => exact base σ hr (by omega) p)
    (IsReachedRestriction.mk (i := n - 1) (start n) .start (by omega)) p hj (by omega)
  refine (admitsAdjointCells_underlyingSegal_iff_of_eqvGen j (.rel _ _ ⟨kanComplex_fibre _ kA kB p,
    kA, hoPullbackFunctor.fst _ _, fun K => ?_⟩)).1 h
  have := kA K
  have := kB K
  have := isIso_pointMap_start F K p
  exact isWeakEquivalence_hoPullback_fst_of_isIso _ _

end HigherCat.Bridge
