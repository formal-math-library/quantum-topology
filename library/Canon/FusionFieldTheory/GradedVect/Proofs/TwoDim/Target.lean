/-
Fillers in the objects of a truncated union of components.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Stabilisation.Restriction
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.DualPart
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.HigherCat.PostnikovTower
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Objects of the truncation of a union of components

In the truncation to two directions of a union of components of a target in three directions whose
objects form a 3-truncated space, the boundaries of simplices of dimension at least five fill in
the space of objects.

* `FusionFieldTheory.TwoDim.exists_filler_objectIndex`: boundaries fill in its objects.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Boundaries of dimension at least five fill in the objects of the truncation of a union of
components of a target whose objects form a 3-truncated space. -/
theorem exists_filler_objectIndex {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hA : IsTruncatedSpace 3 (A.obj (1 : ℕ)).core) (n : ℕ) (hn : 5 ≤ n)
    (F : (∂Δ[n] : SSet.{0}) ⟶ (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1)).obj
      (CobordismLow.objectIndex 2)) :
    ∃ s, ∂Δ[n].ι ≫ s = F := by
  let e : (D.obj (1 : ℕ)).core ⟶
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1)).obj
        (CobordismLow.objectIndex 2) :=
    (D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op
  have : IsIso e := Stabilisation.isIso_map_toZero (D.obj (1 : ℕ))
  let i : (D.obj (1 : ℕ)).core ⟶ (A.obj (1 : ℕ)).core := (ι.app (1 : ℕ)).app (op (zeroIndex 3))
  have hi : IsComponentInclusion i := hι _ _
  obtain ⟨g, hg⟩ := hA.2 n hn (F ≫ inv e ≫ i)
  obtain ⟨g', hg'⟩ := hi.exists_lift g fun v => by
    have hv : v ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ 0 n (by omega)]
    exact ⟨_, (congrArg (fun f => f.app (op ⦋0⦌) ⟨v, hv⟩) hg).symm⟩
  refine ⟨g' ≫ e, ?_⟩
  have := hi.mono
  rw [← Category.assoc, ← IsIso.eq_comp_inv]
  exact (cancel_mono i).1 (by rw [Category.assoc, Category.assoc, hg', hg])

end FusionFieldTheory.TwoDim
